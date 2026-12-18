//! Resumable exact substitutions over a policy-selected typed vocabulary.
//! Captures come from actual helper applications, including nested applications
//! exposed by sound witness/instance formulas. Model equalities are never used.
use super::{app, BinderKind, BinderRule, QuantifierPlan};
use crate::{
    policy::{effort::BinderTupleVocabulary, term_selection::TermCostFactory},
    rule_matching::{
        candidate::{InstantiationBatch, SymbolicInstance},
        rule::QuantifiedRule,
        search_context::SearchContext,
        source_terms::SourceTerms,
        symbolic_pool::SymbolicCandidatePool,
    },
};
use smt2parser::concrete::{Sort, Term};
use std::{
    collections::{HashMap, HashSet, VecDeque},
    rc::Rc,
};

enum Job {
    Application {
        rule: usize,
        captures: Vec<Term>,
        negative: bool,
    },
    Tuple {
        rule: usize,
        captures: Vec<Term>,
        domains: Vec<Rc<Vec<Term>>>,
        positions: Vec<usize>,
        mode: TupleMode,
    },
}

#[derive(Clone, Copy)]
enum TupleMode {
    Follow,
    /// Specialize a source ∀x.∃y over constants before freezing tuple domains.
    Seed(usize),
    /// Apply a witness to a source guard or goal exactly once. Following
    /// nested helpers here could feed ∀x. G(x) → ∃y. R(x,y) back into itself.
    Terminal,
}

impl Job {
    fn unary(rule: usize, captures: Vec<Term>, domain: Rc<Vec<Term>>, mode: TupleMode) -> Self {
        Self::Tuple {
            rule,
            captures,
            domains: vec![domain],
            positions: vec![0],
            mode,
        }
    }
}

#[derive(Default)]
struct Tuples {
    domains: HashMap<Sort, Rc<Vec<Term>>>,
    helpers: HashMap<String, usize>,
    seen: HashSet<(Term, bool)>,
    witnesses: Option<Witnesses>,
    jobs: VecDeque<Job>,
}

#[derive(Default)]
struct Witnesses {
    constants: HashMap<Sort, Rc<Vec<Term>>>,
    consumers: HashMap<Sort, Vec<(usize, Vec<Term>)>>,
}

fn constant(t: &Term) -> bool {
    matches!(t, Term::Constant(_) | Term::QualIdentifier(_))
}

impl Tuples {
    /// Root helpers come from source subterms. Only direct unary ∀→∃
    /// chains seed the shared domain. Deeper witnesses can still discharge
    /// guards, but never enlarge a Cartesian product.
    fn enable_witnesses(&mut self, plan: &QuantifierPlan) {
        for domain in self.domains.values_mut() {
            Rc::make_mut(domain).retain(constant);
        }
        let mut witnesses = Witnesses {
            constants: self.domains.clone(),
            ..Default::default()
        };
        let mut seeds = VecDeque::new();
        for job in std::mem::take(&mut self.jobs) {
            let Job::Application {
                rule: index,
                ref captures,
                ..
            } = job
            else {
                unreachable!()
            };
            let rule = &plan.rules[index];
            if let [(_, sort)] = rule.variables.as_slice() {
                let head = match &rule.body {
                    Term::Application {
                        qual_identifier, ..
                    } => Some(qual_identifier.get_name()),
                    _ => None,
                };
                if rule.kind == BinderKind::Exists
                    || (rule.kind == BinderKind::Forall && head.as_deref() == Some("=>"))
                {
                    witnesses
                        .consumers
                        .entry(sort.clone())
                        .or_default()
                        .push((index, captures.clone()));
                }
                if let Some(&inner) = head.as_ref().and_then(|h| self.helpers.get(h)) {
                    if rule.kind == BinderKind::Forall
                        && plan.rules[inner].kind == BinderKind::Exists
                    {
                        if let Some(domain) =
                            witnesses.constants.get(sort).filter(|d| !d.is_empty())
                        {
                            seeds.push_back(Job::unary(
                                index,
                                captures.clone(),
                                domain.clone(),
                                TupleMode::Seed(inner),
                            ));
                            continue;
                        }
                    }
                }
            }
            self.jobs.push_back(job);
        }
        seeds.append(&mut self.jobs);
        self.jobs = seeds;
        self.witnesses = Some(witnesses);
    }

    fn witness(&mut self, rule: &BinderRule, captures: &[Term]) -> Option<SymbolicInstance> {
        let term = rule.witness_instance(captures)?;
        let consumers = &self.witnesses.as_ref()?.consumers;
        for ((_, sort), name) in rule.variables.iter().zip(&rule.witnesses) {
            let value = Rc::new(vec![app(name, captures.to_vec())]);
            for (consumer, args) in consumers.get(sort).into_iter().flatten() {
                self.jobs.push_back(Job::unary(
                    *consumer,
                    args.clone(),
                    value.clone(),
                    TupleMode::Terminal,
                ));
            }
        }
        // The second argument is the signed body in both witness directions.
        if let Term::Application { arguments, .. } = &term {
            self.remember(&arguments[1], false);
        }
        Some(SymbolicInstance {
            rule: QuantifiedRule::input_binder(&rule.name),
            bindings: rule
                .captures
                .iter()
                .zip(captures)
                .map(|((s, _), t)| (s.0.clone(), t.clone()))
                .collect(),
            term,
        })
    }

    fn new(plan: &QuantifierPlan, vocabulary: SourceTerms, roots: Vec<&Term>) -> Self {
        let mut this = Self {
            domains: vocabulary.pools,
            helpers: plan
                .rules
                .iter()
                .enumerate()
                .map(|(i, r)| (r.name.clone(), i))
                .collect(),
            ..Default::default()
        };
        // Source traversal order must not depend on HashMap iteration.
        let mut roots = roots;
        roots.sort_by_cached_key(|term| term.to_string());
        for root in roots {
            this.remember(root, false);
        }
        this
    }

    fn remember(&mut self, term: &Term, negative: bool) {
        match term {
            Term::Application {
                qual_identifier,
                arguments,
            } => {
                let name = qual_identifier.get_name();
                if let Some(&rule) = self.helpers.get(&name) {
                    if self.seen.insert((term.clone(), negative)) {
                        self.jobs.push_back(Job::Application {
                            rule,
                            captures: arguments.clone(),
                            negative,
                        });
                    }
                }
                for (i, argument) in arguments.iter().enumerate() {
                    let flip =
                        self.witnesses.is_some() && i == 0 && matches!(name.as_str(), "not" | "=>");
                    self.remember(argument, negative ^ flip);
                }
            }
            Term::Attributes { term, .. } => self.remember(term, negative),
            _ => {}
        }
    }

    /// One unit exposes a helper context or produces one complete tuple.
    /// The Cartesian product is never materialized eagerly.
    fn step(&mut self, plan: &QuantifierPlan) -> Option<SymbolicInstance> {
        match self.jobs.pop_front()? {
            Job::Application {
                rule: index,
                captures: arguments,
                negative,
            } => {
                let rule = &plan.rules[index];
                if arguments.len() != rule.captures.len() {
                    return None;
                }
                if self.witnesses.is_some()
                    && matches!(
                        (rule.kind, negative),
                        (BinderKind::Exists, false) | (BinderKind::Forall, true)
                    )
                {
                    return self.witness(rule, &arguments);
                }
                if rule.kind == BinderKind::Exists && self.witnesses.is_none() {
                    // Discover nested contexts without asserting the witness
                    // formula or assuming that this existential is active.
                    if let Some(witness) = rule.witness_instance(&arguments) {
                        self.remember(&witness, false);
                    }
                } else if rule.kind != BinderKind::Lambda {
                    let vocabulary = match &self.witnesses {
                        Some(w) if !arguments.iter().all(constant) || rule.variables.len() != 1 => {
                            &w.constants
                        }
                        _ => &self.domains,
                    };
                    let domains = rule
                        .variables
                        .iter()
                        .map(|(_, sort)| vocabulary.get(sort).filter(|d| !d.is_empty()).cloned())
                        .collect::<Option<Vec<_>>>();
                    if let Some(domains) = domains {
                        self.jobs.push_back(Job::Tuple {
                            rule: index,
                            captures: arguments,
                            positions: vec![0; domains.len()],
                            mode: TupleMode::Follow,
                            domains,
                        });
                    }
                }
                None
            }
            Job::Tuple {
                rule: index,
                captures,
                domains,
                mut positions,
                mode,
            } => {
                let rule = &plan.rules[index];
                let values = domains
                    .iter()
                    .zip(&positions)
                    .map(|(d, i)| d[*i].clone())
                    .collect::<Vec<_>>();
                let term = rule.instantiate(&captures, &values);
                if self.witnesses.is_none() {
                    self.remember(&term, false);
                } else if !matches!(mode, TupleMode::Terminal) {
                    // Ordinary universal and existential instances place the
                    // grounded body on opposite sides of the implication.
                    let Term::Application { arguments, .. } = &term else {
                        unreachable!()
                    };
                    let (body, negative) = match rule.kind {
                        BinderKind::Forall => (&arguments[1], false),
                        BinderKind::Exists => (&arguments[0], true),
                        BinderKind::Lambda => unreachable!(),
                    };
                    if let TupleMode::Seed(inner) = mode {
                        let Term::Application { arguments, .. } = body else {
                            unreachable!()
                        };
                        let child = &plan.rules[inner];
                        for ((_, sort), name) in child.variables.iter().zip(&child.witnesses) {
                            let domain =
                                Rc::make_mut(self.domains.entry(sort.clone()).or_default());
                            let witness = app(name, arguments.clone());
                            if !domain.contains(&witness) {
                                domain.push(witness);
                            }
                        }
                    }
                    self.remember(body, negative);
                }
                let bindings = rule
                    .captures
                    .iter()
                    .map(|(s, _)| s.0.clone())
                    .zip(captures.iter().cloned())
                    .chain(rule.variables.iter().map(|(s, _)| s.0.clone()).zip(values))
                    .collect();
                // Mixed-radix cursor: each application advances one tuple,
                // then yields to other applications and frames.
                for i in (0..positions.len()).rev() {
                    positions[i] += 1;
                    if positions[i] < domains[i].len() {
                        let next = Job::Tuple {
                            rule: index,
                            captures,
                            domains,
                            positions,
                            mode,
                        };
                        if matches!(mode, TupleMode::Seed(_)) {
                            self.jobs.push_front(next);
                        } else {
                            self.jobs.push_back(next);
                        }
                        break;
                    }
                    positions[i] = 0;
                }
                Some(SymbolicInstance {
                    rule: QuantifiedRule::input_binder(&rule.name),
                    term,
                    bindings,
                })
            }
        }
    }
}

#[derive(Default)]
pub(super) struct SourceTupleSearch {
    key: Option<(u16, BinderTupleVocabulary)>,
    tuples: Tuples,
    pool: SymbolicCandidatePool,
}

impl SourceTupleSearch {
    pub fn candidates<F: TermCostFactory>(
        &mut self,
        context: &SearchContext<'_, F>,
        vocabulary: BinderTupleVocabulary,
    ) -> anyhow::Result<(usize, InstantiationBatch)> {
        if self.key != Some((context.depth, vocabulary)) {
            let property = context
                .smt
                .get_property_subterms()
                .iter()
                .map(|s| s.parse::<Term>())
                .collect::<Result<Vec<_>, _>>()?;
            let roots = match vocabulary {
                BinderTupleVocabulary::Property => property.iter().collect(),
                BinderTupleVocabulary::Source | BinderTupleVocabulary::Witnesses => {
                    context.smt.get_source_subterms()
                }
            };
            let domains = SourceTerms::new(roots, &context.formulas.quantifiers.signatures);
            *self = Self {
                key: Some((context.depth, vocabulary)),
                tuples: Tuples::new(
                    context.formulas.quantifiers,
                    domains,
                    context.smt.get_source_subterms(),
                ),
                pool: Default::default(),
            };
            if vocabulary == BinderTupleVocabulary::Witnesses {
                self.tuples.enable_witnesses(context.formulas.quantifiers);
            }
        }
        let mut work = 0;
        let mut generated = 0;
        let limit = context
            .allowance
            .binder_page_size
            .min(context.allowance.binder_search_limit);
        while work < limit && !self.tuples.jobs.is_empty() {
            work += 1;
            if let Some(instance) = self.tuples.step(context.formulas.quantifiers) {
                self.pool.remember([instance]);
                generated += 1;
            }
        }
        // This shared path performs ordinary costing, model validation,
        // novelty checks and the configured whole-instance ranking.
        let mut batch = self.pool.candidates(context)?;
        batch.search.examined_substitutions += work;
        batch.search.returned_substitutions += generated;
        if !self.tuples.jobs.is_empty() {
            batch.search.continuable_rules.push("source-tuples".into());
        }
        if let Some(profile) = &context.profiling {
            let mut p = profile.borrow_mut();
            p.add_counter("binder_source_tuple_work", work as u64);
            p.add_counter("binder_source_tuples_generated", generated as u64);
            p.add_counter(
                "binder_source_tuples_candidates",
                batch.candidates.len() as u64,
            );
            p.add_counter(
                "binder_source_tuples_selected",
                batch.selected().count() as u64,
            );
        }
        Ok((work, batch))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        instance_installation::request::InstantiationRequest,
        policy::{
            effort::WorkAllowance, instance_selection::InstantiationRanker,
            term_selection::array::ArrayAstSize,
        },
        problem_context::ProblemContext,
        refinement_graph::RefinementGraph,
        rule_matching::{candidate::InstantiationCandidate, search_context::SearchFormulas},
        solver::SolverCheckResult,
        strategies::{Abstract, ProofStrategy, RefinementState},
        terms::language::expr_to_term,
        vmt_bmc_session::VmtBmcSession,
        SolverBackend, YardbirdOptions, YardbirdPolicy,
    };
    use smt2parser::{concrete::SyntaxBuilder, vmt::VMTModel, CommandStream};

    #[test]
    fn a_guard_cannot_recursively_feed_its_own_witness_back_into_search() {
        let input = "
            (declare-sort Item 0)
            (declare-fun a () Item)
            (declare-fun ready (Item) Bool)
            (declare-fun edge (Item Item) Bool)
            (define-fun init () Bool (! (and (ready a)
                (forall ((x Item)) (=> (ready x)
                    (exists ((y Item)) (and (edge x y) (ready y)))))) :init true))
            (define-fun trans () Bool (! true :trans true))
            (define-fun prop () Bool (! false :invar-property 0))";
        let model = VMTModel::checked_from(
            CommandStream::new(input.as_bytes(), SyntaxBuilder, None)
                .collect::<Result<Vec<_>, _>>()
                .unwrap(),
        )
        .unwrap();
        let (model, plan) = super::super::lower_model(model).unwrap();
        let root = model.get_initial_condition_for_yardbird();
        let domains = SourceTerms::new(vec![&root], &plan.signatures);
        let mut tuples = Tuples::new(&plan, domains, vec![&root]);
        tuples.enable_witnesses(&plan);
        let instances: Vec<_> = (0..10)
            .filter_map(|_| tuples.step(&plan))
            .map(|instance| instance.term.to_string())
            .collect();
        assert!(tuples.jobs.is_empty());
        assert_eq!(instances.len(), 3, "{instances:?}");
        assert!(instances
            .last()
            .unwrap()
            .contains("(=> (ready (__yardbird_witness_"));
    }

    #[derive(Debug, Clone)]
    struct Order(bool);
    impl InstantiationRanker for Order {
        fn clone_box(&self) -> Box<dyn InstantiationRanker> {
            Box::new(self.clone())
        }
        fn compare(
            &self,
            a: &InstantiationCandidate,
            b: &InstantiationCandidate,
        ) -> std::cmp::Ordering {
            let order = a.expression.to_string().cmp(&b.expression.to_string());
            if self.0 {
                order.reverse()
            } else {
                order
            }
        }
    }

    #[test]
    fn nested_witness_contexts_keep_frames_and_enumerate_both_tuple_orders() {
        use super::super::BinderRule;
        use smt2parser::{concrete::Symbol, vmt::array_abstractor::string_to_sort};
        let proc_sort = string_to_sort("Proc");
        let array_sort = string_to_sort("Array_Proc_Proc");
        let plan = QuantifierPlan {
            rules: vec![
                BinderRule {
                    name: "outer".into(),
                    kind: BinderKind::Exists,
                    captures: vec![(Symbol("arr".into()), array_sort.clone())],
                    variables: vec![(Symbol("owner".into()), proc_sort.clone())],
                    body: "(inner owner arr)".parse().unwrap(),
                    witnesses: vec!["owner_witness".into()],
                    result_sort: string_to_sort("Bool"),
                    unit_capture: false,
                },
                BinderRule {
                    name: "inner".into(),
                    kind: BinderKind::Forall,
                    captures: vec![
                        (Symbol("owner".into()), proc_sort.clone()),
                        (Symbol("arr".into()), array_sort),
                    ],
                    variables: vec![
                        (Symbol("s".into()), proc_sort.clone()),
                        (Symbol("r".into()), proc_sort.clone()),
                    ],
                    body: "(=> (= s owner) (= (Read_Proc_Proc arr s) r))"
                        .parse()
                        .unwrap(),
                    witnesses: vec!["sender_witness".into(), "receiver_witness".into()],
                    result_sort: string_to_sort("Bool"),
                    unit_capture: false,
                },
            ],
            ..Default::default()
        };
        let mut vocabulary = SourceTerms::default();
        vocabulary.pools.insert(
            proc_sort,
            Rc::new(vec!["a@8".parse().unwrap(), "b@8".parse().unwrap()]),
        );
        let roots = [
            "(outer arr@3)".parse().unwrap(),
            "(outer arr@4)".parse().unwrap(),
        ];
        let mut tuples = Tuples::new(&plan, vocabulary, roots.iter().collect());
        let mut instances = Vec::new();
        let mut work = 0;
        while !tuples.jobs.is_empty() {
            work += 1;
            assert!(
                work <= 12,
                "nested discovery and tuple generation must resume without duplicate work"
            );
            if let Some(instance) = tuples.step(&plan) {
                instances.push(instance);
            }
        }
        assert_eq!(instances.len(), 8);
        for frame in [3, 4] {
            for (s, r) in [("a@8", "b@8"), ("b@8", "a@8")] {
                assert!(instances.iter().any(|instance| instance.term.to_string() == format!(
                    "(=> (inner (owner_witness arr@{frame}) arr@{frame}) (=> (= {s} (owner_witness arr@{frame})) (= (Read_Proc_Proc arr@{frame} {s}) {r})))"
                )));
            }
        }
    }

    #[test]
    fn source_tuples_reach_ranker_installation_and_wake_in_a_new_model_without_profiling() {
        let input = "
            (declare-sort Proc 0)
            (declare-fun a () Proc) (declare-fun b () Proc)
            (declare-fun ready (Proc Proc) Bool)
            (declare-fun safe (Proc Proc) Bool)
            (define-fun init () Bool (! (and (distinct a b)
                (forall ((x Proc) (y Proc)) (ready x y))
                (forall ((x Proc) (y Proc)) (=> (ready x y) (safe x y)))) :init true))
            (define-fun trans () Bool (! true :trans true))
            (define-fun prop () Bool (! (and (safe a b) (safe b a)) :invar-property 0))";
        let mut first_winners = Vec::new();
        for reverse in [false, true] {
            let model = VMTModel::checked_from(
                CommandStream::new(input.as_bytes(), SyntaxBuilder, None)
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap(),
            )
            .unwrap();
            let mut theory: Box<dyn ProofStrategy<'_, RefinementState>> =
                Box::new(Abstract::<ArrayAstSize>::new(
                    1,
                    false,
                    YardbirdPolicy::new(()),
                    false,
                ));
            theory.configure_model(model.clone());
            let mut quantifiers = super::super::refinement::QuantifierRefinement::default();
            let model = quantifiers.configure_model(model, false);
            let plan = &quantifiers.plan;
            let conditional = plan
                .rules
                .iter()
                .find(|r| r.body.to_string().contains("safe"))
                .unwrap();
            let options = YardbirdOptions::from_filename("tuples.vmt".into());
            let mut smt = VmtBmcSession::new(
                &model,
                &theory,
                SolverBackend::Z3,
                false,
                options.build_instantiation_strategy(),
                false,
                None,
            )
            .unwrap();
            let graph = RefinementGraph::new(plan.signatures.clone());
            let ranker = Order(reverse);
            let known = HashSet::new();
            let history = Default::default();
            let mut search = SourceTupleSearch::default();
            let mut seen = HashSet::new();
            let mut woke = false;
            let mut proved = false;
            for model_version in 1..=12 {
                if smt.check_property() == SolverCheckResult::Unsat {
                    proved = true;
                    break;
                }
                let context = SearchContext::<ArrayAstSize> {
                    formulas: SearchFormulas {
                        index: None,
                        quantifiers: plan,
                    },
                    model_version,
                    graph: &graph,
                    graph_version: 0,
                    smt: &smt,
                    term_config: &(),
                    ranker: &ranker,
                    allowance: WorkAllowance {
                        binder_page_size: 100,
                        winners: 1,
                        ..Default::default()
                    },
                    operation_id: None,
                    pending_instances: &known,
                    selection_counts: &history,
                    artifact_capture: Default::default(),
                    depth: 0,
                    refinement_step: 0,
                    profiling: None,
                };
                if model_version == 1 {
                    let bounded = context.with_allowance(WorkAllowance {
                        binder_search_limit: 1,
                        ..context.allowance
                    });
                    let (work, first_page) = search
                        .candidates(&bounded, BinderTupleVocabulary::Property)
                        .unwrap();
                    assert_eq!(work, 1, "respect the smaller search allowance");
                    assert!(first_page.selected().next().is_none());
                }
                let (work, batch) = search
                    .candidates(&context, BinderTupleVocabulary::Property)
                    .unwrap();
                let conditional_present = batch
                    .candidates
                    .iter()
                    .any(|c| c.rule.name() == format!("input-binder-{}", conditional.name));
                if model_version == 1 {
                    assert!(work > 0);
                    assert!(
                        !conditional_present,
                        "ready is initially false: keep the satisfied implications sleeping"
                    );
                    first_winners.push(batch.selected().next().unwrap().expression.to_string());
                } else {
                    assert_eq!(
                        work, 0,
                        "the finite tuple cursor must survive model changes"
                    );
                    woke |= conditional_present;
                }
                for candidate in &batch.candidates {
                    seen.insert(expr_to_term(candidate.expression.clone()).to_string());
                }
                assert!(batch.selected().next().is_some());
                for candidate in batch.into_selected() {
                    let instance = smt
                        .make_unquantified_instance(expr_to_term(candidate.expression))
                        .unwrap();
                    assert!(
                        smt.add_instantiation(InstantiationRequest::provenanced(
                            instance,
                            candidate.provenance
                        ))
                        .solver_assertions_added()
                            > 0
                    );
                }
            }
            assert!(proved && woke);
            assert!(seen.iter().any(|s| s.contains("(safe a@0 b@0)")));
            assert!(seen.iter().any(|s| s.contains("(safe b@0 a@0)")));
        }
        assert_ne!(
            first_winners[0], first_winners[1],
            "the configured ranker must control selection"
        );
    }
}
