//! Resumable exact substitutions over a policy-selected typed vocabulary.
//! Captures come from actual helper applications, including nested applications
//! exposed by sound witness/instance formulas. Model equalities are never used.
use super::{BinderKind, QuantifierPlan};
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
    Application(Term),
    Tuple {
        rule: usize,
        captures: Vec<Term>,
        domains: Vec<Rc<Vec<Term>>>,
        positions: Vec<usize>,
    },
}

#[derive(Default)]
struct Tuples {
    domains: HashMap<Sort, Rc<Vec<Term>>>,
    helpers: HashMap<String, usize>,
    seen: HashSet<Term>,
    jobs: VecDeque<Job>,
}

impl Tuples {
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
            this.remember(root);
        }
        this
    }

    fn remember(&mut self, term: &Term) {
        match term {
            Term::Application {
                qual_identifier,
                arguments,
            } => {
                if self.helpers.contains_key(&qual_identifier.get_name())
                    && self.seen.insert(term.clone())
                {
                    self.jobs.push_back(Job::Application(term.clone()));
                }
                for argument in arguments {
                    self.remember(argument);
                }
            }
            Term::Attributes { term, .. } => self.remember(term),
            _ => {}
        }
    }

    /// One unit exposes a helper context or produces one complete tuple.
    /// The Cartesian product is never materialized eagerly.
    fn step(&mut self, plan: &QuantifierPlan) -> Option<SymbolicInstance> {
        match self.jobs.pop_front()? {
            Job::Application(term) => {
                let Term::Application {
                    qual_identifier,
                    arguments,
                } = term
                else {
                    unreachable!()
                };
                let index = self.helpers[&qual_identifier.get_name()];
                let rule = &plan.rules[index];
                if arguments.len() != rule.captures.len() {
                    return None;
                }
                if rule.kind == BinderKind::Exists {
                    // Discover nested contexts without asserting the witness
                    // formula or assuming that this existential is active.
                    if let Some(witness) = rule.witness_instance(&arguments) {
                        self.remember(&witness);
                    }
                } else if rule.kind == BinderKind::Forall {
                    let domains = rule
                        .variables
                        .iter()
                        .map(|(_, sort)| self.domains.get(sort).filter(|d| !d.is_empty()).cloned())
                        .collect::<Option<Vec<_>>>();
                    if let Some(domains) = domains {
                        self.jobs.push_back(Job::Tuple {
                            rule: index,
                            captures: arguments,
                            positions: vec![0; domains.len()],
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
            } => {
                let rule = &plan.rules[index];
                let values = domains
                    .iter()
                    .zip(&positions)
                    .map(|(d, i)| d[*i].clone())
                    .collect::<Vec<_>>();
                let term = rule.instantiate(&captures, &values);
                self.remember(&term);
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
                        self.jobs.push_back(Job::Tuple {
                            rule: index,
                            captures,
                            domains,
                            positions,
                        });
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
                BinderTupleVocabulary::Source => context.smt.get_source_subterms(),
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
