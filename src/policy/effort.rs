//! Scheduling decisions, separate from matching and logical validity.
use crate::theories::array::array_egraph_builder::{
    ArrayEGraphBuilder, SourceThenFullEGraphBuilder,
};
pub use crate::theories::quantifiers::SearchPhase;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, clap::ValueEnum, Serialize, Deserialize)]
pub enum GuidanceSchedule {
    #[default]
    Immediate,
    Supplement,
}

/// When to extend value tracing through the requirements of reached actions.
#[derive(clap::ValueEnum, Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum ActionRequirementGuidance {
    #[default]
    Disabled,
    /// Extend a completed value/relational explanation (including cycles) with no violated
    /// instance or unresolved frontier. Ordinary search keeps incomplete ones.
    WhenUnproductive,
    Always,
}

/// Order of quantified equations used to explain a demanded array read.
#[derive(clap::ValueEnum, Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum GuidanceTransitionOrder {
    /// Use initialization and incoming transitions only (legacy behavior).
    #[default]
    PredecessorOnly,
    /// Try current-frame equations when initialization/incoming updates
    /// cannot explain the read.
    PredecessorFirst,
    /// Prefer current-frame equations to initialization/incoming updates.
    CurrentFirst,
}

/// Vocabulary offered to bounded exact binder-tuple search. This changes
/// candidate availability, never the quantified domain or logical assumptions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinderTupleVocabulary {
    Property,
    Source,
    /// Source constants plus a bounded layer of binder witnesses.
    Witnesses,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkAllowance {
    #[serde(default = "default_discovery_calls")]
    pub discovery_calls: usize,
    pub winners: usize,
    /// Maximum term-construction attempts in one vocabulary-growth operation.
    pub vocabulary_work: usize,
    /// Match/page budget; partial-tuple search counts visited prefixes, while
    /// exact source search counts helper contexts and complete substitutions.
    pub binder_page_size: usize,
    /// Per-rule budget in the same units as `binder_page_size`.
    pub binder_search_limit: usize,
    /// Offer exact tuples before ordinary Conflicts matching. None keeps the
    /// existing e-graph search; page/search allowances bound enumeration work.
    #[serde(default)]
    pub binder_tuple_vocabulary: Option<BinderTupleVocabulary>,
    pub array_initial_limit: usize,
    pub array_rounds: usize,
    pub dependency_demands: usize,
    pub dependency_paths: usize,
    pub dependency_links: usize,
    pub dependency_work: usize,
    pub dependency_helpers: usize,
    /// Follow enabling requirements of actions reached by guided tracing.
    /// Shares the guided operation's dependency-work allowance.
    #[serde(default)]
    pub guidance_action_requirements: ActionRequirementGuidance,
    #[serde(default)]
    pub guidance_transition_order: GuidanceTransitionOrder,
}
fn default_discovery_calls() -> usize {
    1
}

impl Default for WorkAllowance {
    fn default() -> Self {
        Self {
            discovery_calls: 1,
            winners: 1,
            vocabulary_work: 64,
            binder_page_size: 100,
            binder_search_limit: 65_536,
            binder_tuple_vocabulary: None,
            array_initial_limit: 1_000,
            array_rounds: 15,
            dependency_demands: 64,
            dependency_paths: 16,
            dependency_links: 8,
            dependency_work: 512,
            dependency_helpers: 128,
            guidance_action_requirements: ActionRequirementGuidance::Disabled,
            guidance_transition_order: GuidanceTransitionOrder::PredecessorOnly,
        }
    }
}
impl WorkAllowance {
    /// Let prerequisite traversal use half the remaining work, leaving the
    /// rest for joining the new Boolean frontiers it discovers.
    pub(crate) fn prerequisite_allowance(&self, used: usize) -> Self {
        Self {
            dependency_work: used.min(self.dependency_work)
                + self.dependency_work.saturating_sub(used) / 2,
            ..*self
        }
    }

    /// Keep half the discovery/page allowance available to ordinary search.
    /// Zero for a one-unit budget: it cannot fairly support both producers.
    pub(crate) fn read_frontier_reservation(&self) -> (usize, usize) {
        (self.dependency_work / 2, self.binder_page_size / 2)
    }

    fn widen(&mut self) {
        self.winners = self.winners.saturating_mul(2);
        self.binder_search_limit = self
            .binder_search_limit
            .saturating_mul(2)
            .min(usize::MAX - 1);
        self.array_initial_limit = self
            .array_initial_limit
            .saturating_mul(2)
            .min((usize::MAX - 1) >> (self.array_rounds - 1));
        self.dependency_demands = self.dependency_demands.saturating_mul(2);
        self.dependency_paths = self.dependency_paths.saturating_mul(2);
        self.dependency_links = self.dependency_links.saturating_mul(2);
        self.dependency_work = self.dependency_work.saturating_mul(2);
        self.dependency_helpers = self.dependency_helpers.saturating_mul(2);
    }

    pub(crate) fn validate(&self) -> anyhow::Result<()> {
        anyhow::ensure!(
            self.vocabulary_work > 0,
            "vocabulary growth needs a positive allowance"
        );
        anyhow::ensure!(self.winners > 0, "candidate groups need a winner");
        anyhow::ensure!(
            self.binder_page_size > 0
                && self.binder_search_limit > 0
                && self.binder_search_limit < usize::MAX,
            "invalid binder allowance"
        );
        anyhow::ensure!(
            self.array_initial_limit > 0
                && self.array_rounds > 0
                && self.array_rounds <= usize::BITS as usize
                && self.array_initial_limit <= (usize::MAX - 1) >> (self.array_rounds - 1),
            "invalid array allowance"
        );
        anyhow::ensure!(
            [
                self.dependency_demands,
                self.dependency_paths,
                self.dependency_links,
                self.dependency_work,
                self.dependency_helpers
            ]
            .into_iter()
            .all(|n| n > 0),
            "invalid dependency allowance"
        );
        Ok(())
    }
}

/// Handles are scoped to one offer. The engine rejects a retained/stale handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperationId {
    pub(crate) model: u64,
    pub(crate) offer: u64,
    pub(crate) index: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum OperationKind {
    ReadSupport,
    PolicyCandidates,
    CountermodelCandidates,
    DiscoverDependencies,
    DependencyRequest(usize),
    Binder(SearchPhase),
    GuardedReads,
    ExpandArray,
    GrowVocabulary,
    ArrayCandidates,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffortOperation {
    pub id: OperationId,
    pub kind: OperationKind,
    /// Symbolic helper/bindings for dependency requests; never an e-class ID.
    pub description: String,
}
pub struct EffortContext<'a> {
    pub model: u64,
    pub graph_version: u64,
    pub depth: u16,
    pub refinement_step: u32,
    pub pending_instances: usize,
    pub operations: &'a [EffortOperation],
}
pub enum EffortDecision {
    /// The configured producer is exhausted. Stop as inconclusive without
    /// concrete counterexample validation or another abstract search pass.
    Stop,
    Execute {
        operation: OperationId,
        allowance: WorkAllowance,
    },
    ReturnToDriver,
}
/// A phase has multiple independently resumable compiled rule pages. Only the
/// policy chooses among the pending rules; the matcher executes that choice.
pub struct BinderEffortContext<'a> {
    pub phase: SearchPhase,
    pub pending_rules: &'a [(usize, String)],
    pub rule_count: usize,
    pub background_rules: &'a HashSet<String>,
}
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct WorkReport {
    pub candidates_returned: usize,
    pub selected: usize,
    #[serde(default)]
    pub discovery_calls: usize,
    #[serde(default)]
    pub discovery_disabled: bool,
    pub examined_substitutions: usize,
    pub returned_substitutions: usize,
    pub cache_hit: bool,
    pub dependency_work: usize,
    pub vocabulary_work: usize,
    pub terms_added: usize,
    pub budget_exhausted: bool,
    pub continuable: bool,
    pub array_exhausted: bool,
    #[serde(default)]
    pub undetermined_frontiers: usize,
    pub selected_instances: Vec<String>,
}
pub enum EffortEvent<'a> {
    NewProblem,
    BeginPass {
        model: u64,
        depth: u16,
        refinement_step: u32,
    },
    Completed {
        operation: OperationKind,
        report: &'a WorkReport,
    },
    BinderPage {
        phase: SearchPhase,
        rule: usize,
        rule_count: usize,
        report: &'a WorkReport,
    },
    Installed {
        abstract_id: &'a str,
        assertions_added: u64,
    },
    SolverResult {
        depth: u16,
        result: &'a str,
    },
}

pub trait ProofEffort {
    fn discovery_feedback(&self) -> serde_json::Value {
        serde_json::Value::Null
    }
    fn allows_concrete_validation(&self) -> bool {
        true
    }
    fn uses_countermodel_refinement(&self) -> bool {
        false
    }

    fn choose(&mut self, context: &EffortContext<'_>) -> EffortDecision;
    fn choose_binder_rule(&mut self, context: &BinderEffortContext<'_>) -> Option<usize>;
    fn observe(&mut self, _event: &EffortEvent<'_>) {}
    fn egraph_builder(&self) -> Box<dyn ArrayEGraphBuilder>;
    fn requires_property_cone(&self) -> bool;
}

#[derive(Clone, Copy)]
enum Stage {
    GuidanceFollowup,
    Dependencies,
    Grow,
    Witnesses,
    Guards,
    Build,
    Arrays,
    Triggered,
    Conflicts,
    Expand,
    Return,
}
/// Default ordering and scheduling. After exhausting the initial staged search,
/// alternate wider search/selection allowances with bounded vocabulary growth.
/// Return after each pass so the driver can enforce external limits.
pub struct DefaultEffort {
    prefer_axioms: bool,
    axiom_prefix: super::prefer_axioms::AxiomPrefix,
    countermodel_refinement: bool,
    guidance_work: usize,
    countermodel_model: Option<u64>,
    guidance_followup: Option<WorkAllowance>,
    allowance: WorkAllowance,
    initial_allowance: WorkAllowance,
    retry: bool,
    grow_next: bool,
    retrying: bool,
    array_exhausted: bool,
    egraph_builder: Box<dyn ArrayEGraphBuilder>,
    stage: Stage,
    model: u64,
    step: u32,
    dependency_model: Option<u64>,
    discovered_this_pass: bool,
    dependency_slices: usize,
    dependency_slice_limit: usize,
    dependency_request_limit: usize,
    requests: HashSet<usize>,
    next_request: usize,
    next_rule: HashMap<SearchPhase, usize>,
}
impl Default for DefaultEffort {
    fn default() -> Self {
        Self {
            prefer_axioms: false,
            axiom_prefix: Default::default(),
            countermodel_refinement: false,
            guidance_work: 1024,
            countermodel_model: None,
            guidance_followup: None,
            allowance: WorkAllowance::default(),
            initial_allowance: WorkAllowance::default(),
            retry: false,
            grow_next: false,
            retrying: false,
            array_exhausted: false,
            egraph_builder: Box::<SourceThenFullEGraphBuilder>::default(),
            stage: Stage::Dependencies,
            model: 0,
            step: 0,
            dependency_model: None,
            discovered_this_pass: false,
            dependency_slices: 0,
            dependency_slice_limit: 8,
            dependency_request_limit: 32,
            requests: HashSet::new(),
            next_request: 0,
            next_rule: HashMap::new(),
        }
    }
}
impl DefaultEffort {
    /// Bound the dependency prefix of each pass, leaving turns for general
    /// binder and array matching. Continuation state belongs to the searches
    /// and survives this scheduling limit.
    pub fn with_dependency_burst_limits(mut self, slices: usize, requests: usize) -> Self {
        assert!(
            slices > 0,
            "dependency discovery needs a positive slice limit"
        );
        self.dependency_slice_limit = slices;
        self.dependency_request_limit = requests;
        self
    }

    /// Try a bounded array/background-axiom sweep before the standard schedule.
    pub fn with_prefer_axioms(mut self, enabled: bool) -> Self {
        self.prefer_axioms = enabled;
        self
    }
    /// After a successful guided batch, allow one bounded dependency search
    /// before installing the combined batch. None returns immediately instead.
    pub fn with_guidance_followup(mut self, allowance: Option<WorkAllowance>) -> Self {
        if let Some(allowance) = allowance {
            allowance
                .validate()
                .expect("valid guidance follow-up allowance");
        }
        self.guidance_followup = allowance;
        self
    }

    pub fn with_countermodel_refinement(mut self, enabled: bool) -> Self {
        self.countermodel_refinement = enabled;
        self
    }

    /// Fixed work per guided trace, independent of ordinary-search widening.
    pub fn with_guidance_work(mut self, work: usize) -> Self {
        assert!(work > 0, "guided tracing needs a positive work allowance");
        self.guidance_work = work;
        self
    }

    pub fn with_winners_per_group(mut self, winners: usize) -> Self {
        assert!(winners > 0, "candidate groups need a winner");
        self.allowance.winners = winners;
        self.initial_allowance = self.allowance;
        self
    }
    pub fn with_allowance(mut self, allowance: WorkAllowance) -> Self {
        allowance.validate().expect("valid effort allowance");
        self.allowance = allowance;
        self.initial_allowance = allowance;
        self
    }
    pub fn with_egraph_builder(mut self, builder: Box<dyn ArrayEGraphBuilder>) -> Self {
        self.egraph_builder = builder;
        self
    }

    /// Decisions made before the ordinary `Stage` schedule runs at all: the
    /// countermodel-guided pass (once per model) and its optional bounded
    /// follow-up. Both return straight to the driver on completion (see
    /// `observe`'s `Completed` handling) rather than resuming the ordinary
    /// schedule mid-pass, so neither needs a real slot in `Stage`'s rotation.
    fn preempt(&self, context: &EffortContext<'_>) -> Option<EffortDecision> {
        if matches!(self.stage, Stage::GuidanceFollowup) {
            return Some(
                match context
                    .operations
                    .iter()
                    .find(|op| op.kind == OperationKind::DiscoverDependencies)
                {
                    Some(operation) => EffortDecision::Execute {
                        operation: operation.id,
                        allowance: self.guidance_followup.expect("configured follow-up"),
                    },
                    None => EffortDecision::ReturnToDriver,
                },
            );
        }
        if self.countermodel_refinement
            && self.countermodel_model != Some(context.model)
            && !matches!(self.stage, Stage::Return)
        {
            if let Some(operation) = context
                .operations
                .iter()
                .find(|op| op.kind == OperationKind::CountermodelCandidates)
            {
                return Some(EffortDecision::Execute {
                    operation: operation.id,
                    // Keep guidance work fixed, independent of ordinary-search widening.
                    allowance: WorkAllowance {
                        dependency_work: self.guidance_work,
                        ..self.allowance
                    },
                });
            }
        }
        None
    }
}
impl ProofEffort for DefaultEffort {
    fn uses_countermodel_refinement(&self) -> bool {
        self.countermodel_refinement
    }

    fn choose(&mut self, context: &EffortContext<'_>) -> EffortDecision {
        if self.prefer_axioms {
            if let Some(decision) = self.axiom_prefix.choose(context, self.initial_allowance) {
                return decision;
            }
        }
        if let Some(decision) = self.preempt(context) {
            return decision;
        }
        loop {
            let find = |kind| context.operations.iter().find(|op| op.kind == kind);
            let operation = match self.stage {
                Stage::Dependencies => {
                    if self.step % 8 == 7 {
                        self.stage = Stage::Witnesses;
                        continue;
                    }
                    if !self.discovered_this_pass {
                        find(OperationKind::DiscoverDependencies)
                    } else if self.requests.len() < self.dependency_request_limit {
                        context
                            .operations
                            .iter()
                            .filter_map(|op| match op.kind {
                                OperationKind::DependencyRequest(i)
                                    if !self.requests.contains(&i) =>
                                {
                                    Some((i, op))
                                }
                                _ => None,
                            })
                            .min_by_key(|(i, _)| (*i < self.next_request, *i))
                            .map(|(_, op)| op)
                    } else {
                        None
                    }
                }
                Stage::Grow => find(OperationKind::GrowVocabulary),
                Stage::Witnesses => find(OperationKind::Binder(SearchPhase::Witnesses)),
                Stage::Guards => find(OperationKind::GuardedReads),
                Stage::Build if self.retrying => find(OperationKind::ArrayCandidates),
                Stage::Build => find(OperationKind::ExpandArray),
                Stage::Arrays => find(OperationKind::ArrayCandidates),
                Stage::Triggered => find(OperationKind::Binder(SearchPhase::TriggeredConflicts)),
                Stage::Conflicts => find(OperationKind::Binder(SearchPhase::Conflicts)),
                Stage::Expand => find(OperationKind::Binder(SearchPhase::Expand)),
                // `GuidanceFollowup` never reaches this loop: `preempt` always
                // intercepts it first. Listed only for match exhaustiveness.
                Stage::Return | Stage::GuidanceFollowup => return EffortDecision::ReturnToDriver,
            };
            if let Some(operation) = operation {
                return EffortDecision::Execute {
                    operation: operation.id,
                    allowance: self.allowance,
                };
            }
            self.stage = match self.stage {
                Stage::Grow => Stage::Dependencies,
                Stage::Dependencies => Stage::Witnesses,
                Stage::Witnesses => Stage::Guards,
                Stage::Guards => Stage::Build,
                Stage::Build if self.retrying => Stage::Triggered,
                Stage::Build => Stage::Expand,
                Stage::Arrays => Stage::Triggered,
                Stage::Triggered => Stage::Conflicts,
                Stage::Conflicts if self.retrying => Stage::Expand,
                // `GuidanceFollowup` never reaches this loop either (see the
                // arm above); grouped here only so this match stays exhaustive.
                Stage::Conflicts | Stage::Expand | Stage::Return | Stage::GuidanceFollowup => {
                    if self.array_exhausted {
                        self.retry = true;
                    }
                    Stage::Return
                }
            };
        }
    }
    fn choose_binder_rule(&mut self, context: &BinderEffortContext<'_>) -> Option<usize> {
        if self.axiom_prefix.active() {
            return self.axiom_prefix.choose_binder_rule(context);
        }
        let next = self.next_rule.get(&context.phase).copied().unwrap_or(0);
        context
            .pending_rules
            .iter()
            .min_by_key(|(i, _)| {
                (i + context.rule_count - next % context.rule_count) % context.rule_count
            })
            .map(|(i, _)| *i)
    }
    fn observe(&mut self, event: &EffortEvent<'_>) {
        if self.axiom_prefix.observe(event) {
            return;
        }
        match event {
            EffortEvent::NewProblem => {
                self.countermodel_model = None;
                self.next_rule.clear();
                self.dependency_model = None;
                self.next_request = 0;
                self.model = 0;
                self.allowance = self.initial_allowance;
                self.retry = false;
                self.retrying = false;
                self.grow_next = false;
                self.array_exhausted = false;
            }
            EffortEvent::BeginPass {
                model,
                refinement_step,
                ..
            } => {
                if self.model != *model {
                    self.dependency_model = None;
                    self.next_request = 0;
                    self.allowance = self.initial_allowance;
                    self.retry = false;
                    self.grow_next = false;
                    self.retrying = false;
                    self.array_exhausted = false;
                }
                self.model = *model;
                self.step = *refinement_step;
                self.stage = Stage::Dependencies;
                if self.retry {
                    self.retrying = true;
                    self.dependency_model = None;
                    if self.grow_next {
                        self.stage = Stage::Grow;
                    } else {
                        self.allowance.widen();
                    }
                    self.grow_next = !self.grow_next;
                    self.retry = false;
                }
                // Completed discovery need not run again, but its directed
                // requests still get a bounded, rotating turn on each pass.
                self.discovered_this_pass = self.dependency_model == Some(*model);
                self.dependency_slices = 0;
                self.requests.clear();
            }
            EffortEvent::BinderPage {
                phase,
                rule,
                rule_count,
                ..
            } => {
                self.next_rule.insert(*phase, (rule + 1) % rule_count);
            }
            EffortEvent::Completed { operation, report } => {
                if matches!(self.stage, Stage::GuidanceFollowup) {
                    self.stage = Stage::Return;
                    return;
                }
                if *operation == OperationKind::CountermodelCandidates {
                    self.countermodel_model = Some(self.model);
                    if report.selected > 0 && self.guidance_followup.is_some() {
                        self.stage = Stage::GuidanceFollowup;
                        return;
                    }
                }
                if report.selected > 0 {
                    self.retry = false;
                    self.stage = Stage::Return;
                    return;
                }
                self.stage = match operation {
                    OperationKind::ReadSupport
                    | OperationKind::CountermodelCandidates
                    | OperationKind::PolicyCandidates => self.stage,
                    OperationKind::GrowVocabulary => Stage::Dependencies,
                    OperationKind::DiscoverDependencies => {
                        self.dependency_slices += 1;
                        // Bound the burst so general matching and the driver's
                        // cooperative timeout still get turns. Pending symbolic
                        // work survives the burst and is resumed next time.
                        let resume = report.continuable
                            && self.dependency_slices < self.dependency_slice_limit;
                        // Reaching a scheduling limit is not exhaustion of the
                        // model-local discovery cursor. Resume it next pass.
                        self.dependency_model = (!report.continuable).then_some(self.model);
                        self.discovered_this_pass = !resume;
                        Stage::Dependencies
                    }
                    OperationKind::DependencyRequest(i) => {
                        self.requests.insert(*i);
                        self.next_request = i.saturating_add(1);
                        Stage::Dependencies
                    }
                    OperationKind::Binder(SearchPhase::Witnesses) => Stage::Guards,
                    OperationKind::GuardedReads => Stage::Build,
                    OperationKind::ExpandArray if report.array_exhausted => {
                        self.array_exhausted = true;
                        Stage::Expand
                    }
                    OperationKind::ExpandArray => Stage::Arrays,
                    OperationKind::ArrayCandidates => Stage::Triggered,
                    OperationKind::Binder(SearchPhase::TriggeredConflicts) => Stage::Conflicts,
                    OperationKind::Binder(SearchPhase::Conflicts) if self.retrying => Stage::Expand,
                    OperationKind::Binder(SearchPhase::Conflicts | SearchPhase::Expand) => {
                        if self.array_exhausted {
                            self.retry = true;
                        }
                        Stage::Return
                    }
                };
            }
            _ => {}
        }
    }
    fn egraph_builder(&self) -> Box<dyn ArrayEGraphBuilder> {
        self.egraph_builder.clone_box()
    }
    fn requires_property_cone(&self) -> bool {
        self.egraph_builder.requires_property_cone()
    }
}

impl WorkReport {
    pub(crate) fn from_batch(batch: &crate::rule_matching::candidate::InstantiationBatch) -> Self {
        Self {
            candidates_returned: batch.candidates.len(),
            selected: batch.selected().count(),
            examined_substitutions: batch.search.examined_substitutions,
            returned_substitutions: batch.search.returned_substitutions,
            cache_hit: batch.search.cache_hit,
            budget_exhausted: !batch.search.budget_exhausted_rules.is_empty(),
            continuable: !batch.search.continuable_rules.is_empty(),
            selected_instances: batch
                .selected()
                .map(|c| c.provenance.abstract_instantiation_id().to_owned())
                .collect(),
            ..Self::default()
        }
    }
}

/// Execution observations use the existing profiling output, linked to selected
/// abstract instances. They describe observed work, not causal proof credit.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffortRecord {
    pub model_version: u64,
    pub graph_version_before: u64,
    pub graph_version: u64,
    pub pending_instances: usize,
    pub kind: EffortRecordKind,
    pub operation_id: Option<OperationId>,
    pub operation: String,
    /// Symbolic choice, including dependency bindings rather than request indices.
    pub chosen: String,
    pub offered: Vec<String>,
    pub allowance: Option<WorkAllowance>,
    pub report: WorkReport,
    pub candidates: Vec<EffortCandidate>,
    pub choice_elapsed_secs: f64,
    pub elapsed_secs: f64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EffortRecordKind {
    Operation,
    BinderPage,
    ReturnToDriver,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EffortCandidate {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub countermodel_origin: Option<crate::rule_matching::provenance::CountermodelOrigin>,
    pub abstract_instantiation_id: String,
    pub selected: bool,
    pub rule: String,
    pub term_hash: String,
    pub substitution: Vec<crate::rule_matching::provenance::InstantiationSubstitution>,
}

impl EffortCandidate {
    pub(crate) fn from_batch(
        batch: &crate::rule_matching::candidate::InstantiationBatch,
    ) -> Vec<Self> {
        batch
            .candidates
            .iter()
            .map(|candidate| Self {
                countermodel_origin: candidate.provenance.countermodel_origin().cloned(),
                abstract_instantiation_id: candidate
                    .provenance
                    .abstract_instantiation_id()
                    .to_owned(),
                selected: candidate.selected,
                rule: candidate.rule.name().to_owned(),
                term_hash: crate::training::canonical_term_hash(&candidate.expression),
                substitution: candidate.provenance.relative_substitution(),
            })
            .collect()
    }
}

#[cfg(test)]
mod continuation_tests {
    use super::*;

    #[test]
    fn countermodel_policy_falls_back_after_a_truncated_trace_and_retries_new_models() {
        let mut policy = DefaultEffort::default().with_countermodel_refinement(true);
        for (model, expect_trace) in [(1, true), (1, false), (2, true)] {
            policy.observe(&EffortEvent::BeginPass {
                model,
                depth: 2,
                refinement_step: 0,
            });
            let operations = [
                OperationKind::CountermodelCandidates,
                OperationKind::DiscoverDependencies,
            ]
            .into_iter()
            .enumerate()
            .map(|(index, kind)| EffortOperation {
                id: OperationId {
                    model,
                    offer: 1,
                    index,
                },
                kind,
                description: String::new(),
            })
            .collect::<Vec<_>>();
            let context = EffortContext {
                model,
                graph_version: 0,
                depth: 2,
                refinement_step: 0,
                pending_instances: 0,
                operations: &operations,
            };
            let EffortDecision::Execute { operation, .. } = policy.choose(&context) else {
                panic!("expected search")
            };
            assert_eq!(operation, operations[usize::from(!expect_trace)].id);
            if expect_trace {
                policy.observe(&EffortEvent::Completed {
                    operation: OperationKind::CountermodelCandidates,
                    report: &WorkReport {
                        budget_exhausted: true,
                        ..Default::default()
                    },
                });
            }
        }
    }

    #[test]
    fn unfinished_dependencies_resume_but_eventually_yield_to_general_matching() {
        let mut policy = DefaultEffort::default();
        policy.observe(&EffortEvent::BeginPass {
            model: 1,
            depth: 4,
            refinement_step: 0,
        });
        let operations = [
            OperationKind::DiscoverDependencies,
            OperationKind::Binder(SearchPhase::Witnesses),
        ]
        .into_iter()
        .enumerate()
        .map(|(index, kind)| EffortOperation {
            id: OperationId {
                model: 1,
                offer: 1,
                index,
            },
            kind,
            description: String::new(),
        })
        .collect::<Vec<_>>();
        let context = EffortContext {
            model: 1,
            graph_version: 1,
            depth: 4,
            refinement_step: 0,
            pending_instances: 0,
            operations: &operations,
        };
        let mut slices = 0;
        loop {
            let EffortDecision::Execute { operation, .. } = policy.choose(&context) else {
                panic!("must give the general matcher a turn");
            };
            if operation == operations[1].id {
                break;
            }
            assert_eq!(operation, operations[0].id);
            slices += 1;
            assert!(
                slices < 100,
                "continuation must yield within a bounded burst"
            );
            policy.observe(&EffortEvent::Completed {
                operation: OperationKind::DiscoverDependencies,
                report: &WorkReport {
                    continuable: true,
                    budget_exhausted: true,
                    ..Default::default()
                },
            });
        }
        assert!(slices > 1, "a paused agenda must get a continuation");
    }
}

#[cfg(test)]
mod guidance_followup_tests {
    use super::*;

    #[test]
    fn policy_controls_whether_and_how_much_to_supplement_guidance() {
        let allowance = WorkAllowance {
            dependency_work: 3,
            winners: 2,
            ..Default::default()
        };
        for supplement in [None, Some(allowance)] {
            let mut policy = DefaultEffort::default()
                .with_countermodel_refinement(true)
                .with_guidance_followup(supplement);
            policy.observe(&EffortEvent::BeginPass {
                model: 1,
                depth: 0,
                refinement_step: 0,
            });
            let operations = [
                OperationKind::CountermodelCandidates,
                OperationKind::DiscoverDependencies,
            ]
            .into_iter()
            .enumerate()
            .map(|(index, kind)| EffortOperation {
                id: OperationId {
                    model: 1,
                    offer: 1,
                    index,
                },
                kind,
                description: String::new(),
            })
            .collect::<Vec<_>>();
            let context = EffortContext {
                model: 1,
                graph_version: 0,
                depth: 0,
                refinement_step: 0,
                pending_instances: 1,
                operations: &operations,
            };
            policy.observe(&EffortEvent::Completed {
                operation: OperationKind::CountermodelCandidates,
                report: &WorkReport {
                    selected: 1,
                    ..Default::default()
                },
            });
            match policy.choose(&context) {
                EffortDecision::Stop => panic!("ordinary effort must not stop"),
                EffortDecision::ReturnToDriver => assert!(supplement.is_none()),
                EffortDecision::Execute {
                    operation,
                    allowance: actual,
                } => {
                    assert_eq!(supplement, Some(actual));
                    assert_eq!(operation, operations[1].id);
                    // Even a continuable, empty supplemental search returns;
                    // it cannot consume the full ordinary search schedule.
                    policy.observe(&EffortEvent::Completed {
                        operation: OperationKind::DiscoverDependencies,
                        report: &WorkReport {
                            continuable: true,
                            budget_exhausted: true,
                            ..Default::default()
                        },
                    });
                    assert!(matches!(
                        policy.choose(&context),
                        EffortDecision::ReturnToDriver
                    ));
                }
            }
        }
    }
}

#[cfg(test)]
mod frontier_budget_tests {
    use super::*;

    #[test]
    fn frontier_reservation_is_bounded_and_retains_ordinary_work() {
        for work in [0, 1, 2, 3, 128, 512, usize::MAX] {
            let allowance = WorkAllowance {
                dependency_work: work,
                binder_page_size: work,
                ..Default::default()
            };
            let (discovery, matching) = allowance.read_frontier_reservation();
            assert_eq!(discovery, matching);
            assert!(discovery <= work / 2);
            if work > 0 {
                assert!(work - discovery > 0);
            }
        }
    }
}
