//! Composed policy for the abstract array/binder strategy.
//!
//! Cost construction, complete-instance selection and effort settings have one owner.
//! The effort policy chooses work; the engine validates and executes it.

pub mod bounded_conflicts;
pub mod decision_model;
pub(crate) mod discovery;
pub mod eager;
pub mod effort;
pub mod instance_selection;
pub(crate) mod instantiation;
pub mod llm;
mod prefer_axioms;
pub(crate) mod property_checks;
pub mod random;
pub(crate) mod read_support;
pub mod term_selection;
use crate::auxiliary_synthesis::ConditionalHistory;
use crate::instance_installation::full_unroll::FullUnrollStrategy;
use crate::policy::instance_selection::{InstantiationRanker, PreferSourceInstantiationRanker};
use crate::policy::term_selection::array::ArrayBMCCost;
use crate::policy::term_selection::context::TermCostContext;
use crate::policy::term_selection::TermCostFactory;
use crate::solver::PropertyCheckMode;
use crate::strategies::{Abstract, ProofStrategyExt, RefinementState};
use crate::theories::array::array_egraph_builder::SourceThenFullEGraphBuilder;
use crate::{ArrayProofPlan, SolverBackend};
pub use effort::{DefaultEffort, ProofEffort};

/// Executable policies selected by name. Each constructs its own proof plan.
#[derive(
    clap::ValueEnum, Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize,
)]
pub enum NamedPolicy {
    /// German's BMC-cost policy with batched winners and property assumptions.
    GermanFast,
    /// Try property-connected array axiom instances before general search.
    CountermodelGuided,
    /// Reserve a bounded source-tuple search after productive guided refinement.
    SourceTuples,
    /// Choose all axiom bindings in one Jev request, with ordinary fallback.
    OneShot,
    /// Choose axiom bindings sequentially, conditioned on earlier choices.
    ConditionalBinding,
    /// Choose an axiom and every binding in one LLM response, with ordinary fallback.
    #[value(alias = "llm-one-shot")]
    #[serde(rename = "llm", alias = "LlmOneShot", alias = "llm-one-shot")]
    Llm,
    /// Alternate bounded symbolic search with LLM fallback on the same model.
    #[serde(rename = "symbolic-llm")]
    SymbolicLlm,
    /// Uniformly sample well-sorted array-axiom proposals from the shared catalogue.
    RandomInstantiation,
}

/// Effective settings for countermodel-guided search, after applying run overrides.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResolvedGuidance {
    pub schedule: effort::GuidanceSchedule,
    pub work: usize,
    pub transition_order: effort::GuidanceTransitionOrder,
    pub action_requirements: effort::ActionRequirementGuidance,
}

impl ResolvedGuidance {
    fn countermodel_guided(run: &crate::YardbirdOptions) -> Self {
        Self {
            schedule: run.guidance_schedule.unwrap_or_default(),
            work: run.guidance_work.unwrap_or(1024),
            transition_order: run
                .guidance_transition_order
                .unwrap_or(effort::GuidanceTransitionOrder::PredecessorFirst),
            action_requirements: run
                .guidance_action_requirements
                .unwrap_or(effort::ActionRequirementGuidance::WhenUnproductive),
        }
    }
}

impl crate::YardbirdOptions {
    pub fn resolve_guidance(&self) -> anyhow::Result<Option<ResolvedGuidance>> {
        if matches!(
            self.policy,
            Some(NamedPolicy::CountermodelGuided | NamedPolicy::SourceTuples)
        ) {
            let guidance = ResolvedGuidance::countermodel_guided(self);
            anyhow::ensure!(
                guidance.work > 0,
                "--guidance-work requires a positive work limit"
            );
            return Ok(Some(guidance));
        }
        anyhow::ensure!(
            self.guidance_schedule.is_none()
                && self.guidance_work.is_none()
                && self.source_tuple_work.is_none()
                && self.guidance_transition_order.is_none()
                && self.guidance_action_requirements.is_none(),
            "guidance overrides require --policy countermodel-guided or source-tuples"
        );
        Ok(None)
    }
}

impl NamedPolicy {
    pub fn source_tuple_work(self, run: &crate::YardbirdOptions) -> usize {
        run.source_tuple_work
            .unwrap_or(if self == Self::SourceTuples { 100 } else { 0 })
    }

    pub fn uses_llm(self) -> bool {
        matches!(self, Self::Llm | Self::SymbolicLlm)
    }

    pub(crate) fn uses_decision_model(self) -> bool {
        matches!(self, Self::OneShot | Self::ConditionalBinding)
    }

    pub fn build_plan(self, run: &crate::YardbirdOptions) -> crate::ArrayProofPlan {
        match self {
            Self::RandomInstantiation => random::build_plan(run),
            Self::Llm | Self::SymbolicLlm => llm::build_plan(run),
            Self::GermanFast => run_german_fast(run),
            Self::CountermodelGuided | Self::SourceTuples => run_countermodel_guided(run, self),
            Self::OneShot => decision_model::build_plan(run, decision_model::BindingMode::OneShot),
            Self::ConditionalBinding => {
                decision_model::build_plan(run, decision_model::BindingMode::Conditional)
            }
        }
    }
}

fn run_german_fast(run: &crate::YardbirdOptions) -> crate::ArrayProofPlan {
    let policy = YardbirdPolicy::<ArrayBMCCost>::new(())
        .with_instantiation_ranker(Box::new(PreferSourceInstantiationRanker))
        .with_effort(
            DefaultEffort::default()
                .with_prefer_axioms(run.prefer_axioms)
                .with_egraph_builder(Box::<SourceThenFullEGraphBuilder>::default())
                .with_winners_per_group(20),
        );
    let policy = run.configure_eager_policy(policy);
    let strategy = Abstract::new(run.depth, run.run_ic3ia, policy, run.profiling_enabled())
        .with_countermodel_trace_work(run.countermodel_trace_work)
        .with_artifact_capture(run.build_array_artifact_capture())
        .with_theory_selection(run.theory.clone())
        .with_property_check_mode(PropertyCheckMode::Assumptions);
    let synthesis = run.build_aux_synthesis_config();
    let conditional_history = (!synthesis.is_off()).then(|| {
        Box::new(ConditionalHistory::<ArrayBMCCost>::new(synthesis, ()))
            as Box<dyn ProofStrategyExt<RefinementState>>
    });
    ArrayProofPlan {
        solver: SolverBackend::Z3,
        instantiation_strategy: Box::new(FullUnrollStrategy::new()),
        strategy: Box::new(strategy),
        conditional_history,
    }
}

fn countermodel_guided_policy(
    run: &crate::YardbirdOptions,
    preset: NamedPolicy,
) -> YardbirdPolicy<ArrayBMCCost> {
    let guidance = ResolvedGuidance::countermodel_guided(run);
    let followup = (guidance.schedule == effort::GuidanceSchedule::Supplement).then_some(
        effort::WorkAllowance {
            winners: 20,
            dependency_work: 128,
            dependency_demands: 16,
            dependency_paths: 4,
            dependency_links: 4,
            dependency_helpers: 32,
            ..Default::default()
        },
    );
    let ordinary = DefaultEffort::default()
        .with_prefer_axioms(run.prefer_axioms)
        .with_countermodel_refinement(true)
        .with_guidance_work(guidance.work)
        .with_allowance(effort::WorkAllowance {
            guidance_action_requirements: guidance.action_requirements,
            guidance_transition_order: guidance.transition_order,
            ..Default::default()
        })
        .with_guidance_followup(followup)
        .with_egraph_builder(Box::<SourceThenFullEGraphBuilder>::default())
        .with_winners_per_group(20);
    let policy = YardbirdPolicy::<ArrayBMCCost>::new(())
        .with_instantiation_ranker(run.build_instantiation_ranker());
    let policy = if run.guided_read_support {
        policy.with_effort(read_support::ReadSupportEffort::new(
            ordinary,
            effort::WorkAllowance {
                dependency_work: 2048,
                winners: 20,
                ..Default::default()
            },
        ))
    } else if preset.source_tuple_work(run) > 0 {
        policy.with_effort(bounded_conflicts::BoundedConflictsEffort::new(
            ordinary,
            effort::WorkAllowance {
                winners: 20,
                binder_page_size: preset.source_tuple_work(run),
                binder_tuple_vocabulary: Some(if run.source_tuple_witnesses {
                    effort::BinderTupleVocabulary::Witnesses
                } else {
                    effort::BinderTupleVocabulary::Property
                }),
                ..Default::default()
            },
        ))
    } else {
        policy.with_effort(ordinary)
    };
    run.configure_eager_policy(policy)
}

fn run_countermodel_guided(
    run: &crate::YardbirdOptions,
    preset: NamedPolicy,
) -> crate::ArrayProofPlan {
    let policy = countermodel_guided_policy(run, preset);
    let strategy = Abstract::new(run.depth, run.run_ic3ia, policy, run.profiling_enabled())
        .with_guided_exact_grounding(run.guided_exact_grounding)
        .with_guided_read_frontiers(run.guided_read_frontiers)
        .with_guided_read_support(run.guided_read_support)
        .with_countermodel_trace_work(run.countermodel_trace_work)
        .with_artifact_capture(run.build_array_artifact_capture())
        .with_theory_selection(run.theory.clone())
        .with_property_check_mode(PropertyCheckMode::Assumptions);
    let synthesis = run.build_aux_synthesis_config();
    let conditional_history = (!synthesis.is_off()).then(|| {
        Box::new(ConditionalHistory::<ArrayBMCCost>::new(synthesis, ()))
            as Box<dyn ProofStrategyExt<RefinementState>>
    });
    ArrayProofPlan {
        solver: run.solver,
        instantiation_strategy: Box::new(FullUnrollStrategy::new()),
        strategy: Box::new(strategy),
        conditional_history,
    }
}

/// One policy configuration, retaining the existing term and ranker seams.
pub struct YardbirdPolicy<F: TermCostFactory> {
    term_config: F::Config,
    instances: Box<dyn InstantiationRanker>,
    effort: Box<dyn ProofEffort>,
    eager: Option<eager::EagerInstantiation>,
    discovery: Option<Box<dyn discovery::InstanceDiscovery>>,
}

pub(crate) struct PolicyParts<'a, C> {
    pub term_config: &'a C,
    pub ranker: &'a dyn InstantiationRanker,
    pub effort: &'a mut dyn ProofEffort,
    pub discovery: &'a mut Option<Box<dyn discovery::InstanceDiscovery>>,
}

impl<F: TermCostFactory> YardbirdPolicy<F> {
    pub fn new(term_config: F::Config) -> Self {
        Self {
            term_config,
            instances: Box::new(PreferSourceInstantiationRanker),
            effort: Box::<DefaultEffort>::default(),
            eager: None,
            discovery: None,
        }
    }

    pub fn with_term_config(mut self, config: F::Config) -> Self {
        self.term_config = config;
        self
    }

    pub(crate) fn with_discovery(
        mut self,
        discovery: impl discovery::InstanceDiscovery + 'static,
    ) -> Self {
        self.discovery = Some(Box::new(discovery));
        self
    }

    pub(crate) fn has_input_binder_discovery(&self) -> bool {
        self.discovery
            .as_ref()
            .is_some_and(|d| d.supports_input_binders())
    }

    pub(crate) fn has_discovery(&self) -> bool {
        self.discovery.is_some()
    }

    pub fn with_eager_instantiation(mut self, config: eager::EagerInstantiation) -> Self {
        self.eager = Some(config);
        self
    }

    pub(crate) fn eager_seeder(&self) -> Option<Box<dyn crate::strategies::eager::InstanceSeeder>>
    where
        F: 'static,
    {
        self.eager.map(|config| {
            Box::new(crate::strategies::eager::CostGuidedSeeder::<F>::new(
                self.term_config.clone(),
                config,
            )) as Box<dyn crate::strategies::eager::InstanceSeeder>
        })
    }

    pub fn with_instantiation_ranker(mut self, ranker: Box<dyn InstantiationRanker>) -> Self {
        self.instances = ranker;
        self
    }

    pub(crate) fn with_boxed_effort(mut self, effort: Box<dyn ProofEffort>) -> Self {
        self.effort = effort;
        self
    }

    pub fn with_effort(mut self, effort: impl ProofEffort + 'static) -> Self {
        self.effort = Box::new(effort);
        self
    }

    pub fn term_cost(&self, context: &TermCostContext, depth: u32) -> F {
        F::from_context(context, depth, &self.term_config)
    }

    pub fn instantiation_ranker(&self) -> &dyn InstantiationRanker {
        self.instances.as_ref()
    }

    pub fn effort(&self) -> &dyn ProofEffort {
        self.effort.as_ref()
    }
    pub fn effort_mut(&mut self) -> &mut dyn ProofEffort {
        self.effort.as_mut()
    }
    pub(crate) fn parts(&mut self) -> PolicyParts<'_, F::Config> {
        PolicyParts {
            term_config: &self.term_config,
            ranker: self.instances.as_ref(),
            effort: self.effort.as_mut(),
            discovery: &mut self.discovery,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::policy::term_selection::array::ArrayAstSize;
    use clap::{Parser, ValueEnum};

    #[test]
    fn both_guided_presets_install_the_requested_whole_instance_ranker() {
        for name in ["countermodel-guided", "source-tuples"] {
            for ranker in crate::InstantiationRankerStrategy::value_variants() {
                let run = crate::YardbirdOptions::try_parse_from([
                    "yardbird",
                    "--policy",
                    name,
                    "--instantiation-ranker",
                    &ranker.to_string(),
                ])
                .unwrap();
                let policy = countermodel_guided_policy(&run, run.policy.unwrap());
                assert_eq!(
                    format!("{:?}", policy.instantiation_ranker()),
                    format!("{:?}", run.build_instantiation_ranker()),
                    "{name} with {ranker}"
                );
            }
        }
    }

    #[test]
    fn countermodel_plan_runs_guidance_and_configures_the_supplement_directly() {
        use smt2parser::{concrete::SyntaxBuilder, vmt::VMTModel, CommandStream};

        let input = r#"
            (declare-fun a () (Array Int Int))
            (define-fun init () Bool (!
              (forall ((i Int)) (= (select a i) 0)) :init true))
            (define-fun trans () Bool (! true :trans true))
            (define-fun prop () Bool (!
              (= (select (store a 1 7) 1) 7) :invar-property 0))
        "#;
        for schedule in [
            effort::GuidanceSchedule::Immediate,
            effort::GuidanceSchedule::Supplement,
        ] {
            let mut run = crate::YardbirdOptions::from_filename("guided.vmt".into());
            run.depth = 1;
            run.profile = true;
            run.guidance_schedule = Some(schedule);
            run.guidance_work = (schedule == effort::GuidanceSchedule::Supplement).then_some(4096);
            if schedule == effort::GuidanceSchedule::Supplement {
                run.guidance_transition_order = Some(effort::GuidanceTransitionOrder::CurrentFirst);
                run.guidance_action_requirements = Some(effort::ActionRequirementGuidance::Always);
            }
            // Direct dispatch must work even without run.policy set.
            let plan = NamedPolicy::CountermodelGuided.build_plan(&run);
            let model = VMTModel::checked_from(
                CommandStream::new(input.as_bytes(), SyntaxBuilder, None)
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap(),
            )
            .unwrap();
            let mut driver = crate::Driver::new(model, plan.instantiation_strategy, plan.solver)
                .with_profiler(run.build_profiler())
                .with_wall_timeout(Some(std::time::Duration::from_secs(10)));
            let result = driver.check_strategy(run.depth, plan.strategy).unwrap();
            assert!(!result.counterexample);
            let record = result
                .profiling
                .cost_records
                .iter()
                .find(|record| {
                    record.effort.iter().any(|operation| {
                        operation.operation == "CountermodelCandidates"
                            && operation.report.selected > 0
                    })
                })
                .expect("the named plan must select guided instances");
            let guided = record
                .effort
                .iter()
                .position(|operation| {
                    operation.operation == "CountermodelCandidates" && operation.report.selected > 0
                })
                .unwrap();
            assert_eq!(record.effort[guided].allowance.unwrap().winners, 20);
            assert_eq!(
                record.effort[guided].allowance.unwrap().dependency_work,
                run.guidance_work.unwrap_or(1024)
            );
            assert_eq!(
                record.effort[guided]
                    .allowance
                    .unwrap()
                    .guidance_transition_order,
                run.guidance_transition_order
                    .unwrap_or(effort::GuidanceTransitionOrder::PredecessorFirst)
            );
            assert_eq!(
                record.effort[guided]
                    .allowance
                    .unwrap()
                    .guidance_action_requirements,
                run.guidance_action_requirements
                    .unwrap_or(effort::ActionRequirementGuidance::WhenUnproductive)
            );
            let followup = record.effort.get(guided + 1);
            if schedule == effort::GuidanceSchedule::Supplement {
                let followup =
                    followup.expect("supplement must run before returning to the driver");
                assert_eq!(followup.operation, "DiscoverDependencies");
                let allowance = followup.allowance.unwrap();
                assert_eq!(allowance.winners, 20);
                assert_eq!(allowance.dependency_work, 128);
                assert_eq!(allowance.dependency_demands, 16);
                assert_eq!(allowance.dependency_paths, 4);
                assert_eq!(allowance.dependency_links, 4);
                assert_eq!(allowance.dependency_helpers, 32);
            } else {
                assert_eq!(followup.unwrap().operation, "ReturnToDriver");
            }
        }
    }

    #[test]
    #[should_panic(expected = "candidate groups need a winner")]
    fn zero_winner_allowance_is_invalid() {
        let _ = YardbirdPolicy::<ArrayAstSize>::new(())
            .with_effort(DefaultEffort::default().with_winners_per_group(0));
    }
}
