use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use yardbird::{
    auxiliary_synthesis::AuxSynthesisConfig,
    policy::{
        effort::{ActionRequirementGuidance, GuidanceSchedule, GuidanceTransitionOrder},
        NamedPolicy,
    },
    solver::PropertyCheckMode,
    CostFunction, EGraphBuilderStrategy, InstantiationRankerStrategy, InstantiationStrategyType,
    SolverBackend, Strategy, TheorySelection, YardbirdOptions,
};

/// Use CLI value names in Garden files without changing Yardbird's options JSON.
pub(crate) mod optional_value_enum {
    use clap::ValueEnum;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S: Serializer, T: ValueEnum>(
        value: &Option<T>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        match value {
            Some(value) => serializer.serialize_some(value.to_possible_value().unwrap().get_name()),
            None => serializer.serialize_none(),
        }
    }

    pub fn deserialize<'de, D: Deserializer<'de>, T: ValueEnum>(
        deserializer: D,
    ) -> Result<Option<T>, D::Error> {
        Option::<String>::deserialize(deserializer)?
            .map(|value| T::from_str(&value, false).map_err(serde::de::Error::custom))
            .transpose()
    }
}

/// Garden YAML uses the same ownership names as Yardbird's --theory flag.
mod theory_name {
    use serde::{Deserialize, Deserializer, Serializer};
    use yardbird::TheorySelection;

    pub fn serialize<S: Serializer>(
        value: &TheorySelection,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_str(value)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<TheorySelection, D::Error> {
        String::deserialize(deserializer)?
            .parse()
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GlobalConfig {
    pub examples_dir: PathBuf,
    pub timeout_seconds: u64,
    pub retry_count: usize,
    #[serde(default = "default_jobs")]
    pub jobs: usize,
    #[serde(default)]
    pub benchmark_limit: Option<usize>,
    #[serde(default = "default_sample_seed")]
    pub sample_seed: u64,
    #[serde(default)]
    pub require_array_reads_and_writes: bool,
    pub output_format: String,
    pub include_patterns: Vec<String>,
    pub exclude_patterns: Vec<String>,
}

fn default_jobs() -> usize {
    1
}

fn default_sample_seed() -> u64 {
    0
}

impl Default for GlobalConfig {
    fn default() -> Self {
        Self {
            examples_dir: PathBuf::from("examples"),
            timeout_seconds: 30,
            retry_count: 2,
            jobs: default_jobs(),
            benchmark_limit: None,
            sample_seed: default_sample_seed(),
            require_array_reads_and_writes: false,
            output_format: "json".to_string(),
            include_patterns: vec![],
            exclude_patterns: vec![],
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ParameterMatrix {
    #[serde(default, with = "theory_name")]
    pub theory: TheorySelection,
    #[serde(default)]
    pub no_guided_fallback: bool,
    #[serde(default)]
    pub decision_model: yardbird::policy::decision_model::DecisionModelOptions,
    #[serde(default)]
    pub llm: yardbird::policy::llm::LlmOptions,
    #[serde(default)]
    pub random: yardbird::policy::random::RandomOptions,

    /// Named policy; its fixed choices take precedence over individual settings.
    #[serde(default, with = "optional_value_enum")]
    pub policy: Option<NamedPolicy>,
    /// Used by countermodel-guided and source-tuples; omitted means immediate.
    #[serde(default, with = "optional_value_enum")]
    pub guidance_schedule: Option<GuidanceSchedule>,
    #[serde(default)]
    pub guidance_work: Option<usize>,
    #[serde(default)]
    pub source_tuple_work: Option<usize>,
    #[serde(default, with = "optional_value_enum")]
    pub guidance_transition_order: Option<GuidanceTransitionOrder>,
    #[serde(default, with = "optional_value_enum")]
    pub guidance_action_requirements: Option<ActionRequirementGuidance>,
    #[serde(default)]
    pub prefer_axioms: bool,
    pub depths: Vec<u16>,
    #[serde(default = "default_solvers")]
    pub solvers: Vec<SolverBackend>,
    pub strategies: Vec<Strategy>,
    pub cost_functions: Vec<CostFunction>,
    #[serde(default = "default_egraph_builders")]
    pub egraph_builders: Vec<EGraphBuilderStrategy>,
    #[serde(default = "default_instantiation_rankers")]
    pub instantiation_rankers: Vec<InstantiationRankerStrategy>,
    #[serde(default = "default_candidate_winners_per_group_values")]
    pub candidate_winners_per_group: Vec<usize>,
    #[serde(default = "default_property_check_modes")]
    pub property_check_modes: Vec<PropertyCheckMode>,
    #[serde(default = "default_instantiation_strategies")]
    pub instantiation_strategies: Vec<InstantiationStrategyType>,
    #[serde(default)]
    pub preprocess_exact_read_after_write: bool,
    #[serde(default)]
    pub abstract_recurrent_products: bool,
    #[serde(default)]
    pub guarded_read_updates: bool,
    #[serde(default)]
    pub auxiliary_synthesis: AuxSynthesisConfig,
    #[serde(default)]
    pub timeout_seconds: Option<u64>,
}

fn default_solver() -> SolverBackend {
    SolverBackend::Z3
}

fn default_solvers() -> Vec<SolverBackend> {
    vec![SolverBackend::Z3]
}

fn default_egraph_builder() -> EGraphBuilderStrategy {
    EGraphBuilderStrategy::SourceThenFull
}

fn default_egraph_builders() -> Vec<EGraphBuilderStrategy> {
    vec![default_egraph_builder()]
}

fn default_instantiation_ranker() -> InstantiationRankerStrategy {
    InstantiationRankerStrategy::PreferSource
}

fn default_instantiation_rankers() -> Vec<InstantiationRankerStrategy> {
    vec![default_instantiation_ranker()]
}

fn default_candidate_winners_per_group() -> usize {
    1
}

fn default_candidate_winners_per_group_values() -> Vec<usize> {
    vec![default_candidate_winners_per_group()]
}

fn default_property_check_mode() -> PropertyCheckMode {
    PropertyCheckMode::default()
}

fn default_property_check_modes() -> Vec<PropertyCheckMode> {
    vec![default_property_check_mode()]
}

fn default_instantiation_strategy() -> InstantiationStrategyType {
    InstantiationStrategyType::FullUnroll
}

fn default_instantiation_strategies() -> Vec<InstantiationStrategyType> {
    vec![default_instantiation_strategy()]
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IndividualConfig {
    #[serde(default, with = "theory_name")]
    pub theory: TheorySelection,
    #[serde(default)]
    pub no_guided_fallback: bool,
    #[serde(default)]
    pub decision_model: yardbird::policy::decision_model::DecisionModelOptions,
    #[serde(default)]
    pub llm: yardbird::policy::llm::LlmOptions,
    #[serde(default)]
    pub random: yardbird::policy::random::RandomOptions,

    /// Named policy; its fixed choices take precedence over individual settings.
    #[serde(default, with = "optional_value_enum")]
    pub policy: Option<NamedPolicy>,
    /// Used by countermodel-guided and source-tuples; omitted means immediate.
    #[serde(default, with = "optional_value_enum")]
    pub guidance_schedule: Option<GuidanceSchedule>,
    #[serde(default)]
    pub guidance_work: Option<usize>,
    #[serde(default)]
    pub source_tuple_work: Option<usize>,
    #[serde(default, with = "optional_value_enum")]
    pub guidance_transition_order: Option<GuidanceTransitionOrder>,
    #[serde(default, with = "optional_value_enum")]
    pub guidance_action_requirements: Option<ActionRequirementGuidance>,
    #[serde(default)]
    pub prefer_axioms: bool,
    pub name: String,
    pub depth: u16,
    #[serde(default = "default_solver")]
    pub solver: SolverBackend,
    pub strategy: Strategy,
    pub cost_function: CostFunction,
    #[serde(default = "default_egraph_builder")]
    pub egraph_builder: EGraphBuilderStrategy,
    #[serde(default = "default_instantiation_ranker")]
    pub instantiation_ranker: InstantiationRankerStrategy,
    #[serde(default = "default_candidate_winners_per_group")]
    pub candidate_winners_per_group: usize,
    #[serde(default = "default_property_check_mode")]
    pub property_check_mode: PropertyCheckMode,
    #[serde(default = "default_instantiation_strategy")]
    pub instantiation_strategy: InstantiationStrategyType,
    #[serde(default)]
    pub preprocess_exact_read_after_write: bool,
    #[serde(default)]
    pub abstract_recurrent_products: bool,
    #[serde(default)]
    pub guarded_read_updates: bool,
    #[serde(default)]
    pub auxiliary_synthesis: AuxSynthesisConfig,
    #[serde(default)]
    pub timeout_seconds: Option<u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OutputConfig {
    pub include_metadata: bool,
    pub pretty_json: bool,
    pub timestamp_format: String,
}

impl Default for OutputConfig {
    fn default() -> Self {
        Self {
            include_metadata: true,
            pretty_json: true,
            timestamp_format: "%Y%m%d_%H%M%S".to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CloudConfig {
    pub instance_type: String,
    pub region: String,
    pub s3_bucket: String,
    pub auto_teardown: bool,
}

impl Default for CloudConfig {
    fn default() -> Self {
        Self {
            instance_type: "c5.xlarge".to_string(),
            region: "us-west-2".to_string(),
            s3_bucket: "yardbird-benchmarks".to_string(),
            auto_teardown: true,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BenchmarkConfig {
    #[serde(default)]
    pub global: GlobalConfig,
    #[serde(default)]
    pub parameter_matrices: std::collections::HashMap<String, ParameterMatrix>,
    #[serde(default)]
    pub individual_configs: Vec<IndividualConfig>,
    #[serde(default)]
    pub output: OutputConfig,
    #[serde(default)]
    pub cloud: CloudConfig,
}

#[derive(Debug, Clone)]
#[cfg_attr(test, derive(Serialize))]
pub struct BenchmarkRun {
    pub theory: TheorySelection,
    pub no_guided_fallback: bool,
    pub decision_model: yardbird::policy::decision_model::DecisionModelOptions,
    pub llm: yardbird::policy::llm::LlmOptions,
    pub random: yardbird::policy::random::RandomOptions,

    pub policy: Option<NamedPolicy>,
    pub guidance_schedule: Option<GuidanceSchedule>,
    pub guidance_work: Option<usize>,
    pub source_tuple_work: Option<usize>,
    pub guidance_transition_order: Option<GuidanceTransitionOrder>,
    pub guidance_action_requirements: Option<ActionRequirementGuidance>,
    pub prefer_axioms: bool,
    pub name: String,
    pub depth: u16,
    pub solver: SolverBackend,
    pub strategy: Strategy,
    pub cost_function: CostFunction,
    pub egraph_builder: EGraphBuilderStrategy,
    pub instantiation_ranker: InstantiationRankerStrategy,
    pub candidate_winners_per_group: usize,
    pub property_check_mode: PropertyCheckMode,
    pub instantiation_strategy: InstantiationStrategyType,
    pub preprocess_exact_read_after_write: bool,
    pub abstract_recurrent_products: bool,
    pub guarded_read_updates: bool,
    pub auxiliary_synthesis: AuxSynthesisConfig,
    pub timeout_seconds: u64,
}

#[derive(Copy, Clone)]
struct RefinementSelection {
    egraph_builder: EGraphBuilderStrategy,
    instantiation_ranker: InstantiationRankerStrategy,
    candidate_winners_per_group: usize,
    property_check_mode: PropertyCheckMode,
    instantiation_strategy: InstantiationStrategyType,
    preprocess_exact_read_after_write: bool,
    abstract_recurrent_products: bool,
    guarded_read_updates: bool,
}

fn matrix_run_name(
    matrix_name: &str,
    depth: u16,
    solver: SolverBackend,
    strategy: Strategy,
    cost_function: CostFunction,
    selection: RefinementSelection,
) -> String {
    let base = format!(
        "{}_d{}_solver{:?}_s{:?}_c{:?}",
        matrix_name, depth, solver, strategy, cost_function
    );
    let name = match selection.egraph_builder {
        EGraphBuilderStrategy::Full => base,
        EGraphBuilderStrategy::SourceThenFull | EGraphBuilderStrategy::ConeThenFull => {
            format!("{base}_e{:?}", selection.egraph_builder)
        }
    };
    let name = match selection.instantiation_ranker {
        InstantiationRankerStrategy::PreferSource => name,
        ranker => format!("{name}_r{ranker:?}"),
    };
    let name = if selection.candidate_winners_per_group == default_candidate_winners_per_group() {
        name
    } else {
        format!("{name}_w{}", selection.candidate_winners_per_group)
    };
    // Preserve historical names: assumption checks keep their explicit suffix.
    let name = if selection.property_check_mode == PropertyCheckMode::Scoped {
        name
    } else {
        format!("{name}_p{:?}", selection.property_check_mode)
    };
    let name = match selection.instantiation_strategy {
        InstantiationStrategyType::FullUnroll => name,
        strategy => format!("{name}_i{strategy:?}"),
    };
    let name = if selection.preprocess_exact_read_after_write {
        format!("{name}_preprocessExactReadAfterWrite")
    } else {
        name
    };
    let name = if selection.abstract_recurrent_products {
        format!("{name}_recurrentProducts")
    } else {
        name
    };
    if selection.guarded_read_updates {
        format!("{name}_guardedReadUpdates")
    } else {
        name
    }
}

impl BenchmarkConfig {
    pub fn from_file(path: &PathBuf) -> Result<Self> {
        let content = std::fs::read_to_string(path)
            .with_context(|| format!("Failed to read config file: {}", path.display()))?;

        serde_yaml::from_str(&content)
            .with_context(|| format!("Failed to parse config file: {}", path.display()))
    }

    pub fn generate_benchmark_runs(&self, matrix_name: Option<&str>) -> Result<Vec<BenchmarkRun>> {
        let mut runs = Vec::new();

        if let Some(matrix_name) = matrix_name {
            let matrix = self
                .parameter_matrices
                .get(matrix_name)
                .with_context(|| format!("Unknown parameter matrix: {matrix_name}"))?;
            runs.extend(self.generate_matrix_runs(matrix_name, matrix));
        } else {
            for config in &self.individual_configs {
                runs.push(BenchmarkRun {
                    name: config.name.clone(),
                    policy: config.policy,
                    theory: config.theory.clone(),
                    no_guided_fallback: config.no_guided_fallback,
                    decision_model: config.decision_model.clone(),
                    llm: config.llm.clone(),
                    random: config.random.clone(),
                    guidance_schedule: config.guidance_schedule,
                    prefer_axioms: config.prefer_axioms,
                    guidance_work: config.guidance_work,
                    source_tuple_work: config.source_tuple_work,
                    guidance_transition_order: config.guidance_transition_order,
                    guidance_action_requirements: config.guidance_action_requirements,
                    depth: config.depth,
                    solver: config.solver,
                    strategy: config.strategy,
                    cost_function: config.cost_function,
                    egraph_builder: config.egraph_builder,
                    instantiation_ranker: config.instantiation_ranker,
                    candidate_winners_per_group: config.candidate_winners_per_group,
                    property_check_mode: config.property_check_mode,
                    instantiation_strategy: config.instantiation_strategy,
                    preprocess_exact_read_after_write: config.preprocess_exact_read_after_write,
                    abstract_recurrent_products: config.abstract_recurrent_products,
                    guarded_read_updates: config.guarded_read_updates,
                    auxiliary_synthesis: config.auxiliary_synthesis.clone(),
                    timeout_seconds: config
                        .timeout_seconds
                        .unwrap_or(self.global.timeout_seconds),
                });
            }

            for (matrix_name, matrix) in &self.parameter_matrices {
                runs.extend(self.generate_matrix_runs(matrix_name, matrix));
            }
        }

        runs.sort_by(|a, b| a.name.cmp(&b.name));
        for run in &runs {
            let options = YardbirdOptions {
                // Garden discovers VMT inputs; validate policy compatibility before running them.
                filename: Some("benchmark.vmt".into()),
                policy: run.policy,
                theory: run.theory.clone(),
                no_guided_fallback: run.no_guided_fallback,
                prefer_axioms: run.prefer_axioms,
                guidance_schedule: run.guidance_schedule,
                guidance_work: run.guidance_work,
                source_tuple_work: run.source_tuple_work,
                guidance_transition_order: run.guidance_transition_order,
                guidance_action_requirements: run.guidance_action_requirements,
                solver: run.solver,
                strategy: run.strategy,
                guarded_read_updates: run.guarded_read_updates,
                ..YardbirdOptions::default()
            };
            options
                .validate_theory_selection()
                .and_then(|_| options.validate_guided_fallback())
                .and_then(|_| options.validate_guarded_read_updates())
                .and_then(|_| options.validate_countermodel_trace_options())
                .and_then(|_| options.validate_prefer_axioms_options())
                .with_context(|| format!("Invalid benchmark configuration: {}", run.name))?;
        }

        Ok(runs)
    }

    fn generate_matrix_runs(
        &self,
        matrix_name: &str,
        matrix: &ParameterMatrix,
    ) -> Vec<BenchmarkRun> {
        let mut runs = Vec::new();
        for &depth in &matrix.depths {
            for &solver in &matrix.solvers {
                for &strategy in &matrix.strategies {
                    for &cost_function in &matrix.cost_functions {
                        for &egraph_builder in &matrix.egraph_builders {
                            for &instantiation_ranker in &matrix.instantiation_rankers {
                                for &candidate_winners_per_group in
                                    &matrix.candidate_winners_per_group
                                {
                                    for &property_check_mode in &matrix.property_check_modes {
                                        for &instantiation_strategy in
                                            &matrix.instantiation_strategies
                                        {
                                            let selection = RefinementSelection {
                                                egraph_builder,
                                                instantiation_ranker,
                                                candidate_winners_per_group,
                                                property_check_mode,
                                                instantiation_strategy,
                                                preprocess_exact_read_after_write: matrix
                                                    .preprocess_exact_read_after_write,
                                                abstract_recurrent_products: matrix
                                                    .abstract_recurrent_products,
                                                guarded_read_updates: matrix.guarded_read_updates,
                                            };
                                            runs.push(BenchmarkRun {
                                                name: matrix_run_name(
                                                    matrix_name,
                                                    depth,
                                                    solver,
                                                    strategy,
                                                    cost_function,
                                                    selection,
                                                ),
                                                policy: matrix.policy,
                                                theory: matrix.theory.clone(),
                                                no_guided_fallback: matrix.no_guided_fallback,
                                                decision_model: matrix.decision_model.clone(),
                                                llm: matrix.llm.clone(),
                                                random: matrix.random.clone(),
                                                guidance_schedule: matrix.guidance_schedule,
                                                prefer_axioms: matrix.prefer_axioms,
                                                guidance_work: matrix.guidance_work,
                                                source_tuple_work: matrix.source_tuple_work,
                                                guidance_transition_order: matrix
                                                    .guidance_transition_order,
                                                guidance_action_requirements: matrix
                                                    .guidance_action_requirements,
                                                depth,
                                                solver,
                                                strategy,
                                                cost_function,
                                                egraph_builder,
                                                instantiation_ranker,
                                                candidate_winners_per_group,
                                                property_check_mode,
                                                instantiation_strategy,
                                                preprocess_exact_read_after_write: matrix
                                                    .preprocess_exact_read_after_write,
                                                abstract_recurrent_products: matrix
                                                    .abstract_recurrent_products,
                                                guarded_read_updates: matrix.guarded_read_updates,
                                                auxiliary_synthesis: matrix
                                                    .auxiliary_synthesis
                                                    .clone(),
                                                timeout_seconds: matrix
                                                    .timeout_seconds
                                                    .unwrap_or(self.global.timeout_seconds),
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        runs
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::{matrix_run_name, BenchmarkConfig, NamedPolicy, RefinementSelection};
    use yardbird::{
        auxiliary_synthesis::{
            AuxRefinementRetention, GuardPolicy, PredicateRelevancePolicy, SynthesisTrigger,
        },
        solver::PropertyCheckMode,
        CostFunction, EGraphBuilderStrategy, InstantiationRankerStrategy,
        InstantiationStrategyType, SolverBackend, Strategy,
    };

    #[test]
    fn rejects_unsupported_guidance_configurations() {
        for fields in [
            "guidance_schedule: supplement",
            "guidance_work: 256",
            "guidance_transition_order: current-first",
            "guidance_action_requirements: always",
            "policy: german-fast\n    guidance_work: 256",
            "policy: german-fast\n    guidance_transition_order: predecessor-only",
            "policy: german-fast\n    guidance_action_requirements: disabled",
            "policy: countermodel-guided\n    guidance_work: 0",
            "policy: countermodel-guided\n    guidance_transition_order: misspelled",
            "policy: countermodel-guided\n    guidance_action_requirements: misspelled",
            "policy: german-fast\n    guidance_schedule: immediate",
            "policy: german-fast\n    solvers: [cvc5]",
            "policy: misspelled-policy",
            "policy: countermodel-guided\n    guidance_schedule: misspelled-schedule",
        ] {
            let yaml = format!("parameter_matrices:\n  invalid:\n    depths: [1]\n    strategies: [abstract]\n    cost_functions: [bmc-cost]\n    {fields}\n");
            let result = serde_yaml::from_str::<BenchmarkConfig>(&yaml)
                .map_err(anyhow::Error::from)
                .and_then(|config| config.generate_benchmark_runs(None));
            assert!(
                result.is_err(),
                "accepted unsupported configuration: {fields}"
            );
        }
    }

    #[test]
    fn protocol_config_contains_six_distinct_singleton_runs() {
        let config: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/protocol_encodings_config.yaml"))
                .unwrap();
        assert_eq!(config.parameter_matrices.len(), 6);
        for name in config.parameter_matrices.keys() {
            let runs = config.generate_benchmark_runs(Some(name)).unwrap();
            assert_eq!(runs.len(), 1, "{name}");
            assert_eq!(runs[0].depth, 20);
            assert_eq!(runs[0].timeout_seconds, 500);
            if runs[0].policy.is_some() {
                assert_eq!(runs[0].candidate_winners_per_group, 20);
            }
        }
        // CLI spellings also survive config serialization, not just parsing.
        let roundtrip = serde_yaml::to_string(&config).unwrap();
        let decoded: BenchmarkConfig = serde_yaml::from_str(&roundtrip).unwrap();
        let supplemented = decoded
            .generate_benchmark_runs(Some("protocol-countermodel-supplement"))
            .unwrap();
        assert_eq!(
            supplemented[0].guidance_schedule,
            Some(yardbird::policy::effort::GuidanceSchedule::Supplement)
        );
    }

    #[test]
    fn qts_instance_rankers_have_distinct_run_names() {
        let config: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/qts_policy_gaps.yaml")).unwrap();
        let runs = config
            .generate_benchmark_runs(Some("qts-instance-ranking-20"))
            .unwrap();
        let names: std::collections::HashSet<_> = runs.iter().map(|run| &run.name).collect();
        assert_eq!(runs.len(), 4);
        assert_eq!(names.len(), runs.len());
    }

    #[test]
    fn qts_aws_matrices_assign_one_worker_to_each_non_ai_configuration() {
        let grouped: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/qts_policy_gaps.yaml")).unwrap();
        let aws: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/qts_policy_gaps_aws.yaml")).unwrap();
        assert_eq!(
            serde_json::to_value(&aws.global).unwrap(),
            serde_json::to_value(&grouped.global).unwrap()
        );

        // The AWS matrix name identifies the worker. Every execution setting must match.
        let settings = |mut run: super::BenchmarkRun| {
            run.name.clear();
            serde_json::to_string(&run).unwrap()
        };
        let mut unassigned: std::collections::HashSet<_> = grouped
            .generate_benchmark_runs(None)
            .unwrap()
            .into_iter()
            .map(settings)
            .collect();
        assert_eq!(unassigned.len(), 36);
        assert_eq!(aws.parameter_matrices.len(), 36);
        assert!(aws.individual_configs.is_empty());
        for name in aws.parameter_matrices.keys() {
            let mut runs = aws.generate_benchmark_runs(Some(name)).unwrap();
            assert_eq!(runs.len(), 1, "{name}");
            assert!(
                unassigned.remove(&settings(runs.pop().unwrap())),
                "{name} has unexpected or duplicate settings"
            );
        }
        assert!(unassigned.is_empty());
    }

    #[test]
    fn qts_guided_ranker_sweeps_match_the_portfolio_controls() {
        use InstantiationRankerStrategy::{MinFrameSpan, PreferSource, SeededRandom, TermCost};
        let portfolio: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/qts_portfolio.yaml")).unwrap();
        let sweeps: BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/qts_policy_gaps.yaml")).unwrap();
        assert_eq!(
            serde_json::to_value(&sweeps.global).unwrap(),
            serde_json::to_value(&portfolio.global).unwrap()
        );
        assert_eq!(sweeps.generate_benchmark_runs(None).unwrap().len(), 36);
        let rankers = [TermCost, MinFrameSpan, SeededRandom];
        for (matrix, baseline, policy) in [
            (
                "qts-countermodel-guided-rankings",
                "qts-always16384",
                NamedPolicy::CountermodelGuided,
            ),
            (
                "qts-source-tuples-rankings",
                "qts-source-tuples",
                NamedPolicy::SourceTuples,
            ),
        ] {
            let mut expected = portfolio.parameter_matrices[baseline].clone();
            assert_eq!(expected.instantiation_rankers, [PreferSource]);
            expected.policy = Some(policy);
            expected.instantiation_rankers = rankers.to_vec();
            assert_eq!(
                serde_json::to_value(&sweeps.parameter_matrices[matrix]).unwrap(),
                serde_json::to_value(expected).unwrap(),
                "{matrix}"
            );
            let runs = sweeps.generate_benchmark_runs(Some(matrix)).unwrap();
            assert_eq!(runs.len(), rankers.len());
            for ranker in rankers {
                assert!(
                    runs.iter().any(|run| {
                        run.policy == Some(policy) && run.instantiation_ranker == ranker
                    }),
                    "{matrix} with {ranker}"
                );
            }
        }
    }

    #[test]
    fn guarded_updates_reject_unsupported_individual_and_matrix_runs() {
        for strategy in ["concrete", "abstract-with-quantifiers"] {
            for enabled in [false, true] {
                let config: BenchmarkConfig = serde_yaml::from_str(&format!(
                    r#"
individual_configs:
  - name: guarded-individual
    depth: 1
    strategy: {strategy}
    cost_function: bmc-cost
    guarded_read_updates: {enabled}
"#
                ))
                .unwrap();
                let result = config.generate_benchmark_runs(None);
                assert_eq!(result.is_err(), enabled);
                if let Err(error) = result {
                    let error = format!("{error:#}");
                    assert!(error.contains("guarded-individual"));
                    assert!(error.contains("--guarded-read-updates requires"));
                }

                let config: BenchmarkConfig = serde_yaml::from_str(&format!(
                    r#"
parameter_matrices:
  guarded-matrix:
    depths: [1]
    strategies: [abstract, {strategy}]
    cost_functions: [bmc-cost]
    guarded_read_updates: {enabled}
"#
                ))
                .unwrap();
                for selection in [None, Some("guarded-matrix")] {
                    let result = config.generate_benchmark_runs(selection);
                    assert_eq!(result.is_err(), enabled);
                    if let Err(error) = result {
                        let error = format!("{error:#}");
                        assert!(error.contains("guarded-matrix"));
                        assert!(error.contains("--guarded-read-updates requires"));
                    }
                }
            }
        }
    }

    #[test]
    fn guarded_updates_validate_only_the_selected_matrix() {
        let config: BenchmarkConfig = serde_yaml::from_str(
            r#"
individual_configs:
  - name: unsupported-individual
    depth: 1
    strategy: concrete
    cost_function: bmc-cost
    guarded_read_updates: true
parameter_matrices:
  supported:
    depths: [1]
    strategies: [abstract]
    cost_functions: [bmc-cost]
    guarded_read_updates: true
  unsupported:
    depths: [1]
    strategies: [abstract-with-quantifiers]
    cost_functions: [bmc-cost]
    guarded_read_updates: true
"#,
        )
        .unwrap();
        let runs = config.generate_benchmark_runs(Some("supported")).unwrap();
        assert_eq!(runs.len(), 1);
        assert!(runs[0].guarded_read_updates);
        assert!(config.generate_benchmark_runs(Some("unsupported")).is_err());
        assert!(config.generate_benchmark_runs(None).is_err());
    }

    fn selection(
        egraph_builder: EGraphBuilderStrategy,
        instantiation_ranker: InstantiationRankerStrategy,
        preprocess_exact_read_after_write: bool,
    ) -> RefinementSelection {
        RefinementSelection {
            egraph_builder,
            instantiation_ranker,
            candidate_winners_per_group: 1,
            property_check_mode: PropertyCheckMode::Scoped,
            instantiation_strategy: InstantiationStrategyType::FullUnroll,
            preprocess_exact_read_after_write,
            abstract_recurrent_products: false,
            guarded_read_updates: false,
        }
    }

    #[test]
    fn older_global_configs_receive_sampling_defaults() {
        let config: BenchmarkConfig = serde_yaml::from_str(
            r#"
global:
  examples_dir: examples/array
  timeout_seconds: 30
  retry_count: 1
  output_format: json
  include_patterns: []
  exclude_patterns: []
"#,
        )
        .expect("legacy config should still parse");

        assert_eq!(config.global.jobs, 1);
        assert_eq!(config.global.benchmark_limit, None);
        assert_eq!(config.global.sample_seed, 0);
        assert!(!config.global.require_array_reads_and_writes);
    }

    #[test]
    fn full_builder_preserves_existing_run_names() {
        let full = matrix_run_name(
            "deep",
            50,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            selection(
                EGraphBuilderStrategy::Full,
                InstantiationRankerStrategy::PreferSource,
                false,
            ),
        );
        let cone = matrix_run_name(
            "deep",
            50,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            selection(
                EGraphBuilderStrategy::ConeThenFull,
                InstantiationRankerStrategy::PreferSource,
                false,
            ),
        );
        let source = matrix_run_name(
            "deep",
            50,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            selection(
                EGraphBuilderStrategy::SourceThenFull,
                InstantiationRankerStrategy::PreferSource,
                false,
            ),
        );

        assert_eq!(full, "deep_d50_solverZ3_sAbstract_cBmcCost");
        assert_eq!(
            source,
            "deep_d50_solverZ3_sAbstract_cBmcCost_eSourceThenFull"
        );
        assert_eq!(cone, "deep_d50_solverZ3_sAbstract_cBmcCost_eConeThenFull");
    }

    #[test]
    fn preprocessing_is_explicit_in_run_names() {
        let name = matrix_run_name(
            "formula",
            50,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            selection(
                EGraphBuilderStrategy::ConeThenFull,
                InstantiationRankerStrategy::PreferSource,
                true,
            ),
        );

        assert!(name.ends_with("_preprocessExactReadAfterWrite"));
    }

    #[test]
    fn guarded_read_updates_are_explicit_in_run_names() {
        let mut encoding = selection(
            EGraphBuilderStrategy::SourceThenFull,
            InstantiationRankerStrategy::PreferSource,
            false,
        );
        let baseline = matrix_run_name(
            "guarded",
            20,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            encoding,
        );
        encoding.guarded_read_updates = true;
        let enabled = matrix_run_name(
            "guarded",
            20,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            encoding,
        );
        assert_eq!(enabled, format!("{baseline}_guardedReadUpdates"));
    }

    #[test]
    fn recurrent_product_encoding_is_explicit_in_run_names() {
        let mut encoding = selection(
            EGraphBuilderStrategy::SourceThenFull,
            InstantiationRankerStrategy::PreferSource,
            false,
        );
        encoding.abstract_recurrent_products = true;

        let name = matrix_run_name(
            "encoding",
            50,
            SolverBackend::Z3,
            Strategy::Abstract,
            CostFunction::BmcCost,
            encoding,
        );

        assert!(name.ends_with("_recurrentProducts"));
    }

    #[test]
    fn auxiliary_synthesis_matrix_settings_flow_into_runs() {
        let config: BenchmarkConfig = serde_yaml::from_str(
            r#"
global:
  examples_dir: examples/array
  timeout_seconds: 30
  retry_count: 1
  output_format: json
  include_patterns: []
  exclude_patterns: []
parameter_matrices:
  auxiliary:
    guarded_read_updates: true
    depths: [50]
    strategies: [abstract]
    cost_functions: [bmc-cost]
    auxiliary_synthesis:
      trigger: manual-after-n
      guard_policy: interpolant
      refinement_retention: drop-source
      predicate_relevance: capture-aligned
      manual_after: 4
      refinement_limit_window: 5
      repeated_pattern_threshold: 6
"#,
        )
        .expect("auxiliary synthesis matrix should parse");

        let runs = config
            .generate_benchmark_runs(Some("auxiliary"))
            .expect("auxiliary synthesis matrix should generate a run");

        assert_eq!(runs.len(), 1);
        assert!(runs[0].guarded_read_updates);
        let synthesis = &runs[0].auxiliary_synthesis;
        assert_eq!(synthesis.trigger, SynthesisTrigger::ManualAfterN);
        assert_eq!(synthesis.guard_policy, GuardPolicy::Interpolant);
        assert_eq!(
            synthesis.refinement_retention,
            AuxRefinementRetention::DropSource
        );
        assert_eq!(
            synthesis.predicate_relevance,
            PredicateRelevancePolicy::CaptureAligned
        );
        assert_eq!(synthesis.manual_after, Some(4));
        assert_eq!(synthesis.refinement_limit_window, Some(5));
        assert_eq!(synthesis.repeated_pattern_threshold, Some(6));
    }

    #[test]
    fn matrices_default_to_synthesis_off_with_true_guards() {
        let config: BenchmarkConfig = serde_yaml::from_str(
            r#"
global:
  examples_dir: examples/array
  timeout_seconds: 30
  retry_count: 1
  output_format: json
  include_patterns: []
  exclude_patterns: []
parameter_matrices:
  legacy:
    depths: [10]
    strategies: [abstract]
    cost_functions: [bmc-cost]
"#,
        )
        .expect("legacy matrix should parse");

        let runs = config.generate_benchmark_runs(Some("legacy")).unwrap();

        assert_eq!(runs.len(), 1);
        assert_eq!(runs[0].auxiliary_synthesis.trigger, SynthesisTrigger::Off);
        assert_eq!(runs[0].auxiliary_synthesis.guard_policy, GuardPolicy::True);
        assert_eq!(
            runs[0].auxiliary_synthesis.refinement_retention,
            AuxRefinementRetention::KeepAll
        );
        assert_eq!(
            runs[0].auxiliary_synthesis.predicate_relevance,
            PredicateRelevancePolicy::ExactProperty
        );
    }

    #[test]
    fn array_aws_config_includes_auxiliary_interpolant_run() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("configs")
            .join("array_aws_config.yaml");
        let config = BenchmarkConfig::from_file(&path).unwrap();

        let runs = config
            .generate_benchmark_runs(Some("array-best-depth50-aux-interpolant"))
            .unwrap();

        assert_eq!(runs.len(), 1);
        assert_eq!(
            runs[0].auxiliary_synthesis.trigger,
            SynthesisTrigger::NonLocal
        );
        assert_eq!(
            runs[0].auxiliary_synthesis.guard_policy,
            GuardPolicy::Interpolant
        );
        assert_eq!(
            runs[0].auxiliary_synthesis.refinement_retention,
            AuxRefinementRetention::DropSource
        );
        assert_eq!(
            runs[0].auxiliary_synthesis.predicate_relevance,
            PredicateRelevancePolicy::ExactProperty
        );
    }

    #[test]
    fn formula_transformation_matrix_enables_preprocessing() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("configs")
            .join("benchmark_config.yaml");
        let config = BenchmarkConfig::from_file(&path).unwrap();
        let runs = config
            .generate_benchmark_runs(Some("formula-transformations"))
            .unwrap();

        assert!(!runs.is_empty());
        assert!(runs.iter().all(|run| run.preprocess_exact_read_after_write));
    }

    #[test]
    fn selected_matrix_uses_the_same_generation_path_as_all_matrices() {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("configs")
            .join("benchmark_config.yaml");
        let config = BenchmarkConfig::from_file(&path).unwrap();
        let selected = config
            .generate_benchmark_runs(Some("formula-transformations"))
            .unwrap();
        let all = config.generate_benchmark_runs(None).unwrap();
        let selected_names = selected
            .iter()
            .map(|run| run.name.as_str())
            .collect::<std::collections::HashSet<_>>();
        let matching_all = all
            .iter()
            .filter(|run| selected_names.contains(run.name.as_str()))
            .count();

        assert_eq!(matching_all, selected.len());
    }
    #[test]
    fn comparison_configs_have_exactly_four_matched_single_trial_methods() {
        for (file, depth) in [
            ("instantiation_comparison.yaml", 50),
            ("instantiation_comparison_smoke.yaml", 4),
        ] {
            let config = BenchmarkConfig::from_file(
                &PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("configs")
                    .join(file),
            )
            .unwrap();
            let runs = config.generate_benchmark_runs(None).unwrap();
            assert_eq!(runs.len(), 4);
            assert_eq!(config.global.retry_count, 1);
            assert!(runs
                .iter()
                .all(|r| r.depth == depth && r.timeout_seconds == config.global.timeout_seconds));
            assert!(runs
                .iter()
                .filter(|r| r.policy.is_some())
                .all(|r| r.no_guided_fallback));
            for name in ["jev", "openai", "yardbird", "z3"] {
                assert_eq!(config.generate_benchmark_runs(Some(name)).unwrap().len(), 1);
            }
            let jev = &runs[0];
            assert_eq!(jev.policy, Some(NamedPolicy::ConditionalBinding));
            assert_eq!(jev.decision_model.jev_attempts, 5);
            assert_eq!(jev.decision_model.jev_candidates, 10);
            assert!(jev.decision_model.jev_batch);
            assert_eq!(jev.decision_model.jev_beam_width, 3);
            assert_eq!(jev.decision_model.jev_timeout_secs, 2);
            assert_eq!(runs[1].llm.llm_model.as_deref(), Some("gpt-6-astra"));
            assert_eq!(runs[2].candidate_winners_per_group, 16);
            assert!(matches!(runs[3].strategy, Strategy::Concrete));
        }
    }
    #[test]
    fn fallback_comparisons_preserve_the_strict_jev_budget() {
        for suffix in ["", "_smoke"] {
            let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("configs")
                .join(format!("instantiation_comparison_fallback{suffix}.yaml"));
            let config = BenchmarkConfig::from_file(&path).unwrap();
            assert_eq!(config.generate_benchmark_runs(None).unwrap().len(), 5);
            let strict = config
                .generate_benchmark_runs(Some("jev"))
                .unwrap()
                .remove(0);
            let fallback = config
                .generate_benchmark_runs(Some("jev-fallback"))
                .unwrap()
                .remove(0);
            let original = BenchmarkConfig::from_file(
                &PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("configs")
                    .join(format!("instantiation_comparison{suffix}.yaml")),
            )
            .unwrap()
            .generate_benchmark_runs(Some("jev"))
            .unwrap()
            .remove(0);
            assert_eq!(strict.policy, Some(NamedPolicy::ConditionalBinding));
            assert_eq!(fallback.policy, strict.policy);
            assert_eq!(
                serde_json::to_value(&strict.decision_model).unwrap(),
                serde_json::to_value(&original.decision_model).unwrap()
            );
            assert!(strict.no_guided_fallback);
            assert!(!fallback.no_guided_fallback);
            assert_eq!(strict.depth, fallback.depth);
            assert_eq!(strict.timeout_seconds, fallback.timeout_seconds);
            assert_eq!(
                serde_json::to_value(strict.decision_model).unwrap(),
                serde_json::to_value(fallback.decision_model).unwrap()
            );
        }
    }
}
