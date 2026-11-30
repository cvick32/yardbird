use std::{
    io::Write,
    path::PathBuf,
    time::{Duration, Instant},
};

use anyhow::Context;

use itertools::Itertools;
use log::info;
use serde::{ser::SerializeStruct, Deserialize, Serialize};
use smt2parser::{concrete::Term, get_term_from_term_string, vmt::VMTModel};

use crate::auxiliary_synthesis::AuxiliaryRecord;
use crate::instance_installation::InstantiationStrategy;
use crate::problem_context::ProblemContext;
use crate::profiling::{DriverProfilingRecord, Profiler, ProfilingRunRecord, SolverCheckContext};
use crate::solver::{SolverCapture, SolverCheckResult};
use crate::strategies::{ProofAction, ProofStrategy, ProofStrategyExt};
use crate::training::UnsatEventRecord;
use crate::utils::{SolverInstanceCounts, SolverStatistics};
use crate::SolverBackend;

/// Information about the unsat core when tracking is enabled
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct UnsatCoreInfo {
    pub core_size: usize,
    pub core_instantiations: Vec<CoreInstantiation>,
}

/// A single instantiation in the unsat core
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoreInstantiation {
    pub label: String,
    pub term: String,
    #[serde(default)]
    pub abstract_instantiation_id: Option<String>,
    #[serde(default)]
    pub frame: u16,
    #[serde(default)]
    pub substitution: Vec<crate::rule_matching::provenance::InstantiationSubstitution>,
}

/// First completion of a zero-based BMC depth, timed from the start of the run.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DepthCompletion {
    pub depth: u16,
    pub elapsed_wall_secs: f64,
    /// Cumulative Yardbird installations at the first completion of this depth.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub total_instantiations_added: Option<u64>,
    /// Native cumulative counters at this completed solver check.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[serde(alias = "z3_instance_counts")]
    pub solver_instance_counts: Option<SolverInstanceCounts>,
}

/// Progress uses zero-based BMC depths; `None` means no depth completed/started.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RunProgress {
    pub termination_reason: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    pub elapsed_wall_secs: f64,
    pub target_depth: u16,
    pub deepest_completed_depth: Option<u16>,
    /// Ordered completion history, retained in timeout checkpoints without profiling.
    /// Older JSON has no history; its timestamps cannot be reconstructed.
    #[serde(default)]
    pub depth_completions: Vec<DepthCompletion>,
    /// Cumulative installations observed at the latest checkpoint, including unfinished work.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub total_instantiations_added: Option<u64>,
    /// Last returned solver check at the current depth. Absent while its first check runs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[serde(alias = "z3_instance_counts")]
    pub solver_instance_counts: Option<SolverInstanceCounts>,
    pub current_depth: Option<u16>,
    pub current_refinement_step: Option<u32>,
    /// Last completed high-level action before termination.
    pub last_completed_action: Option<String>,
}

impl RunProgress {
    pub(crate) fn record_depth_completion(&mut self, depth: u16, elapsed: Duration, total: u64) {
        self.total_instantiations_added = Some(total);
        // UNSAT and NextDepth can both report the same completion. Keep the
        // earliest timestamp, including when a deadline is crossed in check().
        if self
            .deepest_completed_depth
            .is_none_or(|previous| depth > previous)
        {
            self.deepest_completed_depth = Some(depth);
            self.depth_completions.push(DepthCompletion {
                depth,
                elapsed_wall_secs: elapsed.as_secs_f64(),
                total_instantiations_added: Some(total),
                solver_instance_counts: self.solver_instance_counts,
            });
        }
    }
}

/// Small, atomic checkpoint independent of the final proof result and logging.
/// Depth boundaries and changes in installation count are saved before the next action.
struct ProgressCheckpoint {
    path: Option<PathBuf>,
    last_write: Option<Instant>,
}

impl ProgressCheckpoint {
    fn write(
        &mut self,
        progress: &RunProgress,
        elapsed: Duration,
        running: bool,
        force: bool,
    ) -> anyhow::Result<()> {
        let Some(path) = &self.path else {
            return Ok(());
        };
        if !force
            && self
                .last_write
                .is_some_and(|last| last.elapsed() < Duration::from_millis(250))
        {
            return Ok(());
        }
        let mut snapshot = progress.clone();
        if running {
            snapshot.elapsed_wall_secs = elapsed.as_secs_f64();
            snapshot.termination_reason = "running".into();
        }
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| std::path::Path::new("."));
        let mut temporary = tempfile::NamedTempFile::new_in(parent)
            .with_context(|| format!("creating progress checkpoint for {}", path.display()))?;
        temporary.write_all(&serde_json::to_vec(&snapshot)?)?;
        temporary
            .persist(path)
            .with_context(|| format!("saving progress checkpoint {}", path.display()))?;
        self.last_write = Some(Instant::now());
        Ok(())
    }
}

#[derive(Debug, Default)]
pub struct ProofLoopResult {
    pub model: Option<VMTModel>,
    pub used_instances: Vec<Term>,
    pub solver_statistics: SolverStatistics,
    pub total_instantiations_added: u64,
    pub total_refinement_steps: u32,
    pub counterexample: bool,
    pub found_proof: bool,
    pub unsat_core: Option<UnsatCoreInfo>,
    pub decision_data: Vec<crate::training::DecisionRecord>,
    pub abstract_instantiations: Vec<crate::training::AbstractInstantiationRecord>,
    pub indexed_instantiations: Vec<crate::training::IndexedInstantiationRecord>,
    pub unsat_events: Vec<UnsatEventRecord>,
    pub auxiliary_records: Vec<AuxiliaryRecord>,
    pub profiling: ProfilingRunRecord,
    pub run_progress: Option<RunProgress>,
}

impl ProofLoopResult {
    pub fn get_instantiations_string(&self) -> String {
        self.used_instances
            .iter()
            .map(|inst| format!(" - {inst}"))
            .join("\n")
    }
}

const COMBINED_SOLVER_STATISTICS: &[&str] = &[
    "solver_time",
    "conflicts",
    "decisions",
    "propagations",
    "restarts",
    "array ax1",
    "array ax2",
    "array ext ax",
    "arith-conflicts",
    "num checks",
];

pub(crate) fn accumulate_solver_statistics(
    accumulated: &mut SolverStatistics,
    current: &SolverStatistics,
) {
    for key in COMBINED_SOLVER_STATISTICS {
        if let Some(value) = current.get_f64(key) {
            accumulated.add_time(key, value);
        }
    }
}

pub(crate) fn record_solver_phase_statistics(
    primary: &mut SolverStatistics,
    concrete_validation_checks: u64,
    concrete: &SolverStatistics,
) {
    for key in COMBINED_SOLVER_STATISTICS {
        let abstract_value = primary.get_f64(key).unwrap_or_default();
        let concrete_value = concrete.get_f64(key).unwrap_or_default();
        primary.insert(
            format!("abstract.{key}"),
            crate::utils::StatisticsValue::Double(abstract_value),
        );
        primary.insert(
            format!("concrete_validation.{key}"),
            crate::utils::StatisticsValue::Double(concrete_value),
        );
        primary.insert(
            format!("total.{key}"),
            crate::utils::StatisticsValue::Double(abstract_value + concrete_value),
        );
    }
    primary.insert(
        "concrete_validation_solver_time".to_string(),
        crate::utils::StatisticsValue::Double(concrete.get_f64("solver_time").unwrap_or_default()),
    );
    primary.insert(
        "total_solver_time".to_string(),
        crate::utils::StatisticsValue::Double(
            primary.get_f64("total.solver_time").unwrap_or_default(),
        ),
    );
    primary.insert(
        "concrete_validation_checks".to_string(),
        crate::utils::StatisticsValue::UInt(concrete_validation_checks),
    );
}

pub(crate) fn refinement_made_progress(
    solver_assertions_before: u64,
    auxiliary_records_before: usize,
    solver_assertions_after: u64,
    auxiliary_records_after: usize,
) -> bool {
    solver_assertions_after > solver_assertions_before
        || auxiliary_records_after > auxiliary_records_before
}

#[cfg(test)]
mod solver_phase_statistics_tests {
    use super::*;
    use crate::utils::StatisticsValue;

    #[test]
    fn solver_phase_statistics_keep_abstract_concrete_and_total_counters_separate() {
        let mut abstract_stats = SolverStatistics::new();
        abstract_stats.insert("solver_time".into(), StatisticsValue::Double(1.5));
        abstract_stats.insert("conflicts".into(), StatisticsValue::UInt(10));
        abstract_stats.insert("decisions".into(), StatisticsValue::UInt(20));
        let mut concrete_stats = SolverStatistics::new();
        concrete_stats.insert("solver_time".into(), StatisticsValue::Double(0.5));
        concrete_stats.insert("conflicts".into(), StatisticsValue::UInt(3));
        concrete_stats.insert("decisions".into(), StatisticsValue::UInt(4));

        record_solver_phase_statistics(&mut abstract_stats, 1, &concrete_stats);

        assert_eq!(abstract_stats.get_f64("abstract.solver_time"), Some(1.5));
        assert_eq!(
            abstract_stats.get_f64("concrete_validation.solver_time"),
            Some(0.5)
        );
        assert_eq!(abstract_stats.get_f64("total_solver_time"), Some(2.0));
        assert_eq!(abstract_stats.get_f64("total.conflicts"), Some(13.0));
        assert_eq!(abstract_stats.get_f64("total.decisions"), Some(24.0));
        assert_eq!(abstract_stats.get_f64("conflicts"), Some(10.0));
    }

    #[test]
    fn refinement_progress_requires_a_new_solver_visible_effect() {
        assert!(!refinement_made_progress(1, 0, 1, 0));
        assert!(refinement_made_progress(1, 0, 2, 0));
        assert!(refinement_made_progress(1, 0, 1, 1));
    }
}

impl Serialize for ProofLoopResult {
    fn serialize<S>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let mut state = serializer.serialize_struct("ProofLoopResult", 14)?;
        state.serialize_field(
            "used_instances",
            &self
                .used_instances
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>(),
        )?;
        state.serialize_field("solver_statistics", &self.solver_statistics)?;
        state.serialize_field(
            "total_instantiations_added",
            &self.total_instantiations_added,
        )?;
        state.serialize_field("total_refinement_steps", &self.total_refinement_steps)?;
        state.serialize_field("counterexample", &self.counterexample)?;
        state.serialize_field("found_proof", &self.found_proof)?;
        state.serialize_field("unsat_core", &self.unsat_core)?;
        state.serialize_field("decision_data", &self.decision_data)?;
        state.serialize_field("abstract_instantiations", &self.abstract_instantiations)?;
        state.serialize_field("indexed_instantiations", &self.indexed_instantiations)?;
        state.serialize_field("unsat_events", &self.unsat_events)?;
        state.serialize_field("auxiliary_records", &self.auxiliary_records)?;
        state.serialize_field("profiling", &self.profiling)?;
        state.serialize_field("run_progress", &self.run_progress)?;
        state.end()
    }
}

impl<'de> Deserialize<'de> for ProofLoopResult {
    fn deserialize<D>(deserializer: D) -> std::result::Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        use serde::de::{MapAccess, Visitor};

        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            UsedInstances,
            SolverStatistics,
            TotalInstantiationsAdded,
            TotalRefinementSteps,
            Counterexample,
            FoundProof,
            UnsatCore,
            DecisionData,
            AbstractInstantiations,
            IndexedInstantiations,
            UnsatEvents,
            AuxiliaryRecords,
            Profiling,
            RunProgress,
        }

        struct ProofLoopResultVisitor;

        impl<'de> Visitor<'de> for ProofLoopResultVisitor {
            type Value = ProofLoopResult;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("struct ProofLoopResult")
            }

            fn visit_map<V>(self, mut map: V) -> std::result::Result<ProofLoopResult, V::Error>
            where
                V: MapAccess<'de>,
            {
                let mut used_instances: Option<Vec<String>> = None;
                let mut solver_statistics = None;
                let mut total_instantiations_added = None;
                let mut total_refinement_steps = None;
                let mut counterexample = None;
                let mut found_proof = None;
                let mut unsat_core = None;
                let mut decision_data = None;
                let mut abstract_instantiations = None;
                let mut indexed_instantiations = None;
                let mut unsat_events = None;
                let mut auxiliary_records = None;
                let mut profiling = None;
                let mut run_progress = None;

                while let Some(key) = map.next_key()? {
                    match key {
                        Field::UsedInstances => {
                            used_instances = Some(map.next_value()?);
                        }
                        Field::SolverStatistics => {
                            solver_statistics = Some(map.next_value()?);
                        }
                        Field::TotalInstantiationsAdded => {
                            total_instantiations_added = Some(map.next_value()?);
                        }
                        Field::TotalRefinementSteps => {
                            total_refinement_steps = Some(map.next_value()?);
                        }
                        Field::Counterexample => {
                            counterexample = Some(map.next_value()?);
                        }
                        Field::FoundProof => {
                            found_proof = Some(map.next_value()?);
                        }
                        Field::UnsatCore => {
                            unsat_core = Some(map.next_value()?);
                        }
                        Field::DecisionData => {
                            decision_data = Some(map.next_value()?);
                        }
                        Field::AbstractInstantiations => {
                            abstract_instantiations = Some(map.next_value()?);
                        }
                        Field::IndexedInstantiations => {
                            indexed_instantiations = Some(map.next_value()?);
                        }
                        Field::UnsatEvents => {
                            unsat_events = Some(map.next_value()?);
                        }
                        Field::AuxiliaryRecords => {
                            auxiliary_records = Some(map.next_value()?);
                        }
                        Field::RunProgress => {
                            run_progress = Some(map.next_value()?);
                        }
                        Field::Profiling => {
                            profiling = Some(map.next_value()?);
                        }
                    }
                }

                // Parse term strings back into Term objects
                let used_instances_terms = used_instances
                    .unwrap_or_default()
                    .into_iter()
                    .map(|s| get_term_from_term_string(&s))
                    .collect();

                Ok(ProofLoopResult {
                    model: None,
                    used_instances: used_instances_terms,
                    solver_statistics: solver_statistics
                        .ok_or_else(|| serde::de::Error::missing_field("solver_statistics"))?,
                    total_instantiations_added: total_instantiations_added.ok_or_else(|| {
                        serde::de::Error::missing_field("total_instantiations_added")
                    })?,
                    total_refinement_steps: total_refinement_steps
                        .ok_or_else(|| serde::de::Error::missing_field("total_refinement_steps"))?,
                    counterexample: counterexample
                        .ok_or_else(|| serde::de::Error::missing_field("counterexample"))?,
                    found_proof: found_proof
                        .ok_or_else(|| serde::de::Error::missing_field("found_proof"))?,
                    unsat_core: unsat_core.flatten(),
                    decision_data: decision_data.unwrap_or_default(),
                    abstract_instantiations: abstract_instantiations.unwrap_or_default(),
                    indexed_instantiations: indexed_instantiations.unwrap_or_default(),
                    unsat_events: unsat_events.unwrap_or_default(),
                    auxiliary_records: auxiliary_records.unwrap_or_default(),
                    profiling: profiling.unwrap_or_default(),
                    run_progress: run_progress.flatten(),
                })
            }
        }

        const FIELDS: &[&str] = &[
            "used_instances",
            "const_instances",
            "solver_statistics",
            "total_instantiations_added",
            "total_refinement_steps",
            "counterexample",
            "found_proof",
            "unsat_core",
            "decision_data",
            "abstract_instantiations",
            "indexed_instantiations",
            "unsat_events",
            "auxiliary_records",
            "profiling",
        ];
        deserializer.deserialize_struct("ProofLoopResult", FIELDS, ProofLoopResultVisitor)
    }
}

#[derive(Debug)]
pub struct Driver<'ctx, S> {
    pub used_instances: Vec<Term>,
    pub const_instances: Vec<Term>,
    pub vmt_model: VMTModel,
    extensions: DriverExtensions<'ctx, S>,
    dump_solver_path: Option<String>,
    track_instantiations: bool,
    dump_unsat_core_path: Option<String>,
    instantiation_strategy: Box<dyn InstantiationStrategy>,
    solver_backend: SolverBackend,
    failed_result: Option<ProofLoopResult>,
    wall_timeout: Option<Duration>,
    solver_check_deadline: Option<Instant>,
    progress_file: Option<PathBuf>,
    profiler: Option<Profiler>,
    solver_capture: Option<SolverCapture>,
    reuse_proved_properties: bool,
    proved_property_instance_limit: usize,
    split_property_checks: bool,
}

#[derive(thiserror::Error, Debug)]
pub enum Error {
    #[error("Found counter-example")]
    Counterexample,

    #[error(
        "No progress at depth {depth}\nUsed Instantiations:\n{insts}",
        insts = instantiations
            .iter()
            .map(|inst| format!(" - {inst}"))
            .join("\n")
    )]
    NoProgress {
        depth: u16,
        instantiations: Vec<Term>,
    },

    #[error("Hit refinement limit of {n_refines} at depth {depth}")]
    TooManyRefinements { n_refines: u32, depth: u16 },

    #[error("Error: {0}")]
    Anyhow(#[from] anyhow::Error),

    #[error("Solver returned unknown: {0:?}")]
    SolverUnknown(Option<String>),

    #[error("Unable to parse into e-graph: {0}")]
    RecExpr(#[from] egg::RecExprParseError<egg::FromOpError>),
}

pub type Result<T> = std::result::Result<T, Error>;

/// Mutable proof-loop resources available to extensions after a strategy has
/// selected the refinement it intends to install.
pub struct RefinementContext<'a> {
    abstract_problem: &'a mut crate::vmt_bmc_session::VmtBmcSession,
    concrete_vmt_model: &'a VMTModel,
    solver_backend: SolverBackend,
    instantiation_strategy: &'a dyn InstantiationStrategy,
    concrete_validation_checks: &'a mut u64,
    concrete_validation_statistics: &'a mut SolverStatistics,
    allows_concrete_validation: bool,
}

impl RefinementContext<'_> {
    pub fn problem(&self) -> &dyn ProblemContext {
        self.abstract_problem
    }

    pub fn problem_mut(&mut self) -> &mut dyn ProblemContext {
        self.abstract_problem
    }

    /// Confirm that the current abstract counterexample is spurious and return
    /// the matching concrete UNSAT problem for interpolation. Real
    /// counterexamples and solver unknowns terminate the proof loop directly.
    pub fn validate_spurious_counterexample(
        &mut self,
        depth: u16,
    ) -> Result<crate::vmt_bmc_session::VmtBmcSession> {
        if !self.allows_concrete_validation {
            return Err(anyhow::anyhow!("quantified inputs require Yardbird instantiation; concrete interpolation validation is unavailable").into());
        }
        let (result, concrete_problem) = run_concrete_counterexample_check(
            self.concrete_vmt_model,
            depth,
            self.solver_backend,
            self.instantiation_strategy,
        )?;
        *self.concrete_validation_checks += 1;
        accumulate_solver_statistics(
            self.concrete_validation_statistics,
            &concrete_problem.get_solver_statistics(),
        );
        match result {
            SolverCheckResult::Sat => {
                info!("Concrete counterexample found at depth {depth}");
                info!("Counterexample:\n{}", concrete_problem.model_to_string()?);
                Err(Error::Counterexample)
            }
            SolverCheckResult::Unsat => Ok(concrete_problem),
            SolverCheckResult::Unknown => {
                Err(Error::SolverUnknown(concrete_problem.get_reason_unknown()))
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
struct UnsatEventTracker {
    events: Vec<UnsatEventRecord>,
    last_unsat_instantiation_count: u64,
    last_unsat_stats: Option<SolverStatistics>,
}

impl UnsatEventTracker {
    fn record_vmt_event(
        &mut self,
        smt_problem: &crate::vmt_bmc_session::VmtBmcSession,
        bmc_depth: u16,
        global_refinement_step: u32,
        track_instantiations: bool,
    ) {
        let solver_statistics = smt_problem.get_solver_statistics();
        let total_instantiations_added = smt_problem.get_number_instantiations_added();
        let instantiations_since_last_unsat =
            total_instantiations_added.saturating_sub(self.last_unsat_instantiation_count);
        let solver_stats_snapshot = solver_statistics.to_json_value();
        let solver_stats_delta = self
            .last_unsat_stats
            .as_ref()
            .map(|previous| solver_statistics.delta_since(previous))
            .unwrap_or_else(|| solver_statistics.delta_since(&SolverStatistics::new()));
        let core_size = if track_instantiations {
            smt_problem.get_unsat_core().map(|core| core.len() as u32)
        } else {
            None
        };

        self.events.push(UnsatEventRecord {
            event_index: self.events.len() as u32,
            bmc_depth: Some(bmc_depth),
            global_refinement_step: Some(global_refinement_step),
            check_sat_index: None,
            total_instantiations_added,
            instantiations_since_last_unsat,
            core_size,
            conflicts: solver_statistics.get_f64("conflicts"),
            decisions: solver_statistics.get_f64("decisions"),
            restarts: solver_statistics.get_f64("restarts"),
            propagations: solver_statistics.get_f64("propagations"),
            array_ax1: solver_statistics.get_f64("array ax1"),
            array_ax2: solver_statistics.get_f64("array ax2"),
            array_ext_ax: solver_statistics.get_f64("array ext ax"),
            solver_stats_snapshot,
            solver_stats_delta,
        });

        self.last_unsat_instantiation_count = total_instantiations_added;
        self.last_unsat_stats = Some(solver_statistics);
    }
}

impl<'ctx, S> Driver<'ctx, S> {
    pub fn new(
        vmt_model: VMTModel,
        instantiation_strategy: Box<dyn InstantiationStrategy>,
        solver_backend: SolverBackend,
    ) -> Self {
        Self {
            used_instances: vec![],
            const_instances: vec![],
            vmt_model,
            extensions: DriverExtensions::default(),
            dump_solver_path: None,
            track_instantiations: false,
            dump_unsat_core_path: None,
            instantiation_strategy,
            solver_backend,
            failed_result: None,
            wall_timeout: None,
            solver_check_deadline: None,
            progress_file: None,
            profiler: None,
            solver_capture: None,
            reuse_proved_properties: false,
            proved_property_instance_limit: 0,
            split_property_checks: false,
        }
    }

    pub fn with_tracking_options(
        mut self,
        dump_solver: Option<String>,
        track_instantiations: bool,
        dump_unsat_core: Option<String>,
    ) -> Self {
        let dump_solver_requested = dump_solver.is_some();
        self.dump_solver_path = dump_solver;
        self.track_instantiations = track_instantiations || dump_solver_requested;
        self.dump_unsat_core_path = dump_unsat_core;
        self
    }

    /// Recover the partial result after `check_strategy` returns an error.
    /// Setup failures before a solver session exists have no partial result.
    pub fn take_failed_result(&mut self) -> Option<ProofLoopResult> {
        self.failed_result.take()
    }

    pub fn with_wall_timeout(mut self, timeout: Option<Duration>) -> Self {
        self.wall_timeout = timeout;
        self
    }

    /// Interrupt the current solver check in time to checkpoint its native counters.
    pub fn with_solver_check_deadline(mut self, deadline: Option<Instant>) -> Self {
        self.solver_check_deadline = deadline;
        self
    }

    pub fn with_progress_file(mut self, path: Option<PathBuf>) -> Self {
        self.progress_file = path;
        self
    }

    pub fn with_profiler(mut self, profiler: Option<Profiler>) -> Self {
        self.profiler = profiler;
        self
    }

    /// Reassert proved properties only at their original bounded frames.
    pub fn with_proved_property_reuse(mut self, enabled: bool) -> Self {
        self.reuse_proved_properties = enabled;
        self
    }

    pub fn with_proved_property_instance_limit(mut self, limit: usize) -> Self {
        self.proved_property_instance_limit = limit;
        self
    }

    pub fn with_split_property_checks(mut self, enabled: bool) -> Self {
        self.split_property_checks = enabled;
        self
    }

    pub fn with_solver_capture(mut self, capture: Option<SolverCapture>) -> Self {
        self.solver_capture = capture;
        self
    }

    pub fn add_extension(&mut self, ext: impl ProofStrategyExt<S> + 'ctx) -> &mut Self {
        self.extensions.add_extension(ext);
        self
    }

    pub fn add_boxed_extension(&mut self, ext: Box<dyn ProofStrategyExt<S> + 'ctx>) -> &mut Self {
        self.extensions.add_boxed_extension(ext);
        self
    }

    /// The main control flow of the proof loop.
    ///
    /// We loop up until the `target_depth`. Each depth uses the strategy's
    /// optional refinement limit. Each time, we unroll the `vmt_model` up to the current depth,
    /// ask the solver if we have any counter-examples this loop, and then continue.
    ///
    /// The `ProofStrategy` specified by `stat` defines what we do in the case of the
    /// model returning `Unsat`, `Unknown`, and `Sat`.
    pub fn check_strategy(
        &mut self,
        target_depth: u16,
        mut strat: Box<dyn ProofStrategy<'ctx, S>>,
    ) -> Result<ProofLoopResult> {
        self.failed_result = None;
        let driver_start = Instant::now();
        let mut progress = RunProgress {
            termination_reason: "depth_limit".into(),
            error: None,
            elapsed_wall_secs: 0.0,
            target_depth,
            deepest_completed_depth: None,
            depth_completions: Vec::new(),
            solver_instance_counts: None,
            total_instantiations_added: None,
            current_depth: None,
            current_refinement_step: None,
            last_completed_action: None,
        };
        let mut progress_checkpoint = ProgressCheckpoint {
            path: self.progress_file.clone(),
            last_write: None,
        };
        progress_checkpoint.write(&progress, driver_start.elapsed(), true, true)?;
        let concrete_vmt_model = self.vmt_model.clone();
        crate::theories::preparation::validate_vmt_backend(
            &concrete_vmt_model,
            self.solver_backend,
        )?;
        if self.solver_backend == SolverBackend::Cvc5
            && concrete_vmt_model.uses_lambda_terms()
            && !strat.supports_lambda_abstraction()
        {
            return Err(anyhow::anyhow!(
                "the CVC5 backend does not support SMT lambda array terms; use --solver z3"
            )
            .into());
        }
        if strat.get_theory_support().requires_abstraction()
            && concrete_vmt_model.uses_lambda_terms()
            && !strat.supports_lambda_abstraction()
        {
            return Err(anyhow::anyhow!(
                "abstract strategies do not support SMT lambda array terms; rerun with --strategy concrete"
            )
            .into());
        }
        self.vmt_model = strat.configure_model(concrete_vmt_model.clone());
        if let Some(error) = strat.configuration_error() {
            return Err(anyhow::anyhow!("VMT preparation failed: {error}").into());
        }
        let n_refines = strat.refinement_limit().unwrap_or(u32::MAX);
        let mut total_refinement_steps = 0;
        let mut concrete_validation_checks = 0_u64;
        let mut concrete_validation_statistics = SolverStatistics::new();
        let mut unsat_event_tracker = UnsatEventTracker::default();
        let mut profiler = self.profiler.take();
        let profiling = profiler.is_some();
        let mut smt_problem = crate::vmt_bmc_session::VmtBmcSession::new(
            &self.vmt_model,
            &strat,
            self.solver_backend,
            self.track_instantiations,
            self.instantiation_strategy.clone_box(),
            profiling,
            self.solver_capture.clone(),
        )?
        .with_proved_property_reuse(self.reuse_proved_properties)
        .with_proved_property_instance_limit(self.proved_property_instance_limit)
        .with_split_property_checks(self.split_property_checks);

        // Each checkpoint retains the current step before taking the shared
        // finalization path. Individual actions are deliberately not interrupted.
        macro_rules! checkpoint {
            ($label:lifetime, $action:expr, $record:expr, $step_start:expr) => {
                let total = smt_problem.get_number_instantiations_added();
                let count_changed = progress.total_instantiations_added != Some(total);
                progress.total_instantiations_added = Some(total);
                progress.last_completed_action = Some($action.into());
                progress_checkpoint.write(
                    &progress,
                    driver_start.elapsed(),
                    true,
                    count_changed,
                )?;
                if self
                    .wall_timeout
                    .is_some_and(|limit| driver_start.elapsed() >= limit)
                    || self
                        .solver_check_deadline
                        .is_some_and(|end| Instant::now() >= end)
                {
                    progress.termination_reason = "timeout".into();
                    if let Some(mut record) = $record {
                        record.record_timing("driver_step_total", $step_start.elapsed());
                        if let Some(profiler) = &mut profiler {
                            profiler.add_driver_record(record.finish(
                                "timeout",
                                smt_problem.get_instantiations().len(),
                                smt_problem.get_number_instantiations_added(),
                            ));
                        }
                    }
                    break $label;
                }
            };
        }

        let mut driver_record: Option<DriverProfilingRecord> = None;
        let mut step_start = driver_start;
        let mut active_phase: Option<(&str, Instant)> = None;
        let loop_outcome = (|| -> Result<()> {
            'bmc: for depth in 0..target_depth {
                checkpoint!('bmc, if depth == 0 { "setup" } else { "depth_completed" }, None::<DriverProfilingRecord>, driver_start);
                progress.current_depth = Some(depth);
                progress.solver_instance_counts = None;
                progress.current_refinement_step = None;
                progress_checkpoint.write(&progress, driver_start.elapsed(), true, true)?;
                info!("STARTING BMC FOR DEPTH {depth}");
                // The concrete query is fixed at this depth, independently of
                // the successive abstract models and valid refinement lemmas.
                let mut concrete_rejected = false;
                for refinement_step in
                    0..n_refines.saturating_add(smt_problem.additional_property_checks())
                {
                    progress.current_depth = Some(depth);
                    progress.current_refinement_step = Some(refinement_step);
                    progress_checkpoint.write(&progress, driver_start.elapsed(), true, false)?;
                    step_start = Instant::now();
                    driver_record = profiling.then(|| {
                        DriverProfilingRecord::new(
                            depth,
                            refinement_step,
                            smt_problem.get_instantiations().len(),
                            smt_problem.get_number_instantiations_added(),
                        )
                    });
                    total_refinement_steps += 1;
                    let unroll_start = Instant::now();
                    smt_problem.unroll(depth);
                    if let Some(record) = &mut driver_record {
                        record.record_timing("unroll", unroll_start.elapsed());
                        for (stage, secs) in smt_problem.take_last_unroll_profile() {
                            record.record_timing_secs(stage, secs);
                        }
                    }
                    checkpoint!('bmc, "unroll", driver_record.take(), step_start);
                    if depth == 0 && refinement_step == 0 {
                        let seed_start = Instant::now();
                        active_phase = Some(("eager_instantiation", seed_start));
                        strat.seed_instances(&mut smt_problem)?;
                        active_phase = None;
                        if let Some(record) = &mut driver_record {
                            record.record_timing("eager_instantiation", seed_start.elapsed());
                        }
                        checkpoint!('bmc, "eager_instantiation", driver_record.take(), step_start);
                    }
                    let setup_start = Instant::now();
                    active_phase = Some(("strategy_setup", setup_start));
                    let mut state = strat.setup(&smt_problem, depth)?;
                    active_phase = None;
                    if let Some(record) = &mut driver_record {
                        record.record_timing("strategy_setup", setup_start.elapsed());
                    }
                    checkpoint!('bmc, "strategy_setup", driver_record.take(), step_start);
                    let check_start = Instant::now();
                    if let Some(deadline) = self.solver_check_deadline {
                        let remaining = deadline.saturating_duration_since(check_start);
                        // Round up. Both backends interpret zero as unlimited.
                        if let Ok(ms) = u32::try_from(remaining.as_nanos().div_ceil(1_000_000)) {
                            smt_problem.set_timeout_millis(ms.max(1))?;
                        }
                    }
                    let check_result = smt_problem.check_property();
                    if let Some(record) = &mut driver_record {
                        record.record_timing("check", check_start.elapsed());
                        for (stage, secs) in smt_problem.take_last_check_profile() {
                            record.record_timing_secs(stage, secs);
                        }
                    }
                    if let Some(profiler) = &mut profiler {
                        let measurement = smt_problem
                            .take_last_solver_check_profile()
                            .expect("solver profiling should produce one measurement per check");
                        debug_assert_eq!(measurement.result, check_result);
                        let instances_total = smt_problem.get_number_instantiations_added();
                        profiler.record_solver_check(
                            SolverCheckContext {
                                depth,
                                refinement_id: total_refinement_steps,
                                refinement_step,
                                instances_total,
                                solver: smt_problem.solver_profile_metadata(),
                            },
                            measurement,
                        );
                    }
                    progress.solver_instance_counts = Some(smt_problem.solver_instance_counts());
                    if self.solver_check_deadline.is_some_and(|deadline| {
                        Instant::now() >= deadline
                            || (check_result == SolverCheckResult::Unknown
                                && smt_problem
                                    .get_reason_unknown()
                                    .is_some_and(|reason| reason.eq_ignore_ascii_case("timeout")))
                    }) {
                        progress.termination_reason = "timeout".into();
                        progress.last_completed_action = Some("check".into());
                        progress_checkpoint.write(
                            &progress,
                            driver_start.elapsed(),
                            false,
                            true,
                        )?;
                        break 'bmc;
                    }
                    let partial_unsat = check_result == SolverCheckResult::Unsat
                        && smt_problem.has_remaining_property_parts();
                    if check_result == SolverCheckResult::Unsat && !partial_unsat {
                        // A completed check must be recorded even if it crossed
                        // the cooperative deadline before returning.
                        progress.record_depth_completion(
                            depth,
                            driver_start.elapsed(),
                            smt_problem.get_number_instantiations_added(),
                        );
                        progress.last_completed_action = Some("check".into());
                        progress_checkpoint.write(&progress, driver_start.elapsed(), true, true)?;
                        unsat_event_tracker.record_vmt_event(
                            &smt_problem,
                            depth,
                            total_refinement_steps,
                            self.track_instantiations,
                        );
                        info!(
                            "BMC_DEPTH_COMPLETED depth={depth} elapsed_secs={:.6}",
                            driver_start.elapsed().as_secs_f64()
                        );
                    }
                    checkpoint!('bmc, "check", driver_record.take(), step_start);
                    if partial_unsat {
                        let partition_start = Instant::now();
                        assert!(smt_problem.advance_property_partition());
                        if let Some(mut record) = driver_record.take() {
                            record.record_timing("property_partition", partition_start.elapsed());
                            record.record_timing("driver_step_total", step_start.elapsed());
                            if let Some(profiler) = &mut profiler {
                                profiler.add_driver_record(record.finish(
                                    "property_partition_unsat",
                                    smt_problem.get_instantiations().len(),
                                    smt_problem.get_number_instantiations_added(),
                                ));
                            }
                        }
                        checkpoint!('bmc, "property_partition", driver_record.take(), step_start);
                        continue;
                    }
                    let mut action = match check_result {
                        SolverCheckResult::Unsat => {
                            let unsat_start = Instant::now();
                            active_phase = Some(("strategy_unsat", unsat_start));
                            // Handle solver dumping if requested
                            if let Some(ref path) = self.dump_solver_path {
                                info!("Dumping solver to: {}", path);
                                smt_problem.dump_solver_to_file(path)?;
                            }

                            // Handle unsat core dumping if requested
                            if let Some(ref path) = self.dump_unsat_core_path {
                                if self.track_instantiations {
                                    info!("Dumping unsat core to: {}", path);
                                    smt_problem.export_unsat_core_json(path)?;
                                } else {
                                    log::warn!("--dump-unsat-core specified but --track-instantiations not enabled");
                                }
                            }

                            self.extensions.unsat(&mut state, &smt_problem)?;
                            let action = strat.unsat(&mut state, &smt_problem)?;
                            active_phase = None;
                            if let Some(record) = &mut driver_record {
                                record.record_timing("strategy_unsat", unsat_start.elapsed());
                            }
                            action
                        }
                        SolverCheckResult::Unknown => {
                            let unknown_start = Instant::now();
                            active_phase = Some(("strategy_unknown", unknown_start));
                            self.extensions.unknown(&mut state, &smt_problem)?;
                            let action = strat.unknown(&mut state, &smt_problem)?;
                            active_phase = None;
                            if let Some(record) = &mut driver_record {
                                record.record_timing("strategy_unknown", unknown_start.elapsed());
                            }
                            action
                        }
                        SolverCheckResult::Sat => {
                            info!("  refinement: {}", refinement_step);
                            let sat_start = Instant::now();
                            active_phase = Some(("strategy_sat", sat_start));
                            self.extensions
                                .sat(&mut state, &smt_problem, refinement_step)?;
                            let action = strat.sat(&mut state, &smt_problem, refinement_step)?;
                            active_phase = None;
                            if let Some(record) = &mut driver_record {
                                record.record_timing("strategy_sat", sat_start.elapsed());
                            }
                            action
                        }
                    };

                    checkpoint!('bmc, "strategy_action", driver_record.take(), step_start);
                    while matches!(action, ProofAction::Continue)
                        && !strat.has_pending_refinement(&state)
                    {
                        checkpoint!('bmc, "strategy_sat", driver_record.take(), step_start);
                        if !strat.allows_concrete_validation() || concrete_rejected {
                            // Widen the abstract search without delegating any
                            // quantified formula to the concrete solver.
                            let sat_start = Instant::now();
                            active_phase = Some(("strategy_sat", sat_start));
                            action = strat.sat(&mut state, &smt_problem, refinement_step)?;
                            active_phase = None;
                            if let Some(record) = &mut driver_record {
                                record.record_timing("strategy_sat", sat_start.elapsed());
                            }
                            checkpoint!('bmc, "strategy_sat", driver_record.take(), step_start);
                            continue;
                        }
                        info!(
                        "Yardbird found no refinement at depth {depth}; checking the concrete array theory"
                    );
                        let concrete_start = Instant::now();
                        active_phase = Some(("concrete_validation", concrete_start));
                        let (concrete_result, concrete_problem) =
                            self.check_concrete_counterexample(&concrete_vmt_model, depth)?;
                        concrete_validation_checks += 1;
                        accumulate_solver_statistics(
                            &mut concrete_validation_statistics,
                            &concrete_problem.get_solver_statistics(),
                        );
                        active_phase = None;
                        if let Some(record) = &mut driver_record {
                            record.record_timing("concrete_validation", concrete_start.elapsed());
                        }

                        checkpoint!('bmc, "concrete_validation", driver_record.take(), step_start);
                        match concrete_result {
                            SolverCheckResult::Sat => {
                                info!("Concrete counterexample found at depth {depth}");
                                info!("Counterexample:\n{}", concrete_problem.model_to_string()?);
                                return Err(Error::Counterexample);
                            }
                            SolverCheckResult::Unsat => {
                                concrete_rejected = true;
                                info!(
                                "Concrete array theory rejected the abstract counterexample at depth {depth}; expanding Yardbird's e-graph"
                            );
                                let sat_start = Instant::now();
                                active_phase = Some(("strategy_sat", sat_start));
                                action = strat.sat(&mut state, &smt_problem, refinement_step)?;
                                active_phase = None;
                                if let Some(record) = &mut driver_record {
                                    record.record_timing("strategy_sat", sat_start.elapsed());
                                }
                            }
                            SolverCheckResult::Unknown => {
                                return Err(Error::SolverUnknown(
                                    concrete_problem.get_reason_unknown(),
                                ));
                            }
                        }
                    }

                    checkpoint!('bmc, "refinement_search", driver_record.take(), step_start);
                    match action {
                        ProofAction::Continue => {
                            let finish_start = Instant::now();
                            active_phase = Some(("finish", finish_start));
                            let solver_assertions_before =
                                smt_problem.get_number_instantiation_assertions_added();
                            let auxiliary_records_before =
                                smt_problem.get_auxiliary_records().len();
                            {
                                let mut context = RefinementContext {
                                    abstract_problem: &mut smt_problem,
                                    concrete_vmt_model: &concrete_vmt_model,
                                    solver_backend: self.solver_backend,
                                    instantiation_strategy: self.instantiation_strategy.as_ref(),
                                    concrete_validation_checks: &mut concrete_validation_checks,
                                    concrete_validation_statistics:
                                        &mut concrete_validation_statistics,
                                    allows_concrete_validation: strat.allows_concrete_validation(),
                                };
                                self.extensions.refine(&mut state, &mut context)?;
                            }
                            strat.finish(state, &mut smt_problem)?;
                            let instantiations_after = smt_problem.get_instantiations();
                            let solver_assertions_after =
                                smt_problem.get_number_instantiation_assertions_added();
                            let auxiliary_records_after = smt_problem.get_auxiliary_records().len();
                            active_phase = None;
                            if let Some(record) = &mut driver_record {
                                record.record_timing("finish", finish_start.elapsed());
                            }
                            checkpoint!('bmc, "finish", driver_record.take(), step_start);
                            if !refinement_made_progress(
                                solver_assertions_before,
                                auxiliary_records_before,
                                solver_assertions_after,
                                auxiliary_records_after,
                            ) {
                                return Err(Error::NoProgress {
                                    depth,
                                    instantiations: instantiations_after,
                                });
                            }

                            if let Some(mut record) = driver_record.take() {
                                record.record_timing("driver_step_total", step_start.elapsed());
                                if let Some(profiler) = &mut profiler {
                                    profiler.add_driver_record(record.finish(
                                        "continue",
                                        smt_problem.get_instantiations().len(),
                                        smt_problem.get_number_instantiations_added(),
                                    ));
                                }
                            }
                        }
                        ProofAction::NextDepth => {
                            progress.record_depth_completion(
                                depth,
                                driver_start.elapsed(),
                                smt_problem.get_number_instantiations_added(),
                            );
                            progress.last_completed_action = Some("depth_completed".into());
                            progress_checkpoint.write(
                                &progress,
                                driver_start.elapsed(),
                                true,
                                true,
                            )?;
                            if let Some(mut record) = driver_record.take() {
                                record.record_timing("driver_step_total", step_start.elapsed());
                                if let Some(profiler) = &mut profiler {
                                    profiler.add_driver_record(record.finish(
                                        "next_depth",
                                        smt_problem.get_instantiations().len(),
                                        smt_problem.get_number_instantiations_added(),
                                    ));
                                }
                            }
                            continue 'bmc;
                        }
                        ProofAction::FoundCounterexample => {
                            if let Some(mut record) = driver_record.take() {
                                record.record_timing("driver_step_total", step_start.elapsed());
                                if let Some(profiler) = &mut profiler {
                                    profiler.add_driver_record(record.finish(
                                        "found_counterexample",
                                        smt_problem.get_instantiations().len(),
                                        smt_problem.get_number_instantiations_added(),
                                    ));
                                }
                            }
                            return Err(Error::Counterexample);
                        }
                        ProofAction::FoundProof => {
                            if let Some(mut record) = driver_record.take() {
                                record.record_timing("driver_step_total", step_start.elapsed());
                                if let Some(profiler) = &mut profiler {
                                    profiler.add_driver_record(record.finish(
                                        "found_proof",
                                        smt_problem.get_instantiations().len(),
                                        smt_problem.get_number_instantiations_added(),
                                    ));
                                }
                            }
                            progress.termination_reason = "proof".into();
                            break 'bmc;
                        }
                    }
                }
                return Err(Error::TooManyRefinements { n_refines, depth });
            }
            Ok(())
        })();

        if let Err(error) = &loop_outcome {
            progress.termination_reason = match error {
                Error::Counterexample => "counterexample",
                Error::NoProgress { .. } => "no_progress",
                Error::TooManyRefinements { .. } => "refinement_limit",
                Error::SolverUnknown(_) => "solver_unknown",
                _ => "error",
            }
            .into();
            progress.error = Some(error.to_string());
            if let Some(mut record) = driver_record.take() {
                if let Some((phase, start)) = active_phase {
                    record.record_timing(phase, start.elapsed());
                }
                record.record_timing("driver_step_total", step_start.elapsed());
                if let Some(profiler) = &mut profiler {
                    profiler.add_driver_record(record.finish(
                        &progress.termination_reason,
                        smt_problem.get_instantiations().len(),
                        smt_problem.get_number_instantiations_added(),
                    ));
                }
            }
        }

        info!("Building final proof result");
        let mut result = if progress.termination_reason == "timeout" || loop_outcome.is_err() {
            // Strategy::result may invoke IC3IA; a partial run must not do that.
            let (decision_data, abstract_instantiations) = strat.take_logging_artifacts();
            ProofLoopResult {
                counterexample: matches!(loop_outcome, Err(Error::Counterexample)),
                decision_data,
                abstract_instantiations,
                used_instances: smt_problem.get_instantiations(),
                solver_statistics: smt_problem.get_solver_statistics(),
                total_instantiations_added: smt_problem.get_number_instantiations_added(),
                auxiliary_records: smt_problem.get_auxiliary_records().to_vec(),
                ..ProofLoopResult::default()
            }
        } else {
            strat.result(&mut self.vmt_model.clone(), &smt_problem)
        };
        strat.add_statistics(&mut result.solver_statistics);
        result
            .abstract_instantiations
            .extend(strat.take_eager_artifacts());
        if result.found_proof {
            progress.termination_reason = "proof".into();
        }
        record_solver_phase_statistics(
            &mut result.solver_statistics,
            concrete_validation_checks,
            &concrete_validation_statistics,
        );
        result.total_refinement_steps = total_refinement_steps;
        result.unsat_events = unsat_event_tracker.events;
        if let Some(mut profiler) = profiler {
            profiler.record_timing("driver_check_strategy_total", driver_start.elapsed());
            profiler.set_quantifier_provenance(strat.quantifier_provenance());
            profiler.extend_cost_records(strat.take_profiling_records());
            result.profiling = profiler.finish();
        }
        info!("Collecting unsat core metadata");
        result.unsat_core = self.build_unsat_core_info(&smt_problem);
        info!("Collecting indexed instantiation records");
        result.indexed_instantiations = self.build_indexed_instantiation_records(&smt_problem);
        self.annotate_instantiation_core_membership(&mut result);
        progress.total_instantiations_added = Some(smt_problem.get_number_instantiations_added());
        progress.elapsed_wall_secs = driver_start.elapsed().as_secs_f64();
        progress_checkpoint.write(&progress, driver_start.elapsed(), false, true)?;
        result.run_progress = Some(progress);
        info!("Final proof result is ready");
        match loop_outcome {
            Ok(()) => Ok(result),
            Err(error) => {
                self.failed_result = Some(result);
                Err(error)
            }
        }
    }

    fn check_concrete_counterexample(
        &self,
        concrete_vmt_model: &VMTModel,
        depth: u16,
    ) -> Result<(SolverCheckResult, crate::vmt_bmc_session::VmtBmcSession)> {
        run_concrete_counterexample_check(
            concrete_vmt_model,
            depth,
            self.solver_backend,
            self.instantiation_strategy.as_ref(),
        )
    }

    /// Build UnsatCoreInfo from the SMT problem if tracking is enabled
    fn build_unsat_core_info(
        &self,
        smt_problem: &crate::vmt_bmc_session::VmtBmcSession,
    ) -> Option<UnsatCoreInfo> {
        if !self.track_instantiations {
            return None;
        }

        smt_problem.get_unsat_core().map(|core_labels| {
            use std::collections::HashSet;
            let core_set: HashSet<_> = core_labels.iter().collect();
            let core_instantiations = smt_problem
                .get_tracked_labels()
                .iter()
                .filter(|record| core_set.contains(&record.label))
                .map(|record| CoreInstantiation {
                    label: record.label.clone(),
                    term: record.term.clone(),
                    abstract_instantiation_id: record.abstract_instantiation_id.clone(),
                    frame: record.frame,
                    substitution: record.substitution.clone(),
                })
                .collect::<Vec<_>>();
            UnsatCoreInfo {
                core_size: core_instantiations.len(),
                core_instantiations,
            }
        })
    }

    /// Build indexed instantiation records from the SMT problem's tracked labels.
    /// Each record represents a single indexed instantiation added to the solver.
    fn build_indexed_instantiation_records(
        &self,
        smt_problem: &crate::vmt_bmc_session::VmtBmcSession,
    ) -> Vec<crate::training::IndexedInstantiationRecord> {
        if !self.track_instantiations {
            return vec![];
        }

        let core_set: std::collections::HashSet<String> = smt_problem
            .get_unsat_core()
            .unwrap_or_default()
            .into_iter()
            .collect();

        smt_problem
            .get_tracked_labels()
            .iter()
            .cloned()
            .map(|record| crate::training::IndexedInstantiationRecord {
                in_unsat_core: core_set.contains(&record.label),
                ..record
            })
            .collect()
    }

    fn annotate_instantiation_core_membership(&self, result: &mut ProofLoopResult) {
        let core_ids: std::collections::HashSet<String> = result
            .indexed_instantiations
            .iter()
            .filter(|record| record.in_unsat_core)
            .filter_map(|record| record.abstract_instantiation_id.clone())
            .collect();
        for instantiation in &mut result.abstract_instantiations {
            instantiation.in_unsat_core =
                core_ids.contains(&instantiation.abstract_instantiation_id);
        }
    }
}

fn run_concrete_counterexample_check(
    concrete_vmt_model: &VMTModel,
    depth: u16,
    solver_backend: SolverBackend,
    instantiation_strategy: &dyn InstantiationStrategy,
) -> Result<(SolverCheckResult, crate::vmt_bmc_session::VmtBmcSession)> {
    let mut concrete_strategy: Box<dyn ProofStrategy<'_, crate::strategies::RefinementState>> =
        Box::new(crate::strategies::ConcreteArrayZ3::new(false));
    let concrete_vmt_model = concrete_strategy.configure_model(concrete_vmt_model.clone());
    #[cfg(feature = "cvc5-backend")]
    let concrete_vmt_model = if solver_backend == SolverBackend::Cvc5 {
        crate::solver::prepare_cvc5_model(concrete_vmt_model)?
    } else {
        concrete_vmt_model
    };
    let mut concrete_problem = crate::vmt_bmc_session::VmtBmcSession::new(
        &concrete_vmt_model,
        &concrete_strategy,
        solver_backend,
        false,
        instantiation_strategy.clone_box(),
        false,
        None,
    )?;

    for unroll_depth in 0..=depth {
        concrete_problem.unroll(unroll_depth);
    }
    let result = concrete_problem.check_property();
    Ok((result, concrete_problem))
}

struct DriverExtensions<'ctx, S> {
    extensions: Vec<Box<dyn ProofStrategyExt<S> + 'ctx>>,
}

impl<S> std::fmt::Debug for DriverExtensions<'_, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("[<exts..>]")
    }
}

impl<S> Default for DriverExtensions<'_, S> {
    fn default() -> Self {
        Self { extensions: vec![] }
    }
}

impl<'ctx, S> DriverExtensions<'ctx, S> {
    pub fn add_extension(&mut self, ext: impl ProofStrategyExt<S> + 'ctx) -> &mut Self {
        self.extensions.push(Box::new(ext));
        self
    }

    pub fn add_boxed_extension(&mut self, ext: Box<dyn ProofStrategyExt<S> + 'ctx>) -> &mut Self {
        self.extensions.push(ext);
        self
    }
}

impl<S> ProofStrategyExt<S> for DriverExtensions<'_, S> {
    fn unsat(
        &mut self,
        state: &mut S,
        smt: &dyn crate::problem_context::ProblemContext,
    ) -> anyhow::Result<()> {
        for ext in &mut self.extensions {
            ext.unsat(state, smt)?;
        }

        Ok(())
    }

    fn sat(
        &mut self,
        state: &mut S,
        smt: &dyn crate::problem_context::ProblemContext,
        refinement_step: u32,
    ) -> anyhow::Result<()> {
        for ext in &mut self.extensions {
            ext.sat(state, smt, refinement_step)?;
        }

        Ok(())
    }

    fn unknown(
        &mut self,
        state: &mut S,
        smt: &dyn crate::problem_context::ProblemContext,
    ) -> anyhow::Result<()> {
        for ext in &mut self.extensions {
            ext.unknown(state, smt)?;
        }
        Ok(())
    }

    fn refine(&mut self, state: &mut S, context: &mut RefinementContext<'_>) -> Result<()> {
        for ext in &mut self.extensions {
            ext.refine(state, context)?;
        }
        Ok(())
    }
}
