use std::{
    collections::BTreeMap,
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

use serde::{Deserialize, Serialize};

use crate::{solver::SolverCheckResult, utils::SolverStatistics, SolverBackend};

static RUN_ID_SEQUENCE: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ProfilingRunRecord {
    pub quantifier_provenance: crate::theories::quantifiers::provenance::QuantifierProvenance,
    pub timing_secs: BTreeMap<String, f64>,
    pub driver_records: Vec<DriverProfilingRecord>,
    pub cost_records: Vec<ProfilingRecord>,
    pub solver_checks: Vec<SolverCheckProfilingRecord>,
}

#[derive(Debug, Clone)]
struct ProfilingMetadata {
    run_id: String,
    benchmark_id: String,
    strategy: String,
    cost_function: String,
    theory: String,
}

impl ProfilingMetadata {
    fn from_options(options: &crate::YardbirdOptions) -> Self {
        Self {
            run_id: next_run_id(),
            benchmark_id: options
                .filename
                .clone()
                .unwrap_or_else(|| "<unknown>".to_string()),
            strategy: options.strategy.to_string(),
            cost_function: options.cost_function.to_string(),
            theory: options.theory.to_string(),
        }
    }
}

/// The default profiler collects only stage durations. Detailed records are enabled by options.
#[derive(Debug, Clone, Default)]
pub struct Profiler {
    metadata: Option<ProfilingMetadata>,
    pub(crate) progress: Option<crate::driver::progress::SharedProgress>,
    profile: ProfilingRunRecord,
    previous_instance_count: u64,
}

impl Profiler {
    pub fn from_options(options: &crate::YardbirdOptions) -> Self {
        Self {
            metadata: Some(ProfilingMetadata::from_options(options)),
            ..Self::default()
        }
    }

    pub(crate) fn detailed(&self) -> bool {
        self.metadata.is_some()
    }

    pub(crate) fn measure_refinement<T>(
        &self,
        record: &mut Option<DriverProfilingRecord>,
        stage: &'static str,
        operation: impl FnOnce() -> T,
    ) -> T {
        let (result, elapsed) = measure(self.progress.as_ref(), Phase::Refinement, operation);
        if let Some(record) = record {
            record.record_timing(stage, elapsed);
        }
        result
    }

    pub(crate) fn record_solver_check(
        &mut self,
        context: SolverCheckContext,
        measurement: SolverCheckMeasurement,
    ) {
        let Some(metadata) = &self.metadata else {
            return;
        };
        let check_id = self.profile.solver_checks.len() as u64;
        let instances_added_since_previous_check = context
            .instances_total
            .saturating_sub(self.previous_instance_count);
        self.previous_instance_count = context.instances_total;

        self.profile.solver_checks.push(SolverCheckProfilingRecord {
            run_id: metadata.run_id.clone(),
            check_id,
            benchmark_id: metadata.benchmark_id.clone(),
            depth: context.depth,
            refinement_id: context.refinement_id,
            refinement_step: context.refinement_step,
            strategy: metadata.strategy.clone(),
            cost_function: metadata.cost_function.clone(),
            theory: metadata.theory.clone(),
            backend: context.solver.backend,
            result: measurement.result,
            reason_unknown: measurement.reason_unknown,
            logic: context.solver.logic,
            solver_parameters: context.solver.parameters,
            random_seeds: context.solver.random_seeds,
            assertion_count: measurement.assertion_count,
            instances_total: context.instances_total,
            instances_added_since_previous_check,
            timing_ns: measurement.timing_ns,
            statistics_before: measurement.statistics_before,
            statistics_after: measurement.statistics_after,
            statistics_delta: measurement.statistics_delta,
        });
    }

    pub fn set_quantifier_provenance(
        &mut self,
        provenance: crate::theories::quantifiers::provenance::QuantifierProvenance,
    ) {
        self.profile.quantifier_provenance = provenance;
    }

    pub fn add_driver_record(&mut self, record: DriverProfilingRecord) {
        self.profile.driver_records.push(record);
    }

    pub fn extend_cost_records(&mut self, records: Vec<ProfilingRecord>) {
        self.profile.cost_records.extend(records);
    }

    pub fn record_timing(&mut self, stage: &'static str, duration: Duration) {
        *self
            .profile
            .timing_secs
            .entry(stage.to_string())
            .or_insert(0.0) += duration.as_secs_f64();
    }

    pub fn finish(self) -> ProfilingRunRecord {
        self.profile
    }

    pub fn snapshot(&self) -> ProfilingRunRecord {
        self.profile.clone()
    }
}

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize)]
pub struct ProgressTiming {
    pub elapsed_secs: f64,
    pub solver_check_secs: f64,
    pub refinement_secs: f64,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum Phase {
    Other,
    SolverCheck,
    Refinement,
}

impl ProgressTiming {
    pub(crate) fn through(mut self, phase: Phase, end: Duration) -> Self {
        let delta = end.as_secs_f64() - self.elapsed_secs;
        match phase {
            Phase::SolverCheck => self.solver_check_secs += delta,
            Phase::Refinement => self.refinement_secs += delta,
            Phase::Other => {}
        }
        self.elapsed_secs = end.as_secs_f64();
        self
    }
}

// Use the same interval for detailed records, solver statistics and checkpoints.
fn measure<T>(
    progress: Option<&crate::driver::progress::SharedProgress>,
    phase: Phase,
    operation: impl FnOnce() -> T,
) -> (T, Duration) {
    let now = Instant::now();
    let (previous, start) =
        progress.map_or((Phase::Other, now), |p| p.borrow_mut().switch(phase, now));
    let result = operation();
    let end = Instant::now();
    if let Some(p) = progress {
        p.borrow_mut().switch(previous, end);
    }
    (result, end - start)
}

fn next_run_id() -> String {
    let timestamp_nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos())
        .unwrap_or_default();
    let sequence = RUN_ID_SEQUENCE.fetch_add(1, Ordering::Relaxed);
    format!(
        "yardbird-{timestamp_nanos}-pid{}-{sequence}",
        std::process::id()
    )
}

#[derive(Debug, Clone)]
pub(crate) struct SolverCheckContext {
    pub depth: u16,
    pub refinement_id: u32,
    pub refinement_step: u32,
    pub instances_total: u64,
    pub solver: SolverProfileMetadata,
}

#[derive(Debug, Clone)]
pub(crate) struct SolverProfileMetadata {
    pub backend: SolverBackend,
    pub logic: String,
    pub parameters: BTreeMap<String, String>,
    pub random_seeds: BTreeMap<String, u64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SolverCheckProfilingRecord {
    pub run_id: String,
    pub check_id: u64,
    pub benchmark_id: String,
    pub depth: u16,
    pub refinement_id: u32,
    pub refinement_step: u32,
    pub strategy: String,
    pub cost_function: String,
    pub theory: String,
    pub backend: SolverBackend,
    pub result: SolverCheckResult,
    pub reason_unknown: Option<String>,
    pub logic: String,
    pub solver_parameters: BTreeMap<String, String>,
    pub random_seeds: BTreeMap<String, u64>,
    pub assertion_count: u64,
    pub instances_total: u64,
    pub instances_added_since_previous_check: u64,
    pub timing_ns: SolverCheckTiming,
    pub statistics_before: SolverStatistics,
    pub statistics_after: SolverStatistics,
    pub statistics_delta: SolverStatistics,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct SolverCheckTiming {
    pub property_push: u64,
    pub raw_check: u64,
    pub model_acquisition: u64,
    pub proof_core_access: u64,
    pub property_pop: u64,
    pub statistics_collection: u64,
    pub total_check_handling: u64,
}

#[derive(Debug, Copy, Clone)]
pub(crate) enum SolverCheckPhase {
    PropertyPush,
    ModelAcquisition,
    ProofCoreAccess,
    PropertyPop,
    StatisticsCollection,
}

pub(crate) struct SolverCheckTimer {
    total_start: Option<Instant>,
    statistics_before: Option<SolverStatistics>,
    timing: SolverCheckTiming,
}

impl SolverCheckTimer {
    pub fn new(enabled: bool, statistics: impl FnOnce() -> SolverStatistics) -> Self {
        Self {
            total_start: enabled.then(Instant::now),
            statistics_before: enabled.then(statistics),
            timing: SolverCheckTiming::default(),
        }
    }

    pub fn measure<T>(&mut self, phase: SolverCheckPhase, operation: impl FnOnce() -> T) -> T {
        let Some(start) = self.total_start.as_ref().map(|_| Instant::now()) else {
            return operation();
        };
        let result = operation();
        let elapsed = duration_nanos(start.elapsed());
        match phase {
            SolverCheckPhase::PropertyPush => self.timing.property_push = elapsed,
            SolverCheckPhase::ModelAcquisition => self.timing.model_acquisition = elapsed,
            SolverCheckPhase::ProofCoreAccess => self.timing.proof_core_access = elapsed,
            SolverCheckPhase::PropertyPop => self.timing.property_pop = elapsed,
            SolverCheckPhase::StatisticsCollection => {
                self.timing.statistics_collection = elapsed;
            }
        }
        result
    }

    pub fn measure_raw<T>(
        &mut self,
        progress: Option<&crate::driver::progress::SharedProgress>,
        operation: impl FnOnce() -> T,
    ) -> (T, Duration) {
        let (result, elapsed) = measure(progress, Phase::SolverCheck, operation);
        if self.total_start.is_some() {
            self.timing.raw_check = duration_nanos(elapsed);
        }
        (result, elapsed)
    }

    pub fn finish(
        mut self,
        result: SolverCheckResult,
        reason_unknown: Option<String>,
        assertion_count: u64,
        statistics: impl FnOnce() -> SolverStatistics,
    ) -> Option<SolverCheckMeasurement> {
        let total_start = self.total_start?;
        let statistics_before = self.statistics_before?;
        let statistics_after = statistics();
        self.timing.total_check_handling = duration_nanos(total_start.elapsed());

        Some(SolverCheckMeasurement {
            result,
            reason_unknown,
            assertion_count,
            timing_ns: self.timing,
            statistics_delta: statistics_after.delta_snapshot_since(&statistics_before),
            statistics_before,
            statistics_after,
        })
    }
}

fn duration_nanos(duration: Duration) -> u64 {
    duration.as_nanos().try_into().unwrap_or(u64::MAX)
}

#[derive(Debug, Clone)]
pub(crate) struct SolverCheckMeasurement {
    pub result: SolverCheckResult,
    pub reason_unknown: Option<String>,
    pub assertion_count: u64,
    pub timing_ns: SolverCheckTiming,
    pub statistics_before: SolverStatistics,
    pub statistics_after: SolverStatistics,
    pub statistics_delta: SolverStatistics,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProfilingRecord {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub countermodel_trace: Option<crate::countermodel::CountermodelTrace>,
    #[serde(default)]
    pub effort: Vec<crate::policy::effort::EffortRecord>,
    #[serde(default)]
    pub installations: Vec<InstallationRecord>,
    pub scope: String,
    pub bmc_depth: Option<u16>,
    pub refinement_step: Option<u32>,
    pub array_types: Vec<(String, String)>,
    pub timing_secs: BTreeMap<String, f64>,
    pub counters: BTreeMap<String, u64>,
    pub cost_rec: CostRecProfile,
    pub egraph: EGraphProfile,
    pub rule_instantiation: RuleInstantiationProfile,
    /// Rule name -> search phase -> work observed at this depth/refinement.
    #[serde(default)]
    pub quantifier_work: BTreeMap<String, BTreeMap<String, QuantifierWorkProfile>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DriverProfilingRecord {
    pub bmc_depth: u16,
    pub refinement_step: u32,
    pub action: String,
    pub timing_secs: BTreeMap<String, f64>,
    pub unique_instances_before: usize,
    pub unique_instances_after: usize,
    pub indexed_assertions_before: u64,
    pub indexed_assertions_after: u64,
}

impl DriverProfilingRecord {
    pub fn new(
        bmc_depth: u16,
        refinement_step: u32,
        unique_instances_before: usize,
        indexed_assertions_before: u64,
    ) -> Self {
        Self {
            bmc_depth,
            refinement_step,
            action: String::new(),
            timing_secs: BTreeMap::new(),
            unique_instances_before,
            unique_instances_after: unique_instances_before,
            indexed_assertions_before,
            indexed_assertions_after: indexed_assertions_before,
        }
    }

    pub fn record_timing(&mut self, stage: &'static str, duration: Duration) {
        *self.timing_secs.entry(stage.to_string()).or_insert(0.0) += duration.as_secs_f64();
    }

    pub fn record_timing_secs(&mut self, stage: impl Into<String>, secs: f64) {
        *self.timing_secs.entry(stage.into()).or_insert(0.0) += secs;
    }

    pub fn finish(
        mut self,
        action: impl Into<String>,
        unique_instances_after: usize,
        indexed_assertions_after: u64,
    ) -> Self {
        self.action = action.into();
        self.unique_instances_after = unique_instances_after;
        self.indexed_assertions_after = indexed_assertions_after;
        self
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CostRecProfile {
    pub total_calls: u64,
    pub total_secs: f64,
    pub total_expr_nodes: u64,
    pub max_expr_nodes: usize,
    pub by_site: BTreeMap<String, CostRecSiteProfile>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CostRecSiteProfile {
    pub calls: u64,
    pub secs: f64,
    pub expr_nodes: u64,
    pub max_expr_nodes: usize,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EGraphProfile {
    pub classes_before_update: Option<usize>,
    pub nodes_before_update: Option<usize>,
    pub classes_after_update: Option<usize>,
    pub nodes_after_update: Option<usize>,
    pub classes_before_rule_search: Option<usize>,
    pub nodes_before_rule_search: Option<usize>,
    pub classes_after_rule_search: Option<usize>,
    pub nodes_after_rule_search: Option<usize>,
    pub rule_search_rounds: Option<usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct RuleInstantiationProfile {
    pub rule_search_calls: u64,
    pub rule_instantiation_calls: u64,
    pub skipped_instantiation_calls: u64,
    pub matches_total: u64,
    pub substitutions_total: u64,
    pub substitutions_explored: u64,
    pub candidates_generated: u64,
    pub candidates_selected: u64,
    pub by_rule: BTreeMap<String, RuleProfile>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct RuleProfile {
    pub search_calls: u64,
    pub search_secs: f64,
    #[serde(rename = "apply_calls")]
    pub instantiation_calls: u64,
    #[serde(rename = "apply_secs")]
    pub instantiation_secs: f64,
    #[serde(rename = "skipped_apply_calls")]
    pub skipped_instantiation_calls: u64,
    pub matches_total: u64,
    pub substitutions_total: u64,
    pub substitutions_explored: u64,
    pub candidates_generated: u64,
    pub candidates_selected: u64,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct QuantifierWorkProfile {
    pub timing_secs: BTreeMap<String, f64>,
    pub counters: BTreeMap<String, u64>,
}

pub(crate) struct QuantifierPhaseGuard(
    std::rc::Rc<std::cell::RefCell<RefinementProfilingCollector>>,
);
impl QuantifierPhaseGuard {
    pub fn new(
        collector: std::rc::Rc<std::cell::RefCell<RefinementProfilingCollector>>,
        phase: &str,
    ) -> Self {
        collector.borrow_mut().quantifier_phase = Some(phase.to_string());
        Self(collector)
    }
}
impl Drop for QuantifierPhaseGuard {
    fn drop(&mut self) {
        self.0.borrow_mut().quantifier_phase = None;
    }
}

pub struct RefinementProfilingCollector {
    record: ProfilingRecord,
    quantifier_phase: Option<String>,
}

impl RefinementProfilingCollector {
    pub(crate) fn record_countermodel_trace(
        &mut self,
        trace: crate::countermodel::CountermodelTrace,
    ) {
        self.record.countermodel_trace = Some(trace);
    }
    pub(crate) fn record_effort(&mut self, record: crate::policy::effort::EffortRecord) {
        self.record.effort.push(record);
    }
    pub fn new(
        scope: impl Into<String>,
        bmc_depth: Option<u16>,
        refinement_step: Option<u32>,
        array_types: Vec<(String, String)>,
    ) -> Self {
        Self {
            quantifier_phase: None,
            record: ProfilingRecord {
                countermodel_trace: None,
                effort: Vec::new(),
                installations: Vec::new(),
                scope: scope.into(),
                bmc_depth,
                refinement_step,
                array_types,
                timing_secs: BTreeMap::new(),
                counters: BTreeMap::new(),
                cost_rec: CostRecProfile::default(),
                egraph: EGraphProfile::default(),
                rule_instantiation: RuleInstantiationProfile::default(),
                quantifier_work: BTreeMap::new(),
            },
        }
    }

    pub fn record_timing(&mut self, stage: &'static str, duration: Duration) {
        *self
            .record
            .timing_secs
            .entry(stage.to_string())
            .or_insert(0.0) += duration.as_secs_f64();
    }

    pub fn add_counter(&mut self, counter: &'static str, amount: u64) {
        *self.record.counters.entry(counter.to_string()).or_insert(0) += amount;
    }

    pub fn set_egraph_before_update(&mut self, classes: usize, nodes: usize) {
        self.record.egraph.classes_before_update = Some(classes);
        self.record.egraph.nodes_before_update = Some(nodes);
    }

    pub fn set_egraph_after_update(&mut self, classes: usize, nodes: usize) {
        self.record.egraph.classes_after_update = Some(classes);
        self.record.egraph.nodes_after_update = Some(nodes);
    }

    pub fn set_egraph_before_rule_search(&mut self, classes: usize, nodes: usize) {
        self.record.egraph.classes_before_rule_search = Some(classes);
        self.record.egraph.nodes_before_rule_search = Some(nodes);
    }

    pub fn set_egraph_after_rule_search(
        &mut self,
        classes: usize,
        nodes: usize,
        search_rounds: usize,
    ) {
        self.record.egraph.classes_after_rule_search = Some(classes);
        self.record.egraph.nodes_after_rule_search = Some(nodes);
        self.record.egraph.rule_search_rounds = Some(search_rounds);
    }

    pub fn record_cost<T>(
        &mut self,
        site: &'static str,
        expr_nodes: usize,
        compute: impl FnOnce() -> T,
    ) -> T {
        let start = Instant::now();
        let result = compute();
        let elapsed = start.elapsed();
        self.add_cost_record(site, expr_nodes, elapsed);
        result
    }

    pub fn record_quantifier_counter(&mut self, rule: &str, counter: &str, amount: u64) {
        if let Some(phase) = &self.quantifier_phase {
            let work = self
                .record
                .quantifier_work
                .entry(rule.to_string())
                .or_default()
                .entry(phase.clone())
                .or_default();
            *work.counters.entry(counter.to_string()).or_default() += amount;
        }
    }

    pub fn record_quantifier_timing(&mut self, rule: &str, stage: &str, duration: Duration) {
        if let Some(phase) = &self.quantifier_phase {
            let work = self
                .record
                .quantifier_work
                .entry(rule.to_string())
                .or_default()
                .entry(phase.clone())
                .or_default();
            *work.timing_secs.entry(stage.to_string()).or_default() += duration.as_secs_f64();
        }
    }

    /// Record direct e-graph matching.
    pub fn record_rule_search(
        &mut self,
        rule_name: &str,
        matches: usize,
        substitutions: usize,
        duration: Duration,
    ) {
        self.record_quantifier_counter(rule_name, "matches_returned", substitutions as u64);
        self.record_quantifier_timing(rule_name, "matching", duration);
        let profile = &mut self.record.rule_instantiation;
        profile.rule_search_calls += 1;
        profile.matches_total += matches as u64;
        profile.substitutions_total += substitutions as u64;

        let rule_profile = profile.by_rule.entry(rule_name.to_string()).or_default();
        rule_profile.search_calls += 1;
        rule_profile.search_secs += duration.as_secs_f64();
        rule_profile.matches_total += matches as u64;
        rule_profile.substitutions_total += substitutions as u64;
    }

    pub fn record_rule_instantiation(
        &mut self,
        rule_name: &str,
        substitutions_explored: usize,
        skipped: bool,
        duration: Duration,
    ) {
        self.record_quantifier_counter(
            rule_name,
            "grounding_attempts",
            substitutions_explored as u64,
        );
        self.record_quantifier_timing(rule_name, "grounding_and_instantiation", duration);
        let profile = &mut self.record.rule_instantiation;
        profile.rule_instantiation_calls += 1;
        profile.substitutions_explored += substitutions_explored as u64;
        if skipped {
            profile.skipped_instantiation_calls += 1;
        }

        let rule_profile = profile.by_rule.entry(rule_name.to_string()).or_default();
        rule_profile.instantiation_calls += 1;
        rule_profile.instantiation_secs += duration.as_secs_f64();
        rule_profile.substitutions_explored += substitutions_explored as u64;
        if skipped {
            rule_profile.skipped_instantiation_calls += 1;
        }
    }

    pub fn record_rule_candidates(&mut self, rule_name: &str, generated: usize, selected: usize) {
        self.record_quantifier_counter(rule_name, "candidates_grounded", generated as u64);
        self.record_quantifier_counter(rule_name, "candidates_selected", selected as u64);
        let profile = &mut self.record.rule_instantiation;
        profile.candidates_generated += generated as u64;
        profile.candidates_selected += selected as u64;

        let rule_profile = profile.by_rule.entry(rule_name.to_string()).or_default();
        rule_profile.candidates_generated += generated as u64;
        rule_profile.candidates_selected += selected as u64;
    }

    pub fn finish(self) -> ProfilingRecord {
        self.record
    }

    fn add_cost_record(&mut self, site: &'static str, expr_nodes: usize, duration: Duration) {
        let secs = duration.as_secs_f64();
        self.record.cost_rec.total_calls += 1;
        self.record.cost_rec.total_secs += secs;
        self.record.cost_rec.total_expr_nodes += expr_nodes as u64;
        self.record.cost_rec.max_expr_nodes = self.record.cost_rec.max_expr_nodes.max(expr_nodes);

        let site_record = self
            .record
            .cost_rec
            .by_site
            .entry(site.to_string())
            .or_default();
        site_record.calls += 1;
        site_record.secs += secs;
        site_record.expr_nodes += expr_nodes as u64;
        site_record.max_expr_nodes = site_record.max_expr_nodes.max(expr_nodes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::utils::StatisticsValue;

    fn measurement(result: SolverCheckResult) -> SolverCheckMeasurement {
        let mut statistics_after = SolverStatistics::new();
        statistics_after.insert("conflicts".to_string(), StatisticsValue::UInt(3));
        let statistics_before = SolverStatistics::new();
        let statistics_delta = statistics_after.delta_snapshot_since(&statistics_before);

        SolverCheckMeasurement {
            result,
            reason_unknown: None,
            assertion_count: 2,
            timing_ns: SolverCheckTiming {
                raw_check: 25,
                total_check_handling: 40,
                ..SolverCheckTiming::default()
            },
            statistics_before,
            statistics_after,
            statistics_delta,
        }
    }

    fn context(refinement_step: u32, instances_total: u64) -> SolverCheckContext {
        SolverCheckContext {
            depth: 0,
            refinement_id: refinement_step + 1,
            refinement_step,
            instances_total,
            solver: SolverProfileMetadata {
                backend: SolverBackend::Z3,
                logic: "QF_AUFLIA".to_string(),
                parameters: BTreeMap::from([("random_seed".to_string(), "0".to_string())]),
                random_seeds: BTreeMap::from([("random_seed".to_string(), 0)]),
            },
        }
    }

    #[test]
    fn profiler_owns_check_identity_instance_deltas_and_serialization() {
        let mut options =
            crate::YardbirdOptions::from_filename("examples/array/array_copy.vmt".to_string());
        options.strategy = crate::Strategy::Concrete;
        options.profile = true;
        let mut profiler = Profiler::from_options(&options);

        profiler.record_solver_check(context(0, 2), measurement(SolverCheckResult::Sat));
        profiler.record_solver_check(context(1, 5), measurement(SolverCheckResult::Unsat));

        let serialized = serde_json::to_string(&profiler.finish()).unwrap();
        let json: serde_json::Value = serde_json::from_str(&serialized).unwrap();
        let profile: ProfilingRunRecord = serde_json::from_str(&serialized).unwrap();

        assert!(json.get("schema_version").is_none());
        assert!(json.get("enabled").is_none());
        assert!(json.get("solver_profiling_enabled").is_none());
        assert!(json.get("cost_profiling_enabled").is_none());
        assert!(json["solver_checks"][0].get("transcript_path").is_none());
        assert_eq!(profile.solver_checks.len(), 2);
        assert_eq!(profile.solver_checks[0].check_id, 0);
        assert_eq!(profile.solver_checks[1].check_id, 1);
        assert_eq!(
            profile.solver_checks[0].run_id,
            profile.solver_checks[1].run_id
        );
        assert_eq!(
            profile.solver_checks[0].instances_added_since_previous_check,
            2
        );
        assert_eq!(
            profile.solver_checks[1].instances_added_since_previous_check,
            3
        );
        assert_eq!(
            profile.solver_checks[1]
                .statistics_delta
                .get_f64("conflicts"),
            Some(3.0)
        );
    }
}

/// An actual installation attempt. A missing result means normalization could
/// not produce an installable formula; it does not mean deduplication.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InstallationRecord {
    pub abstract_instantiation_id: Option<String>,
    pub term: String,
    pub result: Option<crate::instance_installation::request::InstantiationInstallResult>,
}
