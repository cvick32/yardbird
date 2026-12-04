use smt2parser::concrete::{Command, SyntaxBuilder, Term};
use smt2parser::let_extract::LetExtract;
use smt2parser::vmt::{
    array_abstractor::ArrayAbstractor, array_term_simplifier::ArrayTermSimplifier,
};
use smt2parser::CommandStream;
use std::path::Path;

use crate::driver::{
    accumulate_solver_statistics, record_solver_phase_statistics, refinement_made_progress,
};
use crate::profiling::{Profiler, ProfilingRunRecord, SolverCheckContext, SolverProfileMetadata};
use crate::smtlib_refinement_session::SmtlibRefinementSession;
use crate::solver::{
    check::{run_solver_check, SolverCheckRequest},
    new_solver_backend_for_input, SolverCapture, SolverCheckResult, YardbirdSolver,
};
use crate::strategies::{ProofAction, ProofStrategy};
use crate::{training::UnsatEventRecord, utils::SolverStatistics};
use crate::{ProofLoopResult, SolverBackend};

/// Represents an SMTLIB problem (non-transition system)
/// Supports both incremental (multiple check-sat with push/pop) and
/// non-incremental (single check-sat) solving
#[derive(Clone, Debug)]
pub struct SMTLIBProblem {
    /// All commands from the .smt2 file in order
    commands: Vec<Command>,

    /// Logic string (from set-logic command)
    logic: Option<String>,

    /// Sort declarations
    sorts: Vec<Command>,

    /// Function and constant declarations
    function_definitions: Vec<Command>,

    /// Assertion commands
    assertions: Vec<Command>,

    /// Locations where check-sat appears (indices in the command stream)
    check_sat_positions: Vec<usize>,

    /// Whether this problem uses incremental solving (has push/pop)
    is_incremental: bool,
}

#[derive(Debug)]
pub enum SMTLIBError {
    FileError,
    ParseError,
}

impl From<std::io::Error> for SMTLIBError {
    fn from(_value: std::io::Error) -> Self {
        SMTLIBError::FileError
    }
}

impl From<smt2parser::concrete::Error> for SMTLIBError {
    fn from(_value: smt2parser::concrete::Error) -> Self {
        SMTLIBError::ParseError
    }
}

impl SMTLIBProblem {
    pub fn as_smt2_string(&self) -> String {
        use itertools::Itertools;
        self.commands
            .iter()
            .map(|command| format!("{}", command.clone().accept(&mut SyntaxBuilder).unwrap()))
            .join("\n")
    }

    fn preprocess_commands(commands: Vec<Command>) -> Vec<Command> {
        commands
            .into_iter()
            .map(|cmd| match cmd {
                Command::Assert { term } => Command::Assert {
                    term: LetExtract::substitute(term),
                },
                Command::DefineFun { sig, term } => Command::DefineFun {
                    sig,
                    term: LetExtract::substitute(term),
                },
                other => other,
            })
            .collect()
    }

    /// Parse an SMTLIB file from a path
    pub fn from_path(path: impl AsRef<Path>) -> Result<Self, SMTLIBError> {
        let file = std::fs::File::open(path.as_ref())?;
        let reader = std::io::BufReader::new(file);
        let command_stream = CommandStream::new(
            reader,
            SyntaxBuilder,
            Some(path.as_ref().to_string_lossy().to_string()),
        );

        let commands: Vec<Command> = command_stream.into_iter().collect::<Result<Vec<_>, _>>()?;

        Self::from_commands(commands)
    }

    /// Create an SMTLIBProblem from a list of commands
    pub fn from_commands(commands: Vec<Command>) -> Result<Self, SMTLIBError> {
        let commands = Self::preprocess_commands(commands);
        let mut logic = None;
        let mut sorts = Vec::new();
        let mut function_definitions = Vec::new();
        let mut assertions = Vec::new();
        let mut check_sat_positions = Vec::new();
        let mut is_incremental = false;

        for (idx, command) in commands.iter().enumerate() {
            match command {
                Command::SetLogic { symbol } => {
                    logic = Some(symbol.0.clone());
                }
                Command::DeclareSort { .. } => {
                    sorts.push(command.clone());
                }
                Command::DeclareFun { .. } | Command::DeclareConst { .. } => {
                    function_definitions.push(command.clone());
                }
                Command::DefineFun { .. } => {
                    function_definitions.push(command.clone());
                }
                Command::Assert { .. } => {
                    assertions.push(command.clone());
                }
                Command::CheckSat | Command::CheckSatAssuming { .. } => {
                    check_sat_positions.push(idx);
                }
                Command::Push { .. } | Command::Pop { .. } => {
                    is_incremental = true;
                }
                _ => {
                    // Ignore other commands (get-model, set-option, etc.)
                }
            }
        }

        Ok(SMTLIBProblem {
            commands,
            logic,
            sorts,
            function_definitions,
            assertions,
            check_sat_positions,
            is_incremental,
        })
    }

    /// Returns true if this problem uses incremental solving (has push/pop)
    pub fn is_incremental(&self) -> bool {
        self.is_incremental
    }

    pub fn num_check_sats(&self) -> usize {
        self.check_sat_positions.len()
    }

    pub fn get_commands(&self) -> &[Command] {
        &self.commands
    }

    pub fn get_assertions(&self) -> &[Command] {
        &self.assertions
    }

    pub fn get_sorts(&self) -> Vec<Command> {
        self.sorts.clone()
    }

    pub fn get_function_definitions(&self) -> Vec<Command> {
        self.function_definitions.clone()
    }

    pub fn get_logic(&self) -> Option<String> {
        self.logic.clone()
    }

    pub fn as_commands(&self) -> Vec<Command> {
        self.commands.clone()
    }

    /// Abstract array theory (select/store operations) into uninterpreted functions (Read/Write).
    /// Returns (abstracted_problem, discovered_array_types) where discovered_array_types is a vector
    /// of (index_sort, value_sort) pairs for all array types found in the problem.
    pub fn abstract_array_theory(&self) -> (SMTLIBProblem, Vec<(String, String)>) {
        self.abstract_array_theory_with_preprocessing(false)
    }

    pub fn abstract_array_theory_with_preprocessing(
        &self,
        preprocess_exact_read_after_write: bool,
    ) -> (SMTLIBProblem, Vec<(String, String)>) {
        let mut abstractor = ArrayAbstractor::default();
        let mut simplifier = ArrayTermSimplifier::from_commands(&self.commands);
        let mut abstracted_commands = vec![];

        for command in &self.commands {
            let command = if preprocess_exact_read_after_write {
                simplifier.simplify_command(command.clone())
            } else {
                command.clone()
            };
            abstracted_commands.push(command.accept(&mut abstractor).unwrap());
        }
        if preprocess_exact_read_after_write {
            log::debug!(
                "simplified {} exact native read-after-write terms before SMT-LIB abstraction",
                simplifier.exact_read_after_write_rewrites()
            );
        }

        // Add array type definitions at the beginning
        let mut array_definitions = abstractor.get_array_type_definitions();
        array_definitions.extend(abstracted_commands);

        // Extract discovered types from the abstractor
        let discovered_types = abstractor.sorted_array_types();

        (
            SMTLIBProblem::from_commands(array_definitions).unwrap(),
            discovered_types,
        )
    }

    /// Get assertion terms for subterm extraction
    pub fn get_assertion_terms(&self) -> Vec<Term> {
        self.assertions
            .iter()
            .filter_map(|cmd| match cmd {
                Command::Assert { term } => Some(term.clone()),
                _ => None,
            })
            .collect()
    }
}

/// Result of a single check-sat command
#[derive(Debug, Clone)]
pub struct CheckSatResult {
    /// The satisfiability result
    pub result: SolverCheckResult,
    /// The index of the check-sat command in the original command stream
    pub command_index: usize,
    /// Model if sat (only stored if explicitly requested)
    pub model: Option<String>,
}

/// Solver for executing SMTLIB problems
/// Handles incremental solving with push/pop and multiple check-sat commands
pub struct SmtlibCommandExecutor {
    solver: Box<dyn YardbirdSolver>,
    logic: String,
    check_sat_results: Vec<CheckSatResult>,
    profiler: Option<Profiler>,
    active_assertion_count: u64,
    assertion_scope_stack: Vec<u64>,
}

impl SmtlibCommandExecutor {
    /// Create a new SMTLIB solver with the given logic, defaulting to Z3.
    pub fn new(logic: Option<String>) -> anyhow::Result<Self> {
        Self::new_with_backend(logic, SolverBackend::Z3, None)
    }

    /// Create a new SMTLIB solver with the given logic and backend.
    pub fn new_with_backend(
        logic: Option<String>,
        backend: SolverBackend,
        capture: Option<SolverCapture>,
    ) -> anyhow::Result<Self> {
        Self::with_input(logic, backend, capture, None)
    }

    /// Select the backend's native array settings from the parsed SMT-LIB input.
    pub fn for_problem(
        problem: &SMTLIBProblem,
        backend: SolverBackend,
        capture: Option<SolverCapture>,
    ) -> anyhow::Result<Self> {
        Self::with_input(
            problem.get_logic(),
            backend,
            capture,
            Some(problem.get_commands()),
        )
    }

    fn with_input(
        logic: Option<String>,
        backend: SolverBackend,
        capture: Option<SolverCapture>,
        commands: Option<&[Command]>,
    ) -> anyhow::Result<Self> {
        let logic = logic.unwrap_or_else(|| "QF_UFLIA".to_string());
        Ok(SmtlibCommandExecutor {
            solver: new_solver_backend_for_input(
                backend,
                &logic,
                capture,
                commands.map(|input| input.iter().cloned()),
            )?,
            logic,
            check_sat_results: Vec::new(),
            profiler: None,
            active_assertion_count: 0,
            assertion_scope_stack: vec![],
        })
    }

    pub fn with_profiler(mut self, profiler: Option<Profiler>) -> Self {
        self.profiler = profiler;
        self
    }

    /// Execute all commands from an SMTLIB problem
    pub fn execute(&mut self, problem: &SMTLIBProblem) -> anyhow::Result<()> {
        crate::theory_support::validate_logic_for_commands(&self.logic, problem.get_commands())?;
        for (idx, command) in problem.get_commands().iter().enumerate() {
            self.execute_command(command, idx)?;
        }
        Ok(())
    }

    /// Execute a single command
    fn execute_command(&mut self, command: &Command, command_index: usize) -> anyhow::Result<()> {
        match command {
            Command::Assert { term } => {
                self.handle_assert(term)?;
            }
            Command::CheckSat => {
                let result = self.run_check_sat_command(command_index);
                self.solver.complete_check();
                self.check_sat_results.push(result);
            }
            Command::CheckSatAssuming { literals } => {
                let result = self.handle_check_sat_assuming(command_index, literals)?;
                self.solver.complete_check();
                self.check_sat_results.push(result);
            }
            Command::Push { level } => {
                let num_levels: u32 = level.try_into().unwrap_or(1);
                for _ in 0..num_levels {
                    self.solver.push();
                    self.assertion_scope_stack.push(self.active_assertion_count);
                }
            }
            Command::Pop { level } => {
                let num_levels: u32 = level.try_into().unwrap_or(1);
                for _ in 0..num_levels {
                    self.solver.pop(1);
                    self.active_assertion_count =
                        self.assertion_scope_stack.pop().unwrap_or_default();
                }
            }
            Command::DeclareFun { .. }
            | Command::DeclareConst { .. }
            | Command::DefineFun { .. }
            | Command::DeclareSort { .. } => {
                // Handle declarations through the backend term context.
                self.solver.accept_command(command)?;
            }
            Command::SetLogic { .. } | Command::SetOption { .. } | Command::SetInfo { .. } => {
                // Logic and metadata are handled during problem construction/backend setup.
            }
            _ => {
                // Ignore other commands (get-model, exit, etc.)
            }
        }
        Ok(())
    }

    /// Handle an assert command
    fn handle_assert(&mut self, term: &Term) -> anyhow::Result<()> {
        self.solver.assert_term(term)?;
        self.active_assertion_count += 1;
        Ok(())
    }

    /// Execute a direct SMT-LIB `check-sat` command.
    ///
    /// This command-stream path reports the result without acquiring a model
    /// or an UNSAT core. Later SMT-LIB commands may request those separately.
    fn run_check_sat_command(&mut self, command_index: usize) -> CheckSatResult {
        let outcome = run_solver_check(
            self.solver.as_mut(),
            SolverCheckRequest {
                progress_timings: None,
                profiling_enabled: self.profiler.is_some(),
                assertion_count: self.active_assertion_count,
                temporary_negated_property: None,
                assumptions: &[],
                model_terms: None,
                capture_unsat_core: false,
            },
        );

        if let Some(measurement) = outcome.measurement {
            let refinement_step = self.check_sat_results.len().try_into().unwrap_or(u32::MAX);
            let context = SolverCheckContext {
                depth: 0,
                refinement_id: refinement_step.saturating_add(1),
                refinement_step,
                instances_total: 0,
                solver: SolverProfileMetadata {
                    backend: self.solver.backend(),
                    logic: self.logic.clone(),
                    parameters: self.solver.solver_parameters(),
                    random_seeds: self.solver.random_seeds(),
                },
            };
            self.profiler
                .as_mut()
                .expect("check measurement requires an enabled profiler")
                .record_solver_check(context, measurement);
        }

        CheckSatResult {
            result: outcome.result,
            command_index,
            model: None, // Can extend later to capture models
        }
    }

    /// Handle a check-sat-assuming command
    fn handle_check_sat_assuming(
        &mut self,
        command_index: usize,
        literals: &[(smt2parser::concrete::Symbol, bool)],
    ) -> anyhow::Result<CheckSatResult> {
        use smt2parser::concrete::{Identifier, QualIdentifier};

        // Convert assumptions to terms and assert them temporarily
        self.solver.push();
        self.assertion_scope_stack.push(self.active_assertion_count);

        for (symbol, polarity) in literals {
            let qual_id = QualIdentifier::Simple {
                identifier: Identifier::Simple {
                    symbol: symbol.clone(),
                },
            };
            let term = Term::QualIdentifier(qual_id);

            if *polarity {
                self.solver.assert_term(&term)?;
            } else {
                self.solver.assert_not_term(&term)?;
            }
            self.active_assertion_count += 1;
        }

        let result = self.run_check_sat_command(command_index);
        self.solver.pop(1);
        self.active_assertion_count = self.assertion_scope_stack.pop().unwrap_or_default();
        Ok(result)
    }

    /// Get all check-sat results
    pub fn get_results(&self) -> &[CheckSatResult] {
        &self.check_sat_results
    }

    /// Get solver statistics
    pub fn get_statistics(&self) -> &SolverStatistics {
        self.solver_statistics()
    }

    pub fn profiling(&self) -> ProfilingRunRecord {
        self.profiler
            .as_ref()
            .map(Profiler::snapshot)
            .unwrap_or_default()
    }

    fn solver_statistics(&self) -> &SolverStatistics {
        self.solver.statistics_ref()
    }
}

/// A failed refinement retains observations collected before the failure.
#[derive(Debug, thiserror::Error)]
#[error("{source}")]
pub struct RefinementFailure {
    #[source]
    pub source: anyhow::Error,
    pub result: Box<ProofLoopResult>,
}

/// External limits for one SMT-LIB refinement run. None leaves that limit open.
#[derive(Clone, Copy, Default)]
pub struct RefinementLimits {
    pub max_refinements: Option<u32>,
    pub wall_timeout: Option<std::time::Duration>,
}

/// Orchestrates strategy setup and refinement around a
/// [`SmtlibRefinementSession`]. This is separate from direct command-stream
/// execution because its SAT results feed Yardbird's refinement loop.
pub struct SmtlibRefinementRunner;

impl SmtlibRefinementRunner {
    fn annotate_abstract_instantiation_core_membership(result: &mut ProofLoopResult) {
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

    fn build_unsat_event(
        event_index: u32,
        command_index: u32,
        smt_problem: &SmtlibRefinementSession,
        previous_instantiation_count: u64,
        previous_stats: Option<&SolverStatistics>,
        track_instantiations: bool,
    ) -> UnsatEventRecord {
        let solver_statistics = smt_problem.get_solver_statistics();
        let total_instantiations_added = smt_problem.get_number_instantiations_added();
        let instantiations_since_last_unsat =
            total_instantiations_added.saturating_sub(previous_instantiation_count);
        let solver_stats_snapshot = solver_statistics.to_json_value();
        let solver_stats_delta = previous_stats
            .map(|previous| solver_statistics.delta_since(previous))
            .unwrap_or_else(|| solver_statistics.delta_since(&SolverStatistics::new()));
        let core_size = if track_instantiations {
            smt_problem.get_unsat_core().map(|core| core.len() as u32)
        } else {
            None
        };

        UnsatEventRecord {
            event_index,
            bmc_depth: None,
            global_refinement_step: None,
            check_sat_index: Some(command_index),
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
        }
    }

    /// Execute with abstract/concrete strategy (refinement loop)
    /// This is the strategy-based solving mode with refinement
    #[allow(clippy::borrowed_box)]
    pub fn execute<S>(
        problem: &SMTLIBProblem,
        mut strategy: Box<dyn ProofStrategy<'_, S>>,
        solver_backend: SolverBackend,
        limits: RefinementLimits,
        track_instantiations: bool,
        mut profiler: Option<Profiler>,
        solver_capture: Option<SolverCapture>,
    ) -> anyhow::Result<(ProofLoopResult, Option<SMTLIBProblem>)> {
        use log::info;
        let run_start = std::time::Instant::now();
        let max_refinements = limits
            .max_refinements
            .or_else(|| strategy.refinement_limit())
            .unwrap_or(u32::MAX);
        let mut progress = crate::driver::RunProgress {
            termination_reason: "refinement_limit".into(),
            error: None,
            elapsed_wall_secs: 0.0,
            timing: None,
            timing_at_timeout: None,
            target_depth: 1,
            deepest_completed_depth: None,
            depth_completions: Vec::new(),
            solver_instance_counts: None,
            total_instantiations_added: None,
            current_depth: Some(0),
            current_refinement_step: None,
            last_completed_action: None,
        };
        macro_rules! checkpoint {
            ($label:lifetime, $action:expr) => {
                progress.last_completed_action = Some($action.into());
                if limits
                    .wall_timeout
                    .is_some_and(|limit| run_start.elapsed() >= limit)
                {
                    progress.termination_reason = "timeout".into();
                    break $label;
                }
            };
        }

        // 1. Abstract if needed
        let theory = strategy.get_theory_support();
        if let Some(seeder) = strategy.instance_seeder() {
            seeder.configure_smtlib(problem, theory.requires_abstraction());
        }
        let (working_problem, array_types) = if theory.requires_abstraction() {
            info!("Abstracting array theory");
            let (abs_problem, types) = problem.abstract_array_theory_with_preprocessing(
                strategy.preprocess_exact_read_after_write(),
            );
            info!("Discovered array types: {:?}", types);
            (abs_problem, types)
        } else if theory.requires_array_information() {
            let (_, types) = problem.abstract_array_theory();
            info!("Discovered concrete array types: {:?}", types);
            (problem.clone(), types)
        } else {
            (problem.clone(), vec![])
        };

        // Store the abstracted problem for potential output
        let abstracted_problem = if strategy.get_theory_support().requires_abstraction() {
            Some(working_problem.clone())
        } else {
            None
        };

        info!(
            "Starting refinement loop with max {} iterations",
            max_refinements
        );

        // 2. Create wrapper with array types for correct logic string
        let mut smt_problem = SmtlibRefinementSession::new_with_array_types(
            &working_problem,
            &strategy,
            solver_backend,
            track_instantiations,
            //instantiation_strategy,
            array_types,
            solver_capture,
        )?;
        if profiler.is_some() {
            smt_problem.enable_check_profiling();
        }

        // 3. Refinement loop (similar to Driver::check_strategy but no depths)
        let mut found_proof = false;
        let mut counterexample = false;
        let mut total_refinement_steps = 0;
        let mut concrete_validation_checks = 0_u64;
        let mut concrete_validation_statistics = SolverStatistics::new();
        let mut unsat_events = Vec::new();
        let mut last_unsat_instantiation_count = 0;
        let mut last_unsat_stats: Option<SolverStatistics> = None;

        let mut concrete_rejected = false;
        let loop_outcome = (|| -> anyhow::Result<()> {
            'refinement: for refinement_step in 0..max_refinements {
                checkpoint!('refinement, "setup");
                progress.current_refinement_step = Some(refinement_step);
                info!("Refinement iteration {}", refinement_step + 1);
                total_refinement_steps += 1;

                if refinement_step == 0 {
                    strategy.seed_instances(&mut smt_problem)?;
                    checkpoint!('refinement, "eager_instantiation");
                }
                let mut state = strategy.setup(&smt_problem, 0)?;
                checkpoint!('refinement, "strategy_setup");

                let check_result = smt_problem.check_current_query();
                if let Some(profiler) = &mut profiler {
                    let measurement = smt_problem
                        .take_last_solver_check_profile()
                        .expect("solver profiling should produce one measurement per check");
                    debug_assert_eq!(measurement.result, check_result);
                    let instances_total = smt_problem.get_number_instantiations_added();
                    profiler.record_solver_check(
                        SolverCheckContext {
                            depth: 0,
                            refinement_id: total_refinement_steps,
                            refinement_step,
                            instances_total,
                            solver: smt_problem.solver_profile_metadata(),
                        },
                        measurement,
                    );
                }

                checkpoint!('refinement, "check");
                let mut action = match check_result {
                    SolverCheckResult::Unsat => {
                        info!("  Result: UNSAT");
                        unsat_events.push(Self::build_unsat_event(
                            unsat_events.len() as u32,
                            refinement_step,
                            &smt_problem,
                            last_unsat_instantiation_count,
                            last_unsat_stats.as_ref(),
                            track_instantiations,
                        ));
                        last_unsat_instantiation_count =
                            smt_problem.get_number_instantiations_added();
                        last_unsat_stats = Some(smt_problem.get_solver_statistics());
                        strategy.unsat(&mut state, &smt_problem)?
                    }
                    SolverCheckResult::Sat => {
                        info!("  Result: SAT");
                        strategy.sat(&mut state, &smt_problem, refinement_step)?
                    }
                    SolverCheckResult::Unknown => {
                        info!(
                            "  Result: UNKNOWN - {}",
                            smt_problem
                                .get_reason_unknown()
                                .unwrap_or_else(|| "no reason given".to_string())
                        );
                        strategy.unknown(&mut state, &smt_problem)?
                    }
                };

                checkpoint!('refinement, "strategy_action");
                while matches!(action, ProofAction::Continue)
                    && !strategy.has_pending_refinement(&state)
                {
                    checkpoint!('refinement, "refinement_search");
                    if !strategy.allows_concrete_validation() || concrete_rejected {
                        action = strategy.sat(&mut state, &smt_problem, refinement_step)?;
                        checkpoint!('refinement, "strategy_action");
                        continue;
                    }
                    info!("  Yardbird found no refinement; checking the concrete array theory");
                    let concrete_strategy: Box<
                        dyn ProofStrategy<'_, crate::strategies::RefinementState>,
                    > = Box::new(crate::strategies::ConcreteArrayZ3::new(false));
                    let (_, concrete_array_types) = problem.abstract_array_theory();
                    let mut concrete_problem = SmtlibRefinementSession::new_with_array_types(
                        problem,
                        &concrete_strategy,
                        SolverBackend::Z3,
                        false,
                        concrete_array_types,
                        None,
                    )?;
                    let concrete_result = concrete_problem.check_current_query();
                    concrete_validation_checks += 1;
                    accumulate_solver_statistics(
                        &mut concrete_validation_statistics,
                        &concrete_problem.get_solver_statistics(),
                    );

                    checkpoint!('refinement, "concrete_validation");
                    match concrete_result {
                        SolverCheckResult::Sat => {
                            info!("  Concrete validation: SAT");
                            counterexample = true;
                            progress.termination_reason = "counterexample".into();
                            break 'refinement;
                        }
                        SolverCheckResult::Unsat => {
                            concrete_rejected = true;
                            info!("  Concrete validation: UNSAT; expanding Yardbird's e-graph");
                            action = strategy.sat(&mut state, &smt_problem, refinement_step)?;
                        }
                        SolverCheckResult::Unknown => {
                            return Err(anyhow::anyhow!(
                                "concrete validation returned unknown: {}",
                                concrete_problem
                                    .get_reason_unknown()
                                    .unwrap_or_else(|| "no reason given".to_string())
                            ));
                        }
                    }
                }

                checkpoint!('refinement, "refinement_search");
                match action {
                    ProofAction::Continue => {
                        info!("  Action: Continue refinement");
                        let solver_assertions_before =
                            smt_problem.get_number_instantiation_assertions_added();
                        strategy.finish(state, &mut smt_problem)?;
                        let solver_assertions_after =
                            smt_problem.get_number_instantiation_assertions_added();
                        if !refinement_made_progress(
                            solver_assertions_before,
                            0,
                            solver_assertions_after,
                            0,
                        ) {
                            anyhow::bail!(
                            "refinement requested another SMTLIB solve without installing a new instantiation"
                        );
                        }
                    }
                    ProofAction::FoundProof => {
                        info!("  Action: Found proof!");
                        found_proof = true;
                        progress.termination_reason = "proof".into();
                        progress.record_depth_completion(
                            0,
                            run_start.elapsed(),
                            smt_problem.get_number_instantiations_added(),
                        );
                        strategy.finish(state, &mut smt_problem)?;
                        break;
                    }
                    ProofAction::NextDepth => {
                        progress.termination_reason = "unsat".into();
                        progress.record_depth_completion(
                            0,
                            run_start.elapsed(),
                            smt_problem.get_number_instantiations_added(),
                        );
                        // For SMTLIB (no depths), treat this as completion
                        info!("  Action: Refinement complete");
                        strategy.finish(state, &mut smt_problem)?;
                        break;
                    }
                    ProofAction::FoundCounterexample => {
                        info!("  Action: Found counterexample");
                        counterexample = true;
                        progress.termination_reason = "counterexample".into();
                        strategy.finish(state, &mut smt_problem)?;
                        break;
                    }
                }
            }

            Ok(())
        })();
        if let Err(error) = &loop_outcome {
            progress.termination_reason = if matches!(
                error.downcast_ref::<crate::driver::Error>(),
                Some(crate::driver::Error::SolverUnknown(_))
            ) {
                "solver_unknown"
            } else {
                "error"
            }
            .into();
            progress.error = Some(error.to_string());
        }

        progress.total_instantiations_added = Some(smt_problem.get_number_instantiations_added());

        // 4. Build result
        info!(
            "Refinement complete. Total instantiations: {}",
            smt_problem.get_number_instantiations_added()
        );

        // Build unsat core info if tracking is enabled and we didn't find a counterexample
        // (meaning we either found a proof or completed refinement without SAT)
        info!("Collecting unsat core metadata");
        let unsat_core = if track_instantiations && !counterexample {
            smt_problem.get_unsat_core().map(|core_labels| {
                use std::collections::HashSet;
                let core_set: HashSet<_> = core_labels.iter().collect();
                let core_instantiations = smt_problem
                    .get_tracked_labels()
                    .iter()
                    .filter(|record| core_set.contains(&record.label))
                    .map(|record| crate::driver::CoreInstantiation {
                        label: record.label.clone(),
                        term: record.term.clone(),
                        abstract_instantiation_id: record.abstract_instantiation_id.clone(),
                        frame: record.frame,
                        substitution: record.substitution.clone(),
                    })
                    .collect::<Vec<_>>();
                crate::driver::UnsatCoreInfo {
                    core_size: core_instantiations.len(),
                    core_instantiations,
                }
            })
        } else {
            None
        };

        info!("Collecting indexed instantiation records");
        let core_set: std::collections::HashSet<String> = smt_problem
            .get_unsat_core()
            .unwrap_or_default()
            .into_iter()
            .collect();
        let indexed_instantiations = smt_problem
            .get_tracked_labels()
            .iter()
            .cloned()
            .map(|record| crate::training::IndexedInstantiationRecord {
                in_unsat_core: core_set.contains(&record.label),
                ..record
            })
            .collect();
        let (decision_data, mut abstract_instantiations) = strategy.take_logging_artifacts();
        abstract_instantiations.extend(strategy.take_eager_artifacts());
        let profiling_records = strategy.take_profiling_records();

        info!("Building final SMTLIB result");
        let mut solver_statistics = smt_problem.get_solver_statistics();
        strategy.add_statistics(&mut solver_statistics);
        let mut result = ProofLoopResult {
            model: None, // No VMT model in SMTLIB mode
            used_instances: smt_problem.get_instantiations(),
            total_instantiations_added: smt_problem.get_number_instantiations_added(),
            total_refinement_steps,
            solver_statistics,
            counterexample,
            found_proof,
            unsat_core,
            decision_data,
            abstract_instantiations,
            indexed_instantiations,
            unsat_events,
            auxiliary_records: vec![],
            run_progress: Some({
                progress.elapsed_wall_secs = run_start.elapsed().as_secs_f64();
                progress
            }),
            profiling: ProfilingRunRecord::default(),
        };
        record_solver_phase_statistics(
            &mut result.solver_statistics,
            concrete_validation_checks,
            &concrete_validation_statistics,
        );
        if let Some(mut profiler) = profiler {
            profiler.set_quantifier_provenance(strategy.quantifier_provenance());
            profiler.extend_cost_records(profiling_records);
            result.profiling = profiler.finish();
        }
        Self::annotate_abstract_instantiation_core_membership(&mut result);
        info!("Final SMTLIB result is ready");

        match loop_outcome {
            Ok(()) => Ok((result, abstracted_problem)),
            Err(source) => Err(RefinementFailure {
                source,
                result: Box::new(result),
            }
            .into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    #[test]
    fn exact_read_after_write_preprocessing_is_opt_in() {
        let input = br#"
            (set-logic QF_AUFLIA)
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (declare-const v Int)
            (assert (= (select (store a i v) i) v))
            (check-sat)
        "#;
        let commands = CommandStream::new(Cursor::new(input), SyntaxBuilder, None)
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        let problem = SMTLIBProblem::from_commands(commands).unwrap();

        let (default_abstracted, _) = problem.abstract_array_theory();
        assert!(default_abstracted
            .as_smt2_string()
            .contains("(Read_Int_Int (Write_Int_Int"));

        let (abstracted, types) = problem.abstract_array_theory_with_preprocessing(true);
        let output = abstracted.as_smt2_string();

        assert_eq!(types, vec![("Int".to_string(), "Int".to_string())]);
        assert!(output.contains("(assert (= v v))"));
        assert!(!output.contains("(Read_Int_Int (Write_Int_Int"));
    }
}
