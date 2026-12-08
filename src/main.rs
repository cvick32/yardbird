use clap::{parser::ValueSource, CommandFactory, FromArgMatches};
use log::info;
use std::{fs::File, io::Write, path::Path, time::Duration};
use yardbird::audit::AuditConfig;
use yardbird::profiling::ProfilingRunRecord;
use yardbird::smtlib_problem::{SMTLIBProblem, SmtlibCommandExecutor, SmtlibRefinementRunner};
use yardbird::solver::SolverCapture;
use yardbird::strategies::{Interpolating, ProofStrategy, RefinementState, Repl};
use yardbird::training::{reset_training_database, TrainingSession};
use yardbird::{
    audit, logger, model_from_options, CostFunction, Driver, Strategy, Theory, YardbirdCommand,
    YardbirdOptions,
};

fn resolve_cli_options(matches: &clap::ArgMatches) -> anyhow::Result<YardbirdOptions> {
    use yardbird::policy::NamedPolicy::{CountermodelGuided, SourceTuples};
    let options = YardbirdOptions::from_arg_matches(matches)?;
    // Garden's saved options include ranker defaults even for fixed presets.
    // Only an explicit CLI flag constitutes an override here.
    if matches.value_source("instantiation_ranker") == Some(ValueSource::CommandLine) {
        anyhow::ensure!(
            matches!(options.policy, None | Some(CountermodelGuided | SourceTuples)),
            "--instantiation-ranker can be set with --policy countermodel-guided or source-tuples, or without a named policy"
        );
    }
    options.resolve()
}

fn main() -> anyhow::Result<()> {
    dotenvy::dotenv().ok();
    let options = resolve_cli_options(&YardbirdOptions::command().get_matches())?;
    logger::init_logger(if options.verbose {
        log::Level::Trace
    } else {
        log::Level::Info
    });

    match &options.command {
        Some(YardbirdCommand::Audit {
            input,
            depth,
            timeout_seconds,
            jobs,
        }) => {
            let report = audit::run(AuditConfig {
                input: input.clone(),
                depth: *depth,
                timeout: Duration::from_secs(*timeout_seconds),
                jobs: *jobs,
            })?;
            report.write_tsv(std::io::stdout().lock())?;
            return Ok(());
        }
        Some(YardbirdCommand::InternalAuditParse { input }) => {
            audit::parse_only(input)?;
            return Ok(());
        }
        None => {}
    }

    options.agent.validate(&options)?;
    options.one_shot.validate(&options)?;

    options.validate_prefer_axioms_options()?;
    options.decision_model.validate(&options)?;
    options.llm.validate(&options)?;
    options.random.validate(&options)?;
    options.validate_guided_fallback()?;
    options.validate_countermodel_trace_options()?;
    options.validate_ranker_options()?;
    options.validate_guarded_read_updates()?;
    options.validate_theory_selection()?;
    options.validate_eager_options()?;
    options.validate_solver_backend_available()?;

    info!("Z3 version: {}", z3::full_version());

    if options.train_reset {
        reset_training_database(options.database_url.as_deref())?;
        info!("Training database reset complete");
        return Ok(());
    }
    // Auto-detect mode based on file extension
    let filename = options.require_filename()?;
    let path = Path::new(filename);
    let extension = path.extension().and_then(|s| s.to_str());

    match extension {
        Some("smt2") => {
            // SMTLIB mode
            run_smtlib_mode(&options)?;
        }
        Some("vmt") => {
            // VMT mode (default)
            run_vmt_mode(&options)?;
        }
        _ => {
            panic!("Extension not supported: {:?}", extension)
        }
    }

    Ok(())
}

fn run_smtlib_mode(options: &YardbirdOptions) -> anyhow::Result<()> {
    info!("Running in SMTLIB mode with {} solver", options.solver);
    options.validate_smtlib_mode()?;

    // Parse SMTLIB problem
    let problem = SMTLIBProblem::from_path(options.require_filename()?)
        .map_err(|e| anyhow::anyhow!("Failed to parse SMTLIB file: {:?}", e))?;

    info!(
        "Parsed SMTLIB problem: {} check-sat commands, incremental: {}",
        problem.num_check_sats(),
        problem.is_incremental()
    );

    if options.print_file {
        let mut output = File::create("original.smt2").unwrap();
        let _ = output.write(problem.as_smt2_string().as_bytes());
        info!("Wrote preprocessed SMT2 to original.smt2");
    }

    // Detect if we should use strategy mode
    let use_strategy = should_use_strategy_mode(options);

    if use_strategy {
        options.validate_solver_backend_for_strategy_mode()?;
        info!(
            "Using strategy-based solving: strategy={}, cost-function={}",
            options.strategy, options.cost_function
        );
        run_smtlib_with_strategy(&problem, options)?;
    } else {
        info!("Using simple mode (no refinement)");
        run_smtlib_simple(&problem, options)?;
    }

    Ok(())
}

/// Determine if we should use strategy-based solving
fn should_use_strategy_mode(options: &YardbirdOptions) -> bool {
    // Use strategy mode if:
    // 1. Strategy is not Concrete (Abstract strategies need refinement)
    // 2. Cost function is not BmcCost (indicates user wants specific cost function)
    // 3. Eager seeding needs the pre-check strategy hook
    options.eager
        || !matches!(options.strategy, Strategy::Concrete)
        || !matches!(options.cost_function, CostFunction::BmcCost)
}

/// Run SMTLIB with strategy-based refinement
fn run_smtlib_with_strategy(
    problem: &SMTLIBProblem,
    options: &YardbirdOptions,
) -> anyhow::Result<()> {
    let mut training_session = TrainingSession::from_options(options)?;
    let strategy = build_smtlib_strategy(options);
    let solver_capture = options.build_solver_capture();
    //let instantiation_strategy = options.build_instantiation_strategy();

    let (result, abstracted_problem) = match SmtlibRefinementRunner::execute(
        problem,
        strategy,
        options.solver,
        yardbird::smtlib_problem::RefinementLimits {
            max_refinements: None,
            wall_timeout: options
                .wall_timeout_secs
                .map(std::time::Duration::from_secs),
        },
        options.track_instantiations,
        options.build_profiler(),
        solver_capture.clone(),
        //instantiation_strategy,
    ) {
        Ok(res) => res,
        Err(err) => {
            if let Some(failure) = err.downcast_ref::<yardbird::smtlib_problem::RefinementFailure>()
            {
                if let Some(session) = training_session.as_mut() {
                    session.complete_result(&failure.result)?;
                }
                finish_solver_capture(solver_capture.as_ref(), &failure.result.profiling)?;
            } else if let Some(session) = training_session.as_mut() {
                session.complete_failure()?;
            }
            return Err(err);
        }
    };

    if let Some(session) = training_session.as_mut() {
        session.complete_result(&result)?;
    }
    finish_solver_capture(solver_capture.as_ref(), &result.profiling)?;

    // Print abstracted output if requested
    if options.print_file {
        if let Some(abs_problem) = abstracted_problem {
            let mut output = File::create("abstracted.smt2")?;
            let _ = output.write(abs_problem.as_smt2_string().as_bytes());
            info!("Wrote abstracted SMT2 to abstracted.smt2");
        }
    }

    print_strategy_results(&result, options)?;
    Ok(())
}

/// Run SMTLIB in simple mode (no refinement)
fn run_smtlib_simple(problem: &SMTLIBProblem, options: &YardbirdOptions) -> anyhow::Result<()> {
    let solver_capture = options.build_solver_capture();
    let mut solver =
        SmtlibCommandExecutor::for_problem(problem, options.solver, solver_capture.clone())?
            .with_profiler(options.build_profiler());
    solver.execute(problem)?;
    let profiling = solver.profiling();
    finish_solver_capture(solver_capture.as_ref(), &profiling)?;

    let results = solver.get_results();
    if options.json_output {
        let json_output = serde_json::json!({
            "mode": "smtlib",
            "solver": options.solver.to_string(),
            "num_check_sats": results.len(),
            "results": results.iter().map(|r| {
                serde_json::json!({
                    "command_index": r.command_index,
                    "result": format!("{:?}", r.result),
                })
            }).collect::<Vec<_>>(),
            "statistics": solver.get_statistics(),
            "profiling": profiling,
        });
        println!("{}", serde_json::to_string(&json_output)?);
    } else {
        info!("SMTLIB Execution Complete!");
        info!("Check-sat results:");
        for (idx, result) in results.iter().enumerate() {
            info!(
                "  Check-sat #{} (command index {}): {:?}",
                idx + 1,
                result.command_index,
                result.result
            );
        }
        info!("Solver statistics: {:#?}", solver.get_statistics());
    }

    Ok(())
}

/// Build a strategy for SMTLIB mode based on options
fn build_smtlib_strategy(
    options: &YardbirdOptions,
) -> Box<dyn ProofStrategy<'static, RefinementState>> {
    let mut run = options.clone();
    run.depth = 0; // SMT-LIB sessions have no temporal unrolling.
    run.build_array_strategy()
}

/// Print results from strategy-based solving
fn print_strategy_results(
    result: &yardbird::ProofLoopResult,
    options: &YardbirdOptions,
) -> anyhow::Result<()> {
    if options.json_output {
        println!("{}", serde_json::to_string(result)?);
    } else {
        info!("Strategy-based solving complete!");
        info!(
            "Total instantiations added: {}",
            result.total_instantiations_added
        );
        info!("Used instances: {}", result.used_instances.len());
        info!("Found proof: {}", result.found_proof);
        info!("Found counterexample: {}", result.counterexample);
        log::debug!("Solver statistics: {:#?}", result.solver_statistics);
    }
    Ok(())
}

/// Convert Garden's process-wide deadline to a monotonic instant once. Startup
/// and VMT parsing consume the same budget as the solver.
fn garden_solver_deadline() -> anyhow::Result<Option<std::time::Instant>> {
    use std::time::{Instant, SystemTime, UNIX_EPOCH};

    let Some(value) = std::env::var_os(yardbird::GARDEN_SOLVER_DEADLINE_ENV) else {
        return Ok(None);
    };
    let millis: u64 = value
        .to_str()
        .ok_or_else(|| anyhow::anyhow!("invalid Garden deadline"))?
        .parse()?;
    let now = Instant::now();
    let remaining =
        Duration::from_millis(millis).saturating_sub(SystemTime::now().duration_since(UNIX_EPOCH)?);
    Ok(Some(now.checked_add(remaining).ok_or_else(|| {
        anyhow::anyhow!("Garden deadline out of range")
    })?))
}

fn run_vmt_mode(options: &YardbirdOptions) -> anyhow::Result<()> {
    options.validate_solver_backend_for_vmt_mode()?;
    if options.one_shot.active() {
        return yardbird::agent_interaction::one_shot::run(options);
    }
    info!("Running in VMT mode with {} solver", options.solver);
    let vmt_model = model_from_options(options);
    let mut training_session = TrainingSession::from_options(options)?;
    let solver_capture = options.build_solver_capture();
    let deadline = garden_solver_deadline()?;

    match options.theory.legacy_theory() {
        None => {
            let recorder = options
                .one_shot
                .export_instantiations
                .as_ref()
                .map(|_| yardbird::agent_interaction::one_shot::Recorder::default());
            let mut proof_plan = options.build_array_proof_plan();
            if let Some(agent) = yardbird::agent_interaction::Agent::from_options(options)? {
                proof_plan.strategy.attach_agent(agent)?;
            }
            let mut driver = Driver::new(
                vmt_model,
                proof_plan.instantiation_strategy,
                proof_plan.solver,
            )
            .with_tracking_options(
                options.dump_solver.clone(),
                options.track_instantiations,
                options.dump_unsat_core.clone(),
            )
            .with_profiler(options.build_profiler())
            .with_wall_timeout(options.wall_timeout_secs.map(Duration::from_secs))
            .with_progress_file(options.progress_file.clone())
            .with_timing_deadline(deadline)
            .with_proved_property_reuse(options.reuse_proved_properties)
            .with_proved_property_instance_limit(options.proved_property_instance_limit)
            .with_split_property_checks(options.split_property_checks)
            .with_solver_capture(solver_capture.clone());
            if matches!(options.strategy, Strategy::Concrete) && options.policy.is_none() {
                driver = driver.with_solver_check_deadline(deadline);
            }
            if options.repl {
                driver.add_extension(Repl);
            }
            if let Some(recorder) = &recorder {
                driver.add_extension(recorder.clone());
            }
            if options.interpolate {
                driver.add_extension(Interpolating);
            }
            if let Some(extension) = proof_plan.conditional_history {
                driver.add_boxed_extension(extension);
            }
            let res = match driver.check_strategy(options.depth, proof_plan.strategy) {
                Ok(res) => res,
                Err(err) => {
                    if let Some(result) = driver.take_failed_result() {
                        if let Err(capture_error) =
                            finish_solver_capture(solver_capture.as_ref(), &result.profiling)
                        {
                            log::warn!("Could not finalize failed run capture: {capture_error}");
                        }
                        if let Some(session) = training_session.as_mut() {
                            session.complete_result(&result)?;
                        }
                        print_file_results(result, options)?;
                    } else if let Some(session) = training_session.as_mut() {
                        session.complete_failure()?;
                    }
                    return Err(err.into());
                }
            };
            if let Some(session) = training_session.as_mut() {
                session.complete_result(&res)?;
            }
            if let Some(recorder) = recorder {
                recorder.save(options, &res)?;
            }
            finish_solver_capture(solver_capture.as_ref(), &res.profiling)?;
            print_file_results(res, options)?;
        }
        Some(Theory::List) => {
            let instantiation_strategy = options.build_instantiation_strategy();
            let mut driver = Driver::new(vmt_model, instantiation_strategy, options.solver)
                .with_tracking_options(
                    options.dump_solver.clone(),
                    options.track_instantiations,
                    options.dump_unsat_core.clone(),
                )
                .with_profiler(options.build_profiler())
                .with_wall_timeout(options.wall_timeout_secs.map(Duration::from_secs))
                .with_progress_file(options.progress_file.clone())
                .with_timing_deadline(deadline)
                .with_proved_property_reuse(options.reuse_proved_properties)
                .with_proved_property_instance_limit(options.proved_property_instance_limit)
                .with_split_property_checks(options.split_property_checks)
                .with_solver_capture(solver_capture.clone());
            if options.repl {
                driver.add_extension(Repl);
            }
            if options.interpolate {
                driver.add_extension(Interpolating);
            }
            let res = match driver.check_strategy(options.depth, options.build_list_strategy()) {
                Ok(res) => res,
                Err(err) => {
                    if let Some(result) = driver.take_failed_result() {
                        if let Err(capture_error) =
                            finish_solver_capture(solver_capture.as_ref(), &result.profiling)
                        {
                            log::warn!("Could not finalize failed run capture: {capture_error}");
                        }
                        if let Some(session) = training_session.as_mut() {
                            session.complete_result(&result)?;
                        }
                        print_file_results(result, options)?;
                    } else if let Some(session) = training_session.as_mut() {
                        session.complete_failure()?;
                    }
                    return Err(err.into());
                }
            };
            if let Some(session) = training_session.as_mut() {
                session.complete_result(&res)?;
            }
            finish_solver_capture(solver_capture.as_ref(), &res.profiling)?;
            print_file_results(res, options)?;
        }
        Some(_) => unreachable!("only legacy theories are dispatched separately"),
    };

    Ok(())
}

fn finish_solver_capture(
    capture: Option<&SolverCapture>,
    profile: &ProfilingRunRecord,
) -> anyhow::Result<()> {
    if let Some(capture) = capture {
        let artifacts = capture.finish(profile)?;
        info!(
            "Wrote solver capture to {}",
            artifacts
                .manifest
                .parent()
                .expect("capture manifest has an output directory")
                .display()
        );
    }
    Ok(())
}

fn print_file_results(
    res: impl Into<yardbird::ProofLoopResult>,
    options: &YardbirdOptions,
) -> anyhow::Result<()> {
    let res = res.into();

    if options.json_output {
        // Output JSON to stdout for garden to parse
        println!("{}", serde_json::to_string(&res)?);
    } else {
        // Normal human-readable output
        if res
            .run_progress
            .as_ref()
            .is_some_and(|p| !matches!(p.termination_reason.as_str(), "depth_limit" | "proof"))
        {
            info!("BMC stopped: {:?}", res.run_progress);
        } else {
            info!("SUCCESSFUL BMC!");
        }
        if let Strategy::Abstract = options.strategy {
            info!(
                "NEEDED INSTANTIATIONS:\n{}",
                res.get_instantiations_string()
            );
            info!("TOTAL NUMBER: {}", res.total_instantiations_added);
        }
        log::debug!("Solver stats: {:#?}", res.solver_statistics);
    }

    if let Some(model) = res.model {
        if options.print_file {
            let mut output = File::create("instantiated.vmt").unwrap();
            let _ = output.write(model.as_vmt_string().as_bytes());
        }
    }

    Ok(())
}

#[cfg(test)]
mod cli_tests {
    use super::*;

    #[test]
    fn only_guided_presets_accept_an_explicit_whole_instance_ranker() {
        for name in ["countermodel-guided", "source-tuples", "german-fast", "llm"] {
            let parse = |flags: &[&str]| {
                let matches = YardbirdOptions::command().try_get_matches_from(
                    ["yardbird", "--policy", name]
                        .into_iter()
                        .chain(flags.iter().copied()),
                )?;
                resolve_cli_options(&matches)
            };
            assert!(parse(&[]).is_ok(), "{name}");
            assert_eq!(
                parse(&["--instantiation-ranker", "seeded-random"]).is_ok(),
                matches!(name, "countermodel-guided" | "source-tuples"),
                "{name}"
            );
            assert!(parse(&["--cost-function", "ast-size"]).is_err(), "{name}");
        }
    }
}
