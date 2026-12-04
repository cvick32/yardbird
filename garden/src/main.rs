use anyhow::anyhow;
use chrono::{DateTime, Utc};
use clap::Parser;
use glob::Pattern;
use serde::Serialize;
use std::{
    collections::HashSet,
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc, Arc,
    },
    thread,
    time::{Duration, Instant},
};
use yardbird::{auxiliary_synthesis::AuxSynthesisConfig, ProofLoopResult, YardbirdOptions};

mod api_usage;
mod config;
use config::BenchmarkConfig;

#[derive(Parser, Debug, Clone)]
#[command(version, about, long_about = None)]
struct GardenOptions {
    #[arg(short, long)]
    pub config: PathBuf,

    #[arg(short, long)]
    pub matrix: Option<String>,

    /// Print the Cargo features Yardbird needs for the selected runs and exit.
    #[arg(long)]
    pub print_yardbird_features: bool,

    pub examples: Option<PathBuf>,

    #[arg(short, long)]
    pub depth: Option<u16>,

    #[arg(short, long)]
    pub timeout: Option<u64>,

    /// Maximum number of benchmarks to run after filtering.
    #[arg(long)]
    pub limit: Option<usize>,

    /// Seed for deterministic benchmark sampling when a limit is set.
    #[arg(long)]
    pub sample_seed: Option<u64>,

    /// Override the proposal seed for random-instantiation matrices (not corpus sampling).
    #[arg(long)]
    pub random_seed: Option<u64>,

    /// Only run VMT benchmarks containing at least one array read and one array write.
    #[arg(long, default_value_t = false)]
    pub require_array_reads_and_writes: bool,

    /// Number of Yardbird subprocesses to run concurrently.
    #[arg(long)]
    pub jobs: Option<usize>,

    #[arg(short, long)]
    pub include: Vec<String>,

    #[arg(long, default_value_t = false)]
    pub run_ic3ia: bool,

    #[arg(short, long)]
    pub skip: Vec<String>,

    #[arg(short, long)]
    pub output: Option<PathBuf>,

    #[arg(short, long)]
    pub pretty: bool,

    #[arg(long)]
    pub strategy: Vec<yardbird::Strategy>,

    #[arg(long)]
    pub retry: Option<usize>,

    #[arg(long)]
    pub cost_function: Option<yardbird::CostFunction>,

    #[arg(long, value_enum, default_value_t = yardbird::EGraphBuilderStrategy::Full)]
    pub egraph_builder: yardbird::EGraphBuilderStrategy,

    #[arg(long, value_enum, default_value_t = yardbird::InstantiationRankerStrategy::PreferSource)]
    pub instantiation_ranker: yardbird::InstantiationRankerStrategy,

    #[arg(long, default_value_t = false)]
    pub preprocess_exact_read_after_write: bool,

    #[arg(long, value_enum, default_value_t = yardbird::SolverBackend::Z3)]
    pub solver: yardbird::SolverBackend,

    #[arg(long, default_value_t = false)]
    pub train: bool,

    #[arg(long)]
    pub ranker_model: Option<String>,

    #[arg(long, default_value_t = false)]
    pub profile: bool,

    /// Capture each Yardbird solver session beneath this directory.
    #[arg(long)]
    pub solver_capture_root: Option<PathBuf>,

    /// New directory for persistent guided-policy JSONL logs.
    #[arg(long)]
    pub guided_log_root: Option<PathBuf>,

    /// Exercise guided request generation without API calls (not an evaluation).
    #[arg(long)]
    pub guided_dry_run: bool,

    #[arg(long, default_value_t = false)]
    pub record_decisions: bool,

    #[arg(long)]
    pub database_url: Option<String>,

    #[arg(long, default_value_t = false)]
    pub track_instantiations: bool,

    #[arg(long)]
    pub training_run_version: Option<String>,
}

#[derive(Debug, Serialize)]
enum BenchmarkResult {
    Success(ProofLoopResult),
    _FoundProof(ProofLoopResult),
    NoProgress(ProofLoopResult),
    Timeout(u128),
    Error(String),
    /// Structured diagnostics from a non-successful Yardbird exit.
    Failed(ProofLoopResult),
}

#[derive(Debug, Serialize)]
struct Benchmark {
    example: String,
    result: Vec<StrategyResult>,
}

#[derive(Debug, Serialize)]
struct BenchmarkSuite<'a> {
    metadata: &'a SuiteMetadata,
    benchmarks: &'a [Benchmark],
}

#[derive(Debug, Serialize)]
struct SuiteMetadata {
    timestamp: DateTime<Utc>,
    git_commit: Option<String>,
    config_name: Option<String>,
    total_benchmarks: usize,
    planned_runs: Vec<String>,
    examples: Vec<String>,
    yardbird_version: String,
}

#[derive(Debug, Serialize)]
struct StrategyResult {
    #[serde(skip_serializing_if = "Option::is_none")]
    options_json: Option<serde_json::Value>,
    theory: String,
    api_usage: api_usage::ApiUsage,
    run_name: String,
    no_guided_fallback: bool,
    decision_model: yardbird::policy::decision_model::DecisionModelOptions,
    llm: yardbird::policy::llm::LlmOptions,
    random: yardbird::policy::random::RandomOptions,
    #[serde(
        with = "config::optional_value_enum",
        skip_serializing_if = "Option::is_none"
    )]
    policy: Option<yardbird::policy::NamedPolicy>,
    #[serde(
        with = "config::optional_value_enum",
        skip_serializing_if = "Option::is_none"
    )]
    guidance_schedule: Option<yardbird::policy::effort::GuidanceSchedule>,
    #[serde(skip_serializing_if = "Option::is_none")]
    guidance_work: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    source_tuple_work: Option<usize>,
    #[serde(
        with = "config::optional_value_enum",
        skip_serializing_if = "Option::is_none"
    )]
    guidance_transition_order: Option<yardbird::policy::effort::GuidanceTransitionOrder>,
    #[serde(
        with = "config::optional_value_enum",
        skip_serializing_if = "Option::is_none"
    )]
    guidance_action_requirements: Option<yardbird::policy::effort::ActionRequirementGuidance>,
    prefer_axioms: bool,
    solver: yardbird::SolverBackend,
    strategy: yardbird::Strategy,
    cost_function: yardbird::CostFunction,
    egraph_builder: yardbird::EGraphBuilderStrategy,
    instantiation_ranker: yardbird::InstantiationRankerStrategy,
    candidate_winners_per_group: usize,
    property_check_mode: yardbird::solver::PropertyCheckMode,
    instantiation_strategy: yardbird::InstantiationStrategyType,
    preprocess_exact_read_after_write: bool,
    abstract_recurrent_products: bool,
    guarded_read_updates: bool,
    auxiliary_synthesis: AuxSynthesisConfig,
    result: BenchmarkResult,
    #[serde(skip_serializing_if = "Option::is_none")]
    run_progress: Option<yardbird::RunProgress>,
    run_time: u128,
    depth: u16,
    record_decisions: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    solver_capture_dir: Option<PathBuf>,
}

fn default_training_run_version() -> String {
    format!(
        "garden-training-{}-pid{}",
        Utc::now().format("%Y%m%d_%H%M%S"),
        std::process::id()
    )
}

fn effective_training_run_version(options: &GardenOptions) -> Option<String> {
    if !options.train {
        return None;
    }

    Some(
        options
            .training_run_version
            .clone()
            .unwrap_or_else(default_training_run_version),
    )
}

fn read_pipe_in_background<R>(mut pipe: R) -> thread::JoinHandle<String>
where
    R: Read + Send + 'static,
{
    thread::spawn(move || {
        let mut output = String::new();
        let _ = pipe.read_to_string(&mut output);
        output
    })
}

fn collect_reader(reader: &mut Option<thread::JoinHandle<String>>) -> String {
    reader
        .take()
        .and_then(|reader| reader.join().ok())
        .unwrap_or_default()
}

fn parse_yardbird_output(success: bool, stdout: &str, stderr: &str) -> BenchmarkResult {
    if let Ok(result) = serde_json::from_str::<ProofLoopResult>(stdout.trim()) {
        let reason = result
            .run_progress
            .as_ref()
            .map(|p| p.termination_reason.as_str());
        if reason == Some("no_progress") {
            return BenchmarkResult::NoProgress(result);
        }
        if !success
            || reason.is_some_and(|r| !matches!(r, "depth_limit" | "proof"))
            || result.counterexample
        {
            return BenchmarkResult::Failed(result);
        }
        return if result.found_proof {
            BenchmarkResult::_FoundProof(result)
        } else {
            BenchmarkResult::Success(result)
        };
    }
    // Older binaries and failures before the solver starts may have no JSON.
    if !success && stderr.contains("No progress") {
        BenchmarkResult::NoProgress(ProofLoopResult::default())
    } else {
        BenchmarkResult::Error(format!("Yardbird produced no valid result (success={success})\nOutput: {stdout}\nStderr: {stderr}"))
    }
}

#[derive(Debug, Serialize)]
struct SubprocessOutcome {
    #[serde(skip_serializing_if = "Option::is_none")]
    options_json: Option<serde_json::Value>,
    result: BenchmarkResult,
    #[serde(skip_serializing_if = "Option::is_none")]
    run_progress: Option<yardbird::RunProgress>,
}

impl From<BenchmarkResult> for SubprocessOutcome {
    fn from(result: BenchmarkResult) -> Self {
        let run_progress = match &result {
            BenchmarkResult::Success(result)
            | BenchmarkResult::_FoundProof(result)
            | BenchmarkResult::NoProgress(result)
            | BenchmarkResult::Failed(result) => result.run_progress.clone(),
            _ => None,
        };
        Self {
            options_json: None,
            result,
            run_progress,
        }
    }
}

fn read_progress_checkpoint(path: Option<&Path>) -> Option<yardbird::RunProgress> {
    let path = path?;
    match fs::read(path) {
        Ok(contents) => match serde_json::from_slice(&contents) {
            Ok(progress) => Some(progress),
            Err(error) => {
                eprintln!(
                    "Could not read progress checkpoint {}: {error}",
                    path.display()
                );
                None
            }
        },
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => {
            eprintln!(
                "Could not read progress checkpoint {}: {error}",
                path.display()
            );
            None
        }
    }
}

/// Write `options` (with this attempt's fresh progress file baked in) as
/// JSON for yardbird's `--options-json` to load. `YardbirdOptions` is the
/// single source of truth for its own fields; garden passes the whole
/// struct through rather than reconstructing each flag as an argument.
fn write_options_json(
    options: &YardbirdOptions,
    progress_path: &Path,
    directory: &Path,
) -> std::io::Result<(PathBuf, serde_json::Value)> {
    let mut options = options.clone();
    options.progress_file = Some(progress_path.to_path_buf());
    let path = directory.join("options.json");
    let mut payload = serde_json::to_value(&options)?;
    fs::write(&path, serde_json::to_vec(&payload)?)?;
    // Benchmark results may be shared. Only the private launch file needs the database URL.
    if options.database_url.is_some() {
        payload["database_url"] = serde_json::Value::String("[redacted]".into());
    }
    Ok((path, payload))
}

fn run_yardbird_subprocess(options: &YardbirdOptions, timeout: Duration) -> SubprocessOutcome {
    // Get the path to the yardbird binary (in target/release/)
    let yardbird_bin = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().map(|p| p.to_path_buf()))
        .map(|mut p| {
            p.push("yardbird");
            p
        })
        .expect("Failed to find yardbird binary path");

    assert!(
        options.filename.is_some(),
        "garden only spawns yardbird with a filename"
    );

    // A fresh directory per attempt prevents stale progress leaking across retries.
    let directory = match tempfile::tempdir() {
        Ok(directory) => directory,
        Err(error) => {
            return BenchmarkResult::Error(format!("Cannot create progress directory: {error}"))
                .into()
        }
    };
    let progress_path = directory.path().join("progress.json");
    let (options_path, options_json) =
        match write_options_json(options, &progress_path, directory.path()) {
            Ok(path) => path,
            Err(error) => {
                return BenchmarkResult::Error(format!("Cannot write options JSON: {error}")).into()
            }
        };
    let mut command = Command::new(&yardbird_bin);
    command.arg("--options-json").arg(&options_path);
    let timed_concrete = matches!(options.strategy, yardbird::Strategy::Concrete)
        && options.policy.is_none()
        && options
            .filename
            .as_deref()
            .is_some_and(|name| name.ends_with(".vmt"));
    let mut outcome =
        run_command_with_timeout(&mut command, timeout, Some(&progress_path), timed_concrete);
    outcome.options_json = Some(options_json);
    outcome
}

fn run_command_with_timeout(
    command: &mut Command,
    timeout: Duration,
    progress_path: Option<&Path>,
    timed_concrete: bool,
) -> SubprocessOutcome {
    // Grace is for the solver to unwind and Yardbird to persist statistics. The solver
    // and the reported Timeout both use the original benchmark deadline.
    let start = Instant::now();
    let deadline_ms = u128::try_from(Utc::now().timestamp_millis()).unwrap() + timeout.as_millis();
    command.env(
        yardbird::GARDEN_SOLVER_DEADLINE_ENV,
        deadline_ms.to_string(),
    );
    let grace = if timed_concrete {
        Duration::from_secs(3)
    } else {
        Duration::ZERO
    };
    let mut draining = false;
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Failed to spawn yardbird subprocess");

    let mut stdout_reader = child.stdout.take().map(read_pipe_in_background);
    let mut stderr_reader = child.stderr.take().map(read_pipe_in_background);
    let pid = child.id();

    // Poll the subprocess until it completes or times out
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                // Process completed, collect output that was drained while it ran.
                let stdout = collect_reader(&mut stdout_reader);
                let stderr = collect_reader(&mut stderr_reader);

                let mut outcome: SubprocessOutcome =
                    parse_yardbird_output(status.success(), &stdout, &stderr).into();
                if outcome.run_progress.is_none() {
                    outcome.run_progress =
                        read_progress_checkpoint(progress_path).map(|mut progress| {
                            // A checkpoint alone is never evidence of a successful exit.
                            progress.termination_reason = "process_exit".into();
                            progress.elapsed_wall_secs = start.elapsed().as_secs_f64();
                            progress
                        });
                }
                if draining
                    || (timed_concrete
                        && outcome
                            .run_progress
                            .as_ref()
                            .is_some_and(|progress| progress.termination_reason == "timeout"))
                {
                    outcome.result = BenchmarkResult::Timeout(timeout.as_millis());
                    if let Some(progress) = &mut outcome.run_progress {
                        progress.close_at_timeout();
                        progress.termination_reason = "timeout".into();
                    }
                }
                return outcome;
            }
            Ok(None) => {
                // Process still running, check timeout
                draining = start.elapsed() >= timeout;
                if start.elapsed() >= timeout.saturating_add(grace) {
                    eprintln!("Timeout reached for PID {pid}, killing process");
                    let _ = child.kill();
                    let _ = child.wait();
                    let stdout = collect_reader(&mut stdout_reader);
                    let _ = collect_reader(&mut stderr_reader);
                    let run_progress = serde_json::from_str::<ProofLoopResult>(stdout.trim())
                        .ok()
                        .and_then(|result| result.run_progress)
                        .or_else(|| read_progress_checkpoint(progress_path))
                        .map(|mut progress| {
                            progress.close_at_timeout();
                            progress.termination_reason = "timeout".into();
                            progress.elapsed_wall_secs = start.elapsed().as_secs_f64();
                            progress
                        });
                    return SubprocessOutcome {
                        options_json: None,
                        result: BenchmarkResult::Timeout(timeout.as_millis()),
                        run_progress,
                    };
                }
                // Sleep briefly before checking again
                thread::sleep(Duration::from_millis(100));
            }
            Err(e) => {
                return BenchmarkResult::Error(format!("Failed to wait on subprocess: {e}")).into();
            }
        }
    }
}

fn run_single(
    options: YardbirdOptions,
    retry: usize,
    timeout: u64,
) -> anyhow::Result<StrategyResult> {
    let guidance = options.resolve_guidance()?;
    options.validate_ranker_options()?;
    options.validate_guarded_read_updates()?;
    let auxiliary_synthesis = options.build_aux_synthesis_config();

    let mut options_json = None;
    let mut status_code = None;
    let mut run_time = Duration::default();
    let mut run_progress = None;
    // Captures are immutable, so a captured run cannot reuse its output on retry.
    let retry = if matches!(options.strategy, yardbird::Strategy::Concrete)
        || options.solver_capture_dir.is_some()
        || is_guided(options.policy)
    {
        1
    } else {
        retry
    };

    for attempt in 0..retry {
        let now = Instant::now();
        let filename = options
            .filename
            .as_deref()
            .expect("run_single requires a filename")
            .to_string();

        // Run yardbird in subprocess with timeout
        let outcome = run_yardbird_subprocess(&options, Duration::from_secs(timeout));
        options_json = outcome.options_json;
        run_progress = outcome.run_progress;
        status_code = Some(outcome.result);

        run_time = now.elapsed();
        if attempt + 1 == retry {
            break;
        }
        // TODO: this is really a hack to try and mitigate z3 model randomness
        if let Some(BenchmarkResult::Timeout(_)) = status_code {
            println!("  retrying: {filename}");
            continue;
        } else if let Some(BenchmarkResult::Error(_) | BenchmarkResult::Failed(_)) = status_code {
            println!("  retrying error: {filename}");
            continue;
        } else if let Some(BenchmarkResult::NoProgress(_)) = status_code {
            println!("  retrying no progress: {filename}");
            continue;
        } else {
            break;
        }
    }

    match status_code {
        Some(result) => {
            let log = match options.policy {
                Some(p) if p.uses_llm() => options.llm.llm_log.as_deref(),
                Some(
                    yardbird::policy::NamedPolicy::OneShot
                    | yardbird::policy::NamedPolicy::ConditionalBinding,
                ) => options.decision_model.jev_log.as_deref(),
                // Local random proposal logs are retained in `random`, but cannot
                // imply API charges, even if the process dies before writing them.
                _ => None,
            };
            // No SAT checks means discovery could not have made an API call.
            // Such runs legitimately never create the lazily opened JSONL log.
            let no_calls =
                match &result {
                    BenchmarkResult::Success(proof) | BenchmarkResult::_FoundProof(proof) => {
                        !proof.profiling.solver_checks.is_empty()
                            && proof.profiling.solver_checks.iter().all(|check| {
                                check.result == yardbird::solver::SolverCheckResult::Unsat
                            })
                    }
                    _ => false,
                };
            let accounting_log = if no_calls && log.is_some_and(|p| !p.exists()) {
                None
            } else {
                log
            };
            let mut api_usage = api_usage::summarize(accounting_log);
            api_usage.dry_run |= is_guided(options.policy)
                && (options.decision_model.jev_dry_run || options.llm.llm_dry_run);
            Ok(StrategyResult {
                options_json,
                theory: options.theory.to_string(),
                api_usage,
                run_name: String::new(),
                no_guided_fallback: options.no_guided_fallback,
                decision_model: options.decision_model.clone(),
                llm: options.llm.clone(),
                random: options.random.clone(),
                policy: options.policy,
                prefer_axioms: options.prefer_axioms,
                guidance_work: guidance.map(|g| g.work),
                source_tuple_work: options
                    .policy
                    .map(|policy| policy.source_tuple_work(&options))
                    .filter(|&w| w > 0 || options.source_tuple_work.is_some()),
                guidance_transition_order: guidance.map(|g| g.transition_order),
                guidance_action_requirements: guidance.map(|g| g.action_requirements),
                guidance_schedule: guidance.map(|g| g.schedule),
                solver: options.solver,
                strategy: options.strategy,
                result,
                cost_function: options.cost_function,
                egraph_builder: options.egraph_builder,
                instantiation_ranker: options.instantiation_ranker,
                candidate_winners_per_group: options.candidate_winners_per_group,
                property_check_mode: options.property_check_mode,
                instantiation_strategy: options.instantiation_strategy,
                preprocess_exact_read_after_write: options.preprocess_exact_read_after_write,
                abstract_recurrent_products: options.abstract_recurrent_products,
                guarded_read_updates: options.guarded_read_updates,
                auxiliary_synthesis,
                run_time: run_time.as_millis(),
                run_progress,
                depth: options.depth,
                record_decisions: options.record_decisions || options.train,
                solver_capture_dir: options.solver_capture_dir,
            })
        }
        None => Err(anyhow!("Failed to run")),
    }
}

fn get_git_commit() -> Option<String> {
    std::process::Command::new("git")
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()
        .and_then(|output| {
            if output.status.success() {
                String::from_utf8(output.stdout)
                    .ok()
                    .map(|s| s.trim().to_string())
            } else {
                None
            }
        })
}

fn run_config_based(mut options: GardenOptions, config: BenchmarkConfig) -> anyhow::Result<()> {
    let runs = config.generate_benchmark_runs(options.matrix.as_deref())?;
    if options.print_yardbird_features {
        if runs
            .iter()
            .any(|run| run.solver == yardbird::SolverBackend::Cvc5)
        {
            println!("cvc5-backend");
        }
        return Ok(());
    }
    let training_run_version = effective_training_run_version(&options);

    println!("Running {} benchmark configurations", runs.len());

    let examples_dir = options
        .examples
        .clone()
        .unwrap_or(config.global.examples_dir.clone());

    let include: Vec<_> = if options.include.is_empty() {
        config.global.include_patterns.clone()
    } else {
        options.include.clone()
    }
    .iter()
    .map(|pattern| Pattern::new(pattern))
    .collect::<Result<_, _>>()?;

    let exclude: Vec<_> = if options.skip.is_empty() {
        config.global.exclude_patterns.clone()
    } else {
        options.skip.clone()
    }
    .iter()
    .map(|pattern| Pattern::new(pattern))
    .collect::<Result<_, _>>()?;

    let benchmark_limit = options.limit.or(config.global.benchmark_limit);
    let sample_seed = options.sample_seed.unwrap_or(config.global.sample_seed);
    let jobs = options.jobs.unwrap_or(config.global.jobs);
    let retry_count = config.global.retry_count;
    let require_array_reads_and_writes =
        options.require_array_reads_and_writes || config.global.require_array_reads_and_writes;
    anyhow::ensure!(jobs > 0, "--jobs must be greater than zero");

    let benchmarks = discover_benchmarks(
        &examples_dir,
        &include,
        &exclude,
        benchmark_limit,
        sample_seed,
        require_array_reads_and_writes,
    )?;

    println!(
        "Selected {} VMT benchmarks from {}{}{} (sample seed: {sample_seed}, jobs: {jobs})",
        benchmarks.len(),
        examples_dir.display(),
        benchmark_limit
            .map(|limit| format!(", limit: {limit}"))
            .unwrap_or_default(),
        if require_array_reads_and_writes {
            ", requiring array reads+writes"
        } else {
            ""
        },
    );

    if runs.iter().any(|r| is_guided(r.policy)) {
        let root = options
            .guided_log_root
            .clone()
            .or_else(|| options.output.as_ref().map(|p| p.with_extension("api")))
            .unwrap_or_else(|| {
                std::env::temp_dir().join(format!("garden-api-{}", std::process::id()))
            });
        // Refuse reuse: an accidental rerun must not overwrite billable-call evidence.
        if let Some(parent) = root.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::create_dir(&root)?;
        options.guided_log_root = Some(root);
    }
    for run in &runs {
        let mut configured = configured_yardbird_options(
            benchmarks
                .first()
                .map(String::as_str)
                .unwrap_or("benchmark.vmt"),
            run,
            &options,
            &training_run_version,
            None,
        );
        if is_guided(run.policy) {
            let path = options
                .guided_log_root
                .as_ref()
                .unwrap()
                .join("preflight.jsonl");
            if run.policy.is_some_and(|p| p.uses_llm()) {
                configured.llm.llm_log = Some(path);
                configured.llm.llm_dry_run |= options.guided_dry_run;
            } else if run.policy == Some(yardbird::policy::NamedPolicy::RandomInstantiation) {
                configured.random.random_log = Some(path);
            } else {
                configured.decision_model.jev_log = Some(path);
                configured.decision_model.jev_dry_run |= options.guided_dry_run;
            }
        }
        configured.decision_model.validate(&configured)?;
        configured.llm.validate(&configured)?;
        configured.random.validate(&configured)?;
        configured.validate_guided_fallback()?;
    }
    let metadata = SuiteMetadata {
        timestamp: Utc::now(),
        git_commit: get_git_commit(),
        config_name: options.matrix.clone(),
        total_benchmarks: benchmarks.len() * runs.len(),
        planned_runs: runs.iter().map(|r| r.name.clone()).collect(),
        examples: benchmarks.clone(),
        yardbird_version: env!("CARGO_PKG_VERSION").to_string(),
    };
    let mut all_benchmarks = Vec::new();
    write_suite(&options, &config, &metadata, &all_benchmarks)?;

    for (run_idx, run) in runs.iter().enumerate() {
        println!(
            "[Config {}/{}] Running: {}",
            run_idx + 1,
            runs.len(),
            run.name
        );

        let next_index = Arc::new(AtomicUsize::new(0));
        let (result_sender, result_receiver) = mpsc::channel();
        let worker_count = jobs.min(benchmarks.len()).max(1);
        thread::scope(|scope| -> anyhow::Result<()> {
            for _ in 0..worker_count {
                let next_index = Arc::clone(&next_index);
                let result_sender = result_sender.clone();
                let benchmarks = &benchmarks;
                let options = &options;
                let training_run_version = &training_run_version;
                let run = run.clone();

                scope.spawn(move || loop {
                    let idx = next_index.fetch_add(1, Ordering::Relaxed);
                    let Some(filename) = benchmarks.get(idx) else {
                        break;
                    };
                    println!("  [{}/{}] {filename}", idx + 1, benchmarks.len());
                    let result = run_config_benchmark(
                        filename,
                        run_idx,
                        idx,
                        &run,
                        options,
                        training_run_version,
                        retry_count,
                    );
                    if result_sender.send((idx, result)).is_err() {
                        break;
                    }
                });
            }
            drop(result_sender);

            for (_, result) in result_receiver {
                all_benchmarks.push(result?);
                write_suite(&options, &config, &metadata, &all_benchmarks)?;
            }
            Ok(())
        })?;
    }
    if options.output.is_none() {
        println!(
            "{}",
            serde_json::to_string_pretty(&BenchmarkSuite {
                metadata: &metadata,
                benchmarks: &all_benchmarks
            })?
        );
    }

    Ok(())
}

fn is_guided(policy: Option<yardbird::policy::NamedPolicy>) -> bool {
    use yardbird::policy::NamedPolicy::*;
    matches!(
        policy,
        Some(OneShot | ConditionalBinding | Llm | SymbolicLlm | RandomInstantiation)
    )
}

/// Atomic snapshots permit readers to render figures while workers are running.
fn write_suite(
    options: &GardenOptions,
    config: &BenchmarkConfig,
    metadata: &SuiteMetadata,
    benchmarks: &[Benchmark],
) -> anyhow::Result<()> {
    if let Some(output) = &options.output {
        if let Some(parent) = output.parent() {
            fs::create_dir_all(parent)?;
        }
        let suite = BenchmarkSuite {
            metadata,
            benchmarks,
        };
        let bytes = if options.pretty || config.output.pretty_json {
            serde_json::to_vec_pretty(&suite)?
        } else {
            serde_json::to_vec(&suite)?
        };
        let temporary = output.with_extension("json.tmp");
        fs::write(&temporary, bytes)?;
        fs::rename(temporary, output)?;
    }
    Ok(())
}

fn run_config_benchmark(
    filename: &str,
    run_idx: usize,
    benchmark_idx: usize,
    run: &config::BenchmarkRun,
    options: &GardenOptions,
    training_run_version: &Option<String>,
    retry_count: usize,
) -> anyhow::Result<Benchmark> {
    let solver_capture_dir = options.solver_capture_root.as_ref().map(|root| {
        root.join(format!("{run_idx:04}"))
            .join(format!("{benchmark_idx:04}"))
    });
    let mut configured = configured_yardbird_options(
        filename,
        run,
        options,
        training_run_version,
        solver_capture_dir,
    );
    if is_guided(run.policy) {
        let root = options
            .guided_log_root
            .as_ref()
            .expect("guided log directory prepared");
        let path = root.join(format!("{run_idx:04}-{benchmark_idx:04}.jsonl"));
        if run.policy.is_some_and(|p| p.uses_llm()) {
            configured.llm.llm_log = Some(path);
            configured.llm.llm_dry_run |= options.guided_dry_run;
        } else if run.policy == Some(yardbird::policy::NamedPolicy::RandomInstantiation) {
            configured.random.random_log = Some(path);
        } else {
            configured.decision_model.jev_log = Some(path);
            configured.decision_model.jev_dry_run |= options.guided_dry_run;
        }
    }
    let mut result = run_single(configured, retry_count, run.timeout_seconds)?;
    result.run_name = run.name.clone();
    Ok(Benchmark {
        example: filename.to_string(),
        result: vec![result],
    })
}

fn configured_yardbird_options(
    filename: &str,
    run: &config::BenchmarkRun,
    options: &GardenOptions,
    training_run_version: &Option<String>,
    solver_capture_dir: Option<PathBuf>,
) -> YardbirdOptions {
    let mut random = run.random.clone();
    if run.policy == Some(yardbird::policy::NamedPolicy::RandomInstantiation) {
        if let Some(seed) = options.random_seed {
            random.random_seed = seed;
        }
    }
    YardbirdOptions {
        theory: run.theory.clone(),
        policy: run.policy,
        no_guided_fallback: run.no_guided_fallback,
        decision_model: run.decision_model.clone(),
        llm: run.llm.clone(),
        random,
        prefer_axioms: run.prefer_axioms,
        guidance_schedule: run.guidance_schedule,
        guidance_work: run.guidance_work,
        source_tuple_work: run.source_tuple_work,
        guidance_transition_order: run.guidance_transition_order,
        guidance_action_requirements: run.guidance_action_requirements,
        filename: Some(filename.to_string()),
        depth: run.depth,
        strategy: run.strategy,
        run_ic3ia: options.run_ic3ia,
        cost_function: run.cost_function,
        egraph_builder: run.egraph_builder,
        preprocess_exact_read_after_write: run.preprocess_exact_read_after_write,
        abstract_recurrent_products: run.abstract_recurrent_products,
        guarded_read_updates: run.guarded_read_updates,
        candidate_winners_per_group: run.candidate_winners_per_group,
        instantiation_ranker: run.instantiation_ranker,
        property_check_mode: run.property_check_mode,
        solver: run.solver,
        // Required for `parse_yardbird_output` to read a result back.
        json_output: true,
        track_instantiations: options.track_instantiations,
        instantiation_strategy: run.instantiation_strategy,
        train: options.train,
        database_url: options.database_url.clone(),
        training_run_version: training_run_version.clone(),
        profile: options.profile,
        solver_capture_dir,
        record_decisions: options.record_decisions,
        synthesis_trigger: run.auxiliary_synthesis.trigger,
        synthesis_guard_policy: run.auxiliary_synthesis.guard_policy,
        synthesis_refinement_retention: run.auxiliary_synthesis.refinement_retention,
        synthesis_predicate_relevance: run.auxiliary_synthesis.predicate_relevance,
        synthesis_after: run.auxiliary_synthesis.manual_after,
        synthesis_refinement_limit_window: run.auxiliary_synthesis.refinement_limit_window,
        synthesis_repeated_pattern_threshold: run.auxiliary_synthesis.repeated_pattern_threshold,
        ranker_model: options.ranker_model.clone(),
        ..Default::default()
    }
}

fn discover_benchmarks(
    root: &Path,
    include: &[Pattern],
    exclude: &[Pattern],
    limit: Option<usize>,
    sample_seed: u64,
    require_array_reads_and_writes: bool,
) -> anyhow::Result<Vec<String>> {
    let mut paths = Vec::new();
    let mut visited_directories = HashSet::new();
    collect_vmt_files(root, &mut visited_directories, &mut paths)?;
    paths.retain(|path| {
        (include.is_empty() || include.iter().any(|pattern| pattern.matches_path(path)))
            && !exclude.iter().any(|pattern| pattern.matches_path(path))
    });
    if require_array_reads_and_writes {
        paths.retain(|path| match benchmark_has_array_reads_and_writes(path) {
            Ok(eligible) => eligible,
            Err(error) => {
                eprintln!(
                    "Skipping {} while checking array activity: {error:#}",
                    path.display()
                );
                false
            }
        });
    }
    paths.sort();

    if let Some(limit) = limit {
        paths.sort_by(|left, right| {
            stable_sample_rank(left, sample_seed)
                .cmp(&stable_sample_rank(right, sample_seed))
                .then_with(|| left.cmp(right))
        });
        paths.truncate(limit);
        paths.sort();
    }

    Ok(paths
        .into_iter()
        .map(|path| path.to_string_lossy().into_owned())
        .collect())
}

fn benchmark_has_array_reads_and_writes(path: &Path) -> anyhow::Result<bool> {
    let contents = fs::read_to_string(path)?;
    let (has_read, has_write) = array_operation_presence(&contents);
    Ok(has_read && has_write)
}

fn array_operation_presence(contents: &str) -> (bool, bool) {
    // Scan iteratively so deeply nested external terms cannot overflow Garden's stack.
    let bytes = contents.as_bytes();
    let mut has_read = false;
    let mut has_write = false;
    let mut index = 0;

    while index < bytes.len() && !(has_read && has_write) {
        match bytes[index] {
            b';' => {
                index += 1;
                while index < bytes.len() && bytes[index] != b'\n' {
                    index += 1;
                }
            }
            b'"' => {
                index += 1;
                while index < bytes.len() {
                    if bytes[index] == b'"' {
                        if index + 1 < bytes.len() && bytes[index + 1] == b'"' {
                            index += 2;
                            continue;
                        }
                        index += 1;
                        break;
                    }
                    index += 1;
                }
            }
            b'|' => {
                index += 1;
                while index < bytes.len() && bytes[index] != b'|' {
                    index += 1;
                }
                index = (index + 1).min(bytes.len());
            }
            b'(' => {
                index += 1;
                while index < bytes.len() && bytes[index].is_ascii_whitespace() {
                    index += 1;
                }
                let symbol_start = index;
                while index < bytes.len()
                    && !bytes[index].is_ascii_whitespace()
                    && !matches!(bytes[index], b'(' | b')' | b';')
                {
                    index += 1;
                }
                match &bytes[symbol_start..index] {
                    b"select" => has_read = true,
                    b"store" => has_write = true,
                    _ => {}
                }
            }
            _ => index += 1,
        }
    }

    (has_read, has_write)
}

fn collect_vmt_files(
    path: &Path,
    visited_directories: &mut HashSet<PathBuf>,
    files: &mut Vec<PathBuf>,
) -> anyhow::Result<()> {
    let metadata = fs::metadata(path)?;
    if metadata.is_file() {
        if path
            .extension()
            .and_then(|extension| extension.to_str())
            .is_some_and(|extension| extension.eq_ignore_ascii_case("vmt"))
        {
            files.push(path.to_path_buf());
        }
        return Ok(());
    }
    if !metadata.is_dir() {
        return Ok(());
    }

    let canonical = fs::canonicalize(path)?;
    if !visited_directories.insert(canonical) {
        return Ok(());
    }
    for entry in fs::read_dir(path)? {
        collect_vmt_files(&entry?.path(), visited_directories, files)?;
    }
    Ok(())
}

fn stable_sample_rank(path: &Path, sample_seed: u64) -> u64 {
    const FNV_OFFSET_BASIS: u64 = 0xcbf29ce484222325;
    const FNV_PRIME: u64 = 0x100000001b3;
    let mut hash = FNV_OFFSET_BASIS;
    for byte in sample_seed
        .to_le_bytes()
        .into_iter()
        .chain(path.to_string_lossy().bytes())
    {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(FNV_PRIME);
    }
    hash
}

fn main() -> anyhow::Result<()> {
    dotenvy::dotenv().ok();
    let options = GardenOptions::parse();
    let config = BenchmarkConfig::from_file(&options.config)?;
    run_config_based(options, config)
}

#[cfg(test)]
mod tests {
    use super::{
        array_operation_presence, discover_benchmarks, write_options_json, GardenOptions, Pattern,
    };
    use clap::Parser;
    use std::fs;
    use yardbird::{
        auxiliary_synthesis::{AuxRefinementRetention, PredicateRelevancePolicy},
        solver::PropertyCheckMode,
        InstantiationStrategyType, YardbirdOptions,
    };

    #[test]
    fn random_matrix_seed_override_reaches_subprocess_without_affecting_other_policies() {
        for file in ["reasoning_sweep.yaml", "reasoning_sweep_smoke.yaml"] {
            let config = super::BenchmarkConfig::from_file(
                &std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                    .join("configs")
                    .join(file),
            )
            .unwrap();
            let garden = GardenOptions::try_parse_from([
                "garden",
                "--config",
                "unused.yaml",
                "--random-seed",
                "73",
            ])
            .unwrap();
            for (name, samples) in [("random-1", 1), ("random-1000", 1000)] {
                let run = config
                    .generate_benchmark_runs(Some(name))
                    .unwrap()
                    .remove(0);
                assert_eq!(
                    run.policy,
                    Some(yardbird::policy::NamedPolicy::RandomInstantiation)
                );
                assert!(run.no_guided_fallback);
                assert_eq!(run.random.random_seed, 0);
                let options =
                    super::configured_yardbird_options("input.vmt", &run, &garden, &None, None);
                let directory = tempfile::tempdir().unwrap();
                let (path, _) = write_options_json(
                    &options,
                    &directory.path().join("progress.json"),
                    directory.path(),
                )
                .unwrap();
                let decoded: YardbirdOptions =
                    serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
                assert_eq!(decoded.random.random_seed, 73);
                assert_eq!(decoded.random.random_samples, samples);
                assert!(super::is_guided(decoded.policy)); // Fresh logs and no silent retries.
                decoded.validate_guided_fallback().unwrap();
            }
            let run = config
                .generate_benchmark_runs(Some("yardbird"))
                .unwrap()
                .remove(0);
            let options =
                super::configured_yardbird_options("input.vmt", &run, &garden, &None, None);
            assert_eq!(
                options.random,
                yardbird::policy::random::RandomOptions::default()
            );
        }

        // The individual-config path also preserves sampler options.
        let config: super::BenchmarkConfig = serde_yaml::from_str(
            r#"
individual_configs:
  - name: random-test
    policy: random-instantiation
    no_guided_fallback: true
    depth: 2
    strategy: abstract
    cost_function: bmc-cost
    random:
      random_seed: 19
      random_samples: 23
"#,
        )
        .unwrap();
        let run = config.generate_benchmark_runs(None).unwrap().remove(0);
        assert_eq!(run.random.random_seed, 19);
        assert_eq!(run.random.random_samples, 23);
    }

    #[test]
    #[cfg(unix)]
    fn forced_timeout_retains_completed_depth_checkpoint() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("progress.json");
        let checkpoint = serde_json::json!({
            "termination_reason": "running", "elapsed_wall_secs": 0.01,
            "timing": {"elapsed_secs": 0.01, "solver_check_secs": 0.004, "refinement_secs": 0.005},
            "timing_at_timeout": {"elapsed_secs": 0.27, "solver_check_secs": 0.004, "refinement_secs": 0.265},
            "target_depth": 20, "deepest_completed_depth": 2,
            "depth_completions": [
                {"depth": 0, "elapsed_wall_secs": 0.001, "total_instantiations_added": 0},
                {"depth": 1, "elapsed_wall_secs": 0.004, "total_instantiations_added": 3},
                {"depth": 2, "elapsed_wall_secs": 0.009, "total_instantiations_added": 7,
                 "solver_instance_counts": {"quant instantiations": 120, "array ax1": 4,
                                             "array ax2": 0, "array ext ax": 0}}
            ],
            "current_depth": 3, "current_refinement_step": 7, "total_instantiations_added": 11,
            "last_completed_action": "check"
        });
        // The child has no final stdout JSON and remains blocked until Garden kills it.
        let mut command = std::process::Command::new("sh");
        command
            .args([
                "-c",
                "printf '%s' \"$1\" > \"$2\"; exec sleep 10",
                "checkpoint-child",
            ])
            .arg(checkpoint.to_string())
            .arg(&path);
        let outcome = super::run_command_with_timeout(
            &mut command,
            std::time::Duration::from_millis(300),
            Some(&path),
            false,
        );
        let value = serde_json::to_value(outcome).unwrap();
        assert_eq!(value["result"]["Timeout"], 300);
        assert_eq!(value["run_progress"]["deepest_completed_depth"], 2);
        assert_eq!(value["run_progress"]["current_depth"], 3);
        assert_eq!(value["run_progress"]["total_instantiations_added"], 11);
        let timing = &value["run_progress"]["timing"];
        assert_eq!(timing["elapsed_secs"], 0.27);
        assert_eq!(timing["solver_check_secs"], 0.004);
        assert!((timing["refinement_secs"].as_f64().unwrap() - 0.265).abs() < 1e-12);
        assert!(value["run_progress"]["elapsed_wall_secs"].as_f64().unwrap() > 0.01);
        assert_eq!(value["run_progress"]["termination_reason"], "timeout");
        assert_eq!(
            value["run_progress"]["depth_completions"],
            checkpoint["depth_completions"]
        );
    }

    #[test]
    #[cfg(unix)]
    fn timed_concrete_can_flush_check_statistics_after_timeout() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("progress.json");
        let checkpoint = serde_json::json!({
            "termination_reason": "timeout", "elapsed_wall_secs": 0.3, "target_depth": 2,
            "current_depth": 1, "deepest_completed_depth": 0, "current_refinement_step": 0,
            "last_completed_action": "check",
            "solver_instance_counts": {"quant instantiations": 73},
            "depth_completions": [{"depth": 0, "elapsed_wall_secs": 0.01,
                                  "solver_instance_counts": {"quant instantiations": 7}}]
        });
        let mut child = std::process::Command::new("sh");
        child
            .args([
                "-c",
                r#"sleep 0.3; printf '%s' "$1" > "$2""#,
                "checkpoint-child",
            ])
            .arg(checkpoint.to_string())
            .arg(&path);
        let result = super::run_command_with_timeout(
            &mut child,
            std::time::Duration::from_millis(100),
            Some(&path),
            true,
        );
        let json = serde_json::to_value(result).unwrap();
        assert_eq!(json["result"]["Timeout"], 100);
        assert_eq!(json["run_progress"]["termination_reason"], "timeout");
        assert_eq!(
            json["run_progress"]["solver_instance_counts"]["quant instantiations"],
            73
        );
        assert_eq!(json["run_progress"]["deepest_completed_depth"], 0);
    }

    #[test]
    #[cfg(unix)]
    fn timeouts_distinguish_no_completed_depth_from_no_checkpoint() {
        let temp = tempfile::tempdir().unwrap();
        for (name, content) in [
            ("missing", None),
            ("invalid", Some("{\"deepest_completed_depth\":")),
            (
                "no-completed-depth",
                Some(
                    r#"{"termination_reason":"running","elapsed_wall_secs":0.0,"target_depth":20,"deepest_completed_depth":null,"current_depth":0,"current_refinement_step":0,"last_completed_action":null}"#,
                ),
            ),
        ] {
            let path = temp.path().join(name);
            if let Some(content) = content {
                fs::write(&path, content).unwrap();
            }
            let mut command = std::process::Command::new("sleep");
            command.arg("10");
            let outcome = super::run_command_with_timeout(
                &mut command,
                std::time::Duration::from_millis(50),
                Some(&path),
                false,
            );
            let value = serde_json::to_value(outcome).unwrap();
            assert_eq!(value["result"]["Timeout"], 50);
            if name == "no-completed-depth" {
                assert_eq!(value["run_progress"]["current_depth"], 0);
                assert!(value["run_progress"]["deepest_completed_depth"].is_null());
                assert_eq!(
                    value["run_progress"]["depth_completions"],
                    serde_json::json!([])
                );
            } else {
                assert!(value.get("run_progress").is_none());
            }
        }
    }

    #[test]
    #[cfg(unix)]
    fn final_json_progress_takes_precedence_over_checkpoint() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("progress.json");
        let mut progress: yardbird::RunProgress = serde_json::from_value(serde_json::json!({
            "termination_reason":"running", "elapsed_wall_secs":0.0,
            "target_depth":2, "deepest_completed_depth":0, "current_depth":1,
            "current_refinement_step":0, "last_completed_action":"check"
        }))
        .unwrap();
        fs::write(&path, serde_json::to_vec(&progress).unwrap()).unwrap();
        progress.deepest_completed_depth = Some(1);
        progress.termination_reason = "depth_limit".into();
        let final_result = yardbird::ProofLoopResult {
            run_progress: Some(progress),
            ..Default::default()
        };
        let mut command = std::process::Command::new("sh");
        command
            .args(["-c", "printf '%s' \"$1\"", "final-result-child"])
            .arg(serde_json::to_string(&final_result).unwrap());
        let outcome = super::run_command_with_timeout(
            &mut command,
            std::time::Duration::from_secs(2),
            Some(&path),
            false,
        );
        let value = serde_json::to_value(outcome).unwrap();
        assert!(value["result"].get("Success").is_some());
        assert_eq!(value["run_progress"]["deepest_completed_depth"], 1);
        assert_eq!(
            value["run_progress"],
            value["result"]["Success"]["run_progress"]
        );
    }

    #[test]
    fn failed_exit_keeps_profile_instead_of_classifying_as_success() {
        let result = yardbird::ProofLoopResult::default();
        let json = serde_json::to_string(&result).unwrap();
        let result = super::parse_yardbird_output(false, &json, "refinement limit");
        assert!(matches!(result, super::BenchmarkResult::Failed(_)));
        let serialized = serde_json::to_value(result).unwrap();
        assert!(serialized["Failed"]["profiling"].is_object());
        assert!(matches!(
            super::parse_yardbird_output(true, &json, ""),
            super::BenchmarkResult::Success(_)
        ));
    }

    #[test]
    fn auxiliary_synthesis_is_not_a_garden_cli_override() {
        let result = GardenOptions::try_parse_from([
            "garden",
            "--config",
            "garden/configs/array_aws_config.yaml",
            "--synthesis-trigger",
            "non-local",
        ]);

        assert!(result.is_err());
    }

    #[test]
    fn named_policy_config_reaches_subprocess_options() {
        for (policy, schedule) in [
            ("german-fast", None),
            ("countermodel-guided", None),
            ("countermodel-guided", Some("immediate")),
            ("countermodel-guided", Some("supplement")),
            ("source-tuples", Some("immediate")),
        ] {
            let schedule_yaml = schedule
                .map(|value| format!("    guidance_schedule: {value}\n"))
                .unwrap_or_default();
            for prefer in [false, true] {
                let guidance_yaml = if schedule.is_some() {
                    "    guidance_work: 256\n    source_tuple_work: 17\n    guidance_transition_order: current-first\n    guidance_action_requirements: always\n"
                } else {
                    ""
                };
                let fields =
                    format!("    theory: array\n    policy: {policy}\n{schedule_yaml}{guidance_yaml}    prefer_axioms: {prefer}\n");
                let sections = [
                    format!("parameter_matrices:\n  test:\n    depths: [1]\n    strategies: [abstract]\n    cost_functions: [bmc-cost]\n{fields}"),
                    format!("individual_configs:\n  - name: test\n    depth: 1\n    strategy: abstract\n    cost_function: bmc-cost\n{fields}"),
                ];
                for section in sections {
                    let config: super::BenchmarkConfig = serde_yaml::from_str(&section).unwrap();
                    let run = config.generate_benchmark_runs(None).unwrap().remove(0);
                    let garden =
                        GardenOptions::try_parse_from(["garden", "--config", "unused.yaml"])
                            .unwrap();
                    let options =
                        super::configured_yardbird_options("input.vmt", &run, &garden, &None, None);
                    let directory = tempfile::tempdir().unwrap();
                    let (path, _) = write_options_json(
                        &options,
                        &directory.path().join("progress.json"),
                        directory.path(),
                    )
                    .unwrap();
                    let written: YardbirdOptions =
                        serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
                    let expected =
                        <yardbird::policy::NamedPolicy as clap::ValueEnum>::from_str(policy, false)
                            .unwrap();
                    assert_eq!(written.theory, "array".parse().unwrap());
                    assert_eq!(written.policy, Some(expected));
                    assert_eq!(written.prefer_axioms, prefer);
                    assert_eq!(written.guidance_work, schedule.map(|_| 256));
                    assert_eq!(written.source_tuple_work, schedule.map(|_| 17));
                    assert_eq!(
                        written.guidance_transition_order,
                        schedule.map(|_| {
                            yardbird::policy::effort::GuidanceTransitionOrder::CurrentFirst
                        })
                    );
                    assert_eq!(
                        written.guidance_action_requirements,
                        schedule
                            .map(|_| yardbird::policy::effort::ActionRequirementGuidance::Always)
                    );
                    assert_eq!(
                        written.guidance_schedule,
                        schedule.map(|value| <yardbird::policy::effort::GuidanceSchedule as clap::ValueEnum>::from_str(value, false).unwrap())
                    );
                }
            }
        }
    }

    #[test]
    fn scheduling_experiments_reach_subprocess_options_as_distinct_configurations() {
        let config: super::BenchmarkConfig =
            serde_yaml::from_str(include_str!("../configs/protocol_scheduling_config.yaml"))
                .unwrap();
        assert_eq!(config.parameter_matrices.len(), 13);
        let garden = GardenOptions::try_parse_from(["garden", "--config", "unused.yaml"]).unwrap();
        let mut identities = std::collections::HashSet::new();
        for name in config.parameter_matrices.keys() {
            let runs = config.generate_benchmark_runs(Some(name)).unwrap();
            assert_eq!(runs.len(), 1);
            let run = &runs[0];
            assert_eq!(run.depth, 20);
            assert_eq!(run.timeout_seconds, 500);
            let options =
                super::configured_yardbird_options("input.vmt", run, &garden, &None, None);
            let directory = tempfile::tempdir().unwrap();
            let (path, _) = write_options_json(
                &options,
                &directory.path().join("progress.json"),
                directory.path(),
            )
            .unwrap();
            let written: YardbirdOptions =
                serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
            assert_eq!(written.guidance_work, run.guidance_work);
            assert_eq!(
                written.guidance_transition_order,
                run.guidance_transition_order
            );
            assert_eq!(
                written.guidance_action_requirements,
                run.guidance_action_requirements
            );
            assert_eq!(written.prefer_axioms, run.prefer_axioms);
            assert!(
                identities.insert(format!(
                    "{:?}",
                    (
                        written.policy,
                        written.strategy,
                        written.candidate_winners_per_group,
                        written.guidance_schedule,
                        written.guidance_work,
                        written.guidance_transition_order,
                        written.guidance_action_requirements,
                        written.prefer_axioms
                    )
                )),
                "duplicate experiment: {name}"
            );
        }
    }

    #[test]
    fn options_json_bakes_in_this_attempts_progress_file_and_preserves_the_rest() {
        let mut options = YardbirdOptions::from_filename("input.vmt".to_string());
        options.candidate_winners_per_group = 48;
        options.property_check_mode = PropertyCheckMode::Assumptions;
        options.instantiation_strategy = InstantiationStrategyType::SchemaBatch;
        options.synthesis_refinement_retention = AuxRefinementRetention::DropSource;
        options.synthesis_predicate_relevance = PredicateRelevancePolicy::CaptureAligned;
        // A named policy isn't special-cased here (unlike CLI flags, JSON
        // never goes through `--policy`'s `conflicts_with_all`).
        options.policy = Some(yardbird::policy::NamedPolicy::CountermodelGuided);
        options.guidance_schedule = Some(yardbird::policy::effort::GuidanceSchedule::Supplement);

        let directory = tempfile::tempdir().unwrap();
        let progress_path = directory.path().join("progress.json");
        let (options_path, _) =
            write_options_json(&options, &progress_path, directory.path()).unwrap();
        let written: YardbirdOptions =
            serde_json::from_str(&fs::read_to_string(&options_path).unwrap()).unwrap();

        assert_eq!(written.progress_file, Some(progress_path));
        assert_eq!(written.candidate_winners_per_group, 48);
        assert_eq!(written.property_check_mode, PropertyCheckMode::Assumptions);
        assert_eq!(
            written.instantiation_strategy,
            InstantiationStrategyType::SchemaBatch
        );
        assert_eq!(
            written.synthesis_refinement_retention,
            AuxRefinementRetention::DropSource
        );
        assert_eq!(
            written.synthesis_predicate_relevance,
            PredicateRelevancePolicy::CaptureAligned
        );
        assert_eq!(
            written.policy,
            Some(yardbird::policy::NamedPolicy::CountermodelGuided)
        );
        assert_eq!(
            written.guidance_schedule,
            Some(yardbird::policy::effort::GuidanceSchedule::Supplement)
        );
    }

    #[test]
    fn benchmark_discovery_is_recursive_sorted_and_vmt_only() {
        let root = tempfile::tempdir().expect("temporary corpus");
        fs::create_dir_all(root.path().join("family/nested")).expect("nested corpus");
        fs::write(root.path().join("z.vmt"), "").expect("top-level VMT");
        fs::write(root.path().join("family/a.VMT"), "").expect("uppercase VMT");
        fs::write(root.path().join("family/nested/b.vmt"), "").expect("nested VMT");
        fs::write(root.path().join("family/ignore.smt2"), "").expect("non-VMT input");

        let benchmarks = discover_benchmarks(root.path(), &[], &[], None, 0, false)
            .expect("benchmark discovery should succeed");
        let relative = benchmarks
            .iter()
            .map(|path| {
                std::path::Path::new(path)
                    .strip_prefix(root.path())
                    .expect("path should stay below the corpus")
                    .to_string_lossy()
                    .into_owned()
            })
            .collect::<Vec<_>>();

        assert_eq!(relative, ["family/a.VMT", "family/nested/b.vmt", "z.vmt"]);
    }

    #[test]
    fn benchmark_sampling_is_bounded_reproducible_and_filterable() {
        let root = tempfile::tempdir().expect("temporary corpus");
        for index in 0..40 {
            let family = if index % 2 == 0 { "keep" } else { "skip" };
            fs::create_dir_all(root.path().join(family)).expect("family directory");
            fs::write(root.path().join(format!("{family}/{index:02}.vmt")), "")
                .expect("sample VMT");
        }
        let include = [Pattern::new("**/keep/*.vmt").expect("valid include glob")];

        let first = discover_benchmarks(root.path(), &include, &[], Some(7), 42, false)
            .expect("first sample");
        let repeated = discover_benchmarks(root.path(), &include, &[], Some(7), 42, false)
            .expect("repeated sample");
        let different_seed = discover_benchmarks(root.path(), &include, &[], Some(7), 43, false)
            .expect("alternate sample");

        assert_eq!(first.len(), 7);
        assert_eq!(first, repeated);
        assert_ne!(first, different_seed);
        assert!(first.iter().all(|path| path.contains("/keep/")));
    }

    #[test]
    fn array_activity_filter_runs_before_sampling() {
        let root = tempfile::tempdir().expect("temporary corpus");
        let array_example = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../examples/array/array_copy.vmt");
        fs::copy(array_example, root.path().join("array.vmt")).expect("array benchmark fixture");
        fs::write(
            root.path().join("scalar.vmt"),
            r#"
(declare-fun x () Int)
(declare-fun x_next () Int)
(define-fun .x () Int (! x :next x_next))
(define-fun init () Bool (! (= x 0) :init true))
(define-fun trans () Bool (! (= x_next (+ x 1)) :trans true))
(define-fun property () Bool (! (>= x 0) :invar-property 0))
"#,
        )
        .expect("scalar benchmark fixture");

        let benchmarks = discover_benchmarks(root.path(), &[], &[], Some(10), 7, true)
            .expect("array activity filtering should succeed");

        assert_eq!(benchmarks.len(), 1);
        assert!(benchmarks[0].ends_with("array.vmt"));
    }

    #[test]
    fn array_activity_scan_ignores_comments_and_strings() {
        assert_eq!(
            array_operation_presence("; (select a i)\n(echo \"(store a i v)\")"),
            (false, false)
        );
        assert_eq!(
            array_operation_presence("(and (= (select a i) 0) (= (store a i 1) next))"),
            (true, true)
        );
    }
}
