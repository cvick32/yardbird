# Yardbird

This chicken lays `egg`s...

For the experimental joint LLM instantiation policy, see
[LLM-guided instantiation](src/policy/llm/README.md). It uses the same captured
context and trusted validation as the JEV policies, with OpenAI and Anthropic
adapters and an offline dry-run mode.

Yardbird supports asynchronous Bedrock hints during native refinement and
agent-proposed batches. See [Agent interaction with Yardbird](src/agent_interaction/README.md).

# Running with Debug logs

`RUST_LOG='yardbird=debug,smt2parser=debug' cargo run -- ...`


# Artifact Evaluation

## Quick Start

For a quick assessment of the artifact, follow these steps:

### 0. Login to the VM

An .ova of the Ubuntu 22.04 image with all dependencies installed is given in `yardbird-vm.ova`.

username: yardbird
password: yardbird

### 1. Build the Tool

If there are any problems with Z3 header files during the build, be sure to run `source ~/.bashrc` to
put the correct headers in the path.

```bash
cd yardbird

# Build yardbird, with Z3
cargo build -p yardbird --release

# Build yardbird, with Z3 and cvc5
cargo build --release --features cvc5-backend

# Verify build
./target/release/yardbird --help
```

### 2. Run a Single Example

This will automatically use the BMC Cost strategy.

```bash
# Run on a simple array copy example (completes in ~1 second)
./target/release/yardbird --filename examples/array/array_copy.vmt --depth 10
```

With `--json-output`, `run_progress.depth_completions` records when each
zero-based BMC depth first completed, for example:

```json
"depth_completions": [
  {"depth": 0, "elapsed_wall_secs": 0.012},
  {"depth": 1, "elapsed_wall_secs": 0.031}
]
```

Times are cumulative wall-clock seconds from the start of the driver, not
per-depth durations. This history is captured without `--profile` and is saved
in `--progress-file` checkpoints so Garden retains it on forced timeouts.
Attempted but unfinished depths have no entry. Older JSON without this field
remains readable, but has no recoverable timing history.

For VMT inputs, `--theory` selects what **Yardbird abstracts**. Other constructs
stay with the selected solver (`--solver z3` by default), provided Yardbird's
adapter can translate them. See the [tested VMT theory examples](examples/theories/README.md)
for the supported cases and known limitations:

```bash
# Automatically abstract every supported theory present in the input (default)
yardbird -f problem.vmt --theory auto
# Instantiate input quantifiers in Yardbird, preserving native solver arrays
yardbird -f problem.vmt --theory quantifiers
# Abstract arrays in Yardbird and use solver-native general QI
yardbird -f problem.vmt --theory array
# Explicitly request both, or delegate everything
yardbird -f problem.vmt --theory array,quantifiers
yardbird -f problem.vmt --theory none
```

With Yardbird-owned arrays and solver-native QI, a supported universal VMT
property exposes a fresh, typed witness for each bound variable. This gives
array refinement ground indices from the failed property. After let expansion
and negation-normal form, universal binders can be nested or occur under
conjunction and disjunction. For a property of the form `∀n,p. ∃r. P(n,p,r)`,
Yardbird names `n` and `p` and leaves the request quantifier with the solver.
Extraction stops at an existential or an operator with unknown argument polarity.
Binders inside that subformula retain their dependencies.
Initialization and transition quantifiers also stay with the solver.

Automatic selection delegates unsupported abstractions with a warning. Explicit
requests fail when the requested abstraction is unsupported. The startup log
reports resolved array and quantifier ownership. Native arrays remain native
throughout preparation, refinement, and solver calls; `--native-arrays` has been
removed in favor of `--theory quantifiers`.
Automatic selection currently covers arrays and input quantifiers; the legacy
`list` mode still requires explicit selection.

Mixed ownership currently targets lambda-free VMT inputs, including the
distributed protocol `*.encoding.vmt` benchmarks. Existing automatic lambda
handling is preserved. SMT-LIB ownership selection is not implemented. Eager
seeding with partial ownership is not supported yet. The legacy `concrete` and
`abstract-with-quantifiers` strategies remain available; conflicting explicit
ownership selections are rejected.

Use `--eager` to select array axioms and VMT input-binder instances once before
checking, then replay that fixed batch through later BMC frames:

```bash
cargo run --release -- -f examples/distributed_protocols/paxos/paxos.vmt -s abstract -d 2 --eager
cargo run --release -- -f examples/distributed_protocols/paxos/paxos.vmt -s concrete -d 2 --eager
```

Concrete and abstract strategies use the same source vocabulary, cost function,
and normalized choices. Binder seeds preserve polarity: a universal contributes
`Q => body[t]`, an existential contributes `body[t] => Q`, and a nonconstant
lambda contributes a read equality. Nested and multi-variable binders use bounded,
cost-ordered tuples of typed ground terms. The complementary witness directions
remain with normal refinement or the native solver. Concrete receives native
quantified formulas; abstract receives the corresponding helper implications.

The default frontier allows 512 candidates per theory and selects at most 32
instances across arrays and binders. JSON reports `eager.binder_candidates` and
`eager.binder_instances` alongside the existing eager statistics. Eager replay
works with `full-unroll` and `no-unroll-on-loop`, and preserves relative frame
distances. SMT-LIB eager seeding remains array-only. The flag is experimental and
does not guarantee a speedup.

The `german-fast` policy constructs the complete German proof plan:

```bash
cargo run --release -- \
  -f examples/distributed_protocols/german/german.vmt \
  --policy german-fast -d 20
```

Its implementation in `src/policy.rs` selects abstract arrays, Z3, `bmc-cost`,
a `source-then-full` graph, `prefer-source` instance ranking, an initial allowance
of **20 winners per group**, `full-unroll`, and `assumptions` property checks.
The current default effort policy can widen the initial allowance after
unsuccessful search. Property assumptions activate the negated property for each
solver query; they do not assume the safety property.

The named policy owns those choices and directly builds the proof plan; selecting
it does not modify CLI defaults. Depth, time limits, capture and training remain
run controls. To experiment with individual policy flags, omit `--policy` and
use the custom configuration path. Mixing a named policy with its individual
configuration flags is rejected.

Library callers select `yardbird::policy::NamedPolicy::GermanFast` and call
`build_plan(&run_options)`. The returned plan supplies the solver, instantiation
strategy, proof strategy and optional synthesis extension to execute.

`--policy source-tuples --source-tuple-witnesses` tries exact substitutions
over source constants and witnesses after a productive refinement pass.
For a direct `∀x. ∃y. P(x, y)`, the search can use the witness for a source
constant `a` as an argument to a different binder. Deeper existential
witnesses and witnesses to failed universal guards can also instantiate
unary source guards and existential goals. These last substitutions stop
there, so a guard cannot recursively generate its own inputs.

The existing model check and ranker decide which instances to install.
`--source-tuple-work` bounds each page of helper contexts and tuples
(default 100). Omit `--source-tuple-witnesses` for the original property
vocabulary. Both modes leave ordinary quantifier search available.

`--policy countermodel-guided --guided-exact-grounding --theory array,quantifiers`
adds typed source-term grounding within existing guided binder requests, preserving
the guidance/supplement schedule and independent instance validation. It remains
opt-in: in the 30-case experiment it gained one completed check on
`ring_leader_election` (9 versus 8), but lost one on `client_server_db_ae` and two on
`flash-coherence`. It is useful for that individual depth gain, not a general default.

`--policy countermodel-guided --guided-read-support --theory array,quantifiers`
adds a runtime source-index support pool. It interleaves instances of
single-variable universal binders whose variable indexes an array read with
ground array axioms, including stores exposed by quantified bodies. Satisfied
instances stay available across models; only validated violations are installed.
Source indices are frozen at each BMC depth, so generated reads cannot feed back
into this pool. The prelude generates at most 2,048 instances per model and yields
every eighth refinement to ordinary guided search. Other binder shapes and
scalar/domain axioms remain available through ordinary search.

Array support uses complete equations:
`Read(Write(a, i, v), j) = ite(i = j, v, Read(a, j))`.
The constructor's own index keeps its read-after-write equation, without an
additional equivalent ITE equation. This optional runtime refinement keeps both
theories in Yardbird and performs no input preprocessing.

`--reuse-proved-properties` retains each UNSAT-checked property at its original
BMC frame when advancing to the next depth. It preserves the proved formula's
source vocabulary for subsequent Yardbird search. No formula is shifted to a
future frame, and bounded proofs are never treated as inductive invariants.
Assertions are deferred until unrolling, preserving access to the preceding
UNSAT core. This VMT-only experiment defaults off and works with either property
check mechanism. It does not change theory ownership or search scheduling.
Adding `--proved-property-instance-limit 512` also generates up to 512 ground
instances per depth from previously proved universal properties, using typed
source indices. Only fresh property witnesses recorded by Herbrandization are
substituted; state terms retain the proved frame. This is disabled when auxiliary
property restrictions are present. Generated terms do not enter the source pool,
and no universal formula is delegated to the backend.

`--split-property-checks` checks positive top-level property conjuncts in source
order under the countermodel-guided policy. After each UNSAT result, its proved
conjunct is shared at the same frame with subsequent checks. When enabled,
proved-property instances share the existing per-depth instance budget. A depth
is completed only after every conjunct passes; a SAT or unknown part receives no
depth credit. Disjunctions, guarded formulas, and binders are not split. This
VMT-only experiment defaults off and keeps theory ownership unchanged.

`--policy countermodel-guided --guided-read-frontiers --theory array,quantifiers`
reserves half the dependency-discovery work for unresolved traced reads and
tries their exact-index quantifier requests before ordinary candidates. At most
four requests share half the binder-page budget; ordinary binder pages also
prefer typed indices observed in traced reads, with half their page reserved
for fallback. Unused discovery work returns
to ordinary search. The existing guidance/supplement schedule and independent
model validation remain in force. This experimental option defaults off. Actual
helper capture tuples are preserved with or without this option.

Quantifier refinement preserves each actual helper application's capture arguments
by default, including applications introduced by earlier instances. Model-equal
applications retain their distinct symbolic tuples; only quantified variables use
ordinary term selection. Explicit request bindings stay literal. Occurrence
expansion is paged, and candidates with preserved captures are independently
validated. Profiling records `application_capture_groundings` per binder.
Capture preservation is unconditional; there is no capture-selection switch.

Countermodel guidance follows scalar state values as well as array reads through
asserted predecessor transitions. Quantified action equations retain their actual
captures and existential witness terms. For guarded frame equations, tracing
checks each enclosing instance and branch guard in source order; false guards
disable the equation, and unknown guards remain explicit trace frontiers.
Scalar equations inside universal binders use declared, typed seed terms for
variables absent from the demand. Refinement still installs the full guarded
binder instance, never the traced equation by itself.

Action-prerequisite guidance also follows existential action bodies reached by
quantified transition tracing, without requiring `:action` annotations. It checks
the exact helper application and its witness implication, then traces its
source-state enabling conditions with the original captures and guards. Update
clauses are excluded; witness captures remain opaque action parameters even when
they contain future-state terms. The projection is an observation, not an asserted
lemma. Repeated bodies are deduplicated within the model and share the trace work
budget. `--guidance-action-requirements when-unproductive` includes completed
cyclic explanations; unresolved frontiers retain their existing handling.

Prerequisite tracing reserves half its remaining work for a second relational
matching pass. Known Boolean observations can supply correlated tuples for full
background-axiom instances; unknown observations are excluded. Earlier-frame
observations can also suggest quantified values for a false existential helper,
while preserving that helper's actual captures. Guidance traces the resulting
current-frame body and validates the full binder instance before installation.
Observed facts and model equalities are never asserted as lemmas.

For an axiom-first ablation, add `--prefer-axioms` to the abstract VMT strategy
or these named policies. Each solver model gets a bounded pass over array axioms
and quantified background assertions before the existing search resumes:

```bash
# Standard search order
yardbird -f problem.vmt --policy countermodel-guided --guidance-schedule supplement
# Same settings, with array/background axioms tried first
yardbird -f problem.vmt --policy countermodel-guided --guidance-schedule supplement --prefer-axioms
```

Background classification follows assertions through definitions and nested
binders, including existential membership witnesses; initializer, transition,
and property quantifiers remain in the standard search. The preferred pass uses
existing matching, validation, ranking and installation, and attempts at most
one page per background rule per phase (witnesses, then conflicts). It searches
the available array vocabulary, expanding one stage if necessary. It does not
saturate all axioms, and always yields to standard search even after selecting
instances. Profiling is optional; this preference can help or hurt performance.

The default is off. Garden individual configurations and parameter matrices
accept `prefer_axioms: true` (omit it or use `false` for the baseline), and record
it in subprocess options and results. Rust policies use
`DefaultEffort::with_prefer_axioms(true)`. This knob is independent of guided
trace size (`--guidance-work`, default 1024) and diagnostic tracing.

The [historical experiment](plans/instantiation-prediction.md) used 40 winners;
the current policy uses the locally selected value of 20. Neither setting
promises the historical runtime after the policy redesign.

To collect profiling data for every solver check, add `--profile --json-output`:

```bash
./target/release/yardbird \
  --filename examples/array/array_copy.vmt \
  --strategy concrete \
  --profile \
  --json-output
```

The profile contains solver checks and driver timings for every strategy. For
abstract strategies it also contains detailed e-graph and cost-function records.
Each solver record includes run/check/refinement identity, benchmark and
strategy metadata, nanosecond phase timings, instance counts, and complete
solver-statistics before, after, and delta snapshots.

To preserve a complete solver run as a directly replayable incremental SMT-LIB
session, use `--solver-capture-dir`. Capture implies profiling:

```bash
./target/release/yardbird \
  --filename examples/array/array_copy.vmt \
  --depth 1 \
  --strategy concrete \
  --solver-capture-dir capture/array-copy
```

The directory contains `solver-session.smt2`, `solver-session.index.json`,
`yardbird-profile.json`, and `manifest.json`. The transcript records the
effective logic, options, seeds, declarations, assertions, property scope, and
every check command in solver-call order. The index correlates each check with
its BMC depth and refinement identity and records separate setup, check-command,
and post-check byte boundaries. It can be replayed directly:

```bash
z3 -smt2 capture/array-copy/solver-session.smt2
```

To build the matched Z3 pair and immediately replay the capture through both
executables, pipe the builder result into the replay command:

```bash
python3 tools/z3-builder/z3_builder.py \
  --z3-checkout /path/to/z3 \
  --instrumented-checkout /path/to/instrumented-z3 \
  --output /tmp/yardbird-z3-build |
  python3 tools/z3_array_probe.py replay \
    --capture-dir capture/array-copy
```

The builder writes progress to stderr and its machine-readable manifest to
stdout. Replay reads the stock and instrumented binary paths from that manifest,
uses one persistent process per binary, and requires both ordered result
sequences to match the capture. To rerun without rebuilding, pass the existing
builder output directory instead:

```bash
python3 tools/z3_array_probe.py replay \
  --capture-dir capture/array-copy \
  --z3-build-dir /tmp/yardbird-z3-build
```

Use `--timeout` to change the default 60-second limit for each full replay.

To measure stock Z3 repeatedly without changing the correctness replay command,
use the separate `time` operation:

```bash
python3 tools/z3_array_probe.py time \
  --capture-dir capture/array-copy \
  --z3-build-dir /tmp/yardbird-z3-build \
  --warmups 3 \
  --repetitions 15
```

This retains every measured check sample, reports median and median absolute
deviation, and groups checks by BMC depth. Depth samples are summed within each
repetition before aggregation. The default machine-readable report is
`capture/array-copy/stock-timing.json`.

Once the instrumented Z3 build emits array-envelope summaries, join both timing
boundaries with the Yardbird check metadata using `compare`:

```bash
python3 tools/z3_array_probe.py compare \
  --capture-dir capture/array-copy \
  --z3-build-dir /tmp/yardbird-z3-build \
  --warmups 3 \
  --repetitions 15
```

The comparison fails if either solver's ordered SAT/UNSAT results differ from
the capture. Its `stock_external` and `instrumented_external` fields are
equivalent pipe round trips and expose instrumentation overhead. The
`instrumented_internal`, `array_envelope`, and `non_array_residual` fields come
from the same internal Z3 check boundary, so only those fields are subtracted
from one another. Measured stock and instrumented repetitions are paired and
alternate execution order; the aggregate report retains the paired external
overhead samples. It also includes per-depth and per-check medians and median
absolute deviations. The default output is
`capture/array-copy/z3-comparison.json`.

### 3. Run Light Review Benchmark Suite

For a more comprehensive evaluation with depth 10 (completes in less than 5 minutes):

```bash
# Build the benchmarking tool
cargo build -p garden --release

# Run light review configuration (depth 10, 20s timeout per benchmark)
./target/release/garden --config garden/configs/benchmark_config.yaml --matrix light-review --output light_review_results.json
```

This runs all array benchmarks at depth 10 with both BMC Cost and Z3 array theory strategies, generating a JSON file with detailed results.

### Run a bounded external-corpus baseline

The external baseline config expects a local `external-benchmarks` directory or
symlink at the repository root. It recursively discovers VMT files and selects
the same 200-file sample on every run using a fixed seed. Before sampling, it
scans SMT-LIB applications and keeps only benchmarks with at least one array
read and one array write, so every selected problem exercises array reasoning. The
default matrix runs BMC Cost and concrete Z3 to depth 20 with eight workers and
a 10-second timeout per strategy/benchmark pair.

```bash
python3 main_eval.py \
  --env local \
  --benchmark-type external-depth20 \
  --config garden/configs/external_benchmark_config.yaml \
  --name external-baseline-depth20
```

For a smaller smoke run or a different deterministic sample, invoke Garden
directly and override `--limit`, `--sample-seed`, or `--jobs`:

```bash
./target/release/garden \
  --config garden/configs/external_benchmark_config.yaml \
  --matrix external-depth20 \
  --limit 20 \
  --sample-seed 20260806 \
  --jobs 4 \
  --output external_smoke.json
```

### 4. Use The Unified Evaluation Entry Point

`main_eval.py` is the top-level orchestration script for benchmark runs and reports.

```bash
# Capture every Garden result, replay it through matched stock and instrumented
# Z3 builds, and retain the comparison under one evaluation run.
uv run main_eval.py compare_with_instrumentation \
  --config benchmark_config.yml \
  --run-type small-eval \
  --run-id test-compare

# Generate the ordinary evaluation workbook with the instrumentation section.
uv run main_eval.py generate-report --run-id test-compare --full

# Local run with a combined workbook report
python3 main_eval.py \
  --env local \
  --benchmark-type deep-abstract \
  --benchmark-type deep-concrete \
  --name paper-smoke

# Iterate on a deterministic sample of benchmarks where either abstract
# BMC-cost or concrete exceeded 30 seconds (or timed out) in a prior run.
python3 main_eval.py \
  --env local \
  --benchmark-type deep-abstract-cone-then-full \
  --difficult-benchmarks <baseline-run-id> \
  --limit 8 \
  --sample-seed 0 \
  --name difficult-cone-smoke

# Evaluate the integrated formula transformations against the durable hard
# cases plus concrete-success/abstract-timeout cases derived from a baseline.
python3 main_eval.py \
  --env local \
  --benchmark-type formula-transformations \
  --formula-research-cohort <baseline-run-id> \
  --name formula-transformations

# AWS launch only: records a local run manifest and exits immediately
python3 main_eval.py \
  --env aws \
  --benchmark-type deep-abstract \
  --benchmark-type deep-concrete \
  --name paper-aws

# Run the depth-50 baseline and YAML-configured auxiliary/interpolant variant
# on separate AWS workers without run-wide synthesis flags.
python3 main_eval.py \
  --env aws \
  --config garden/configs/array_aws_config.yaml \
  --benchmark-type array-best-depth50 \
  --benchmark-type array-best-depth50-aux-interpolant \
  --name array-depth50-aux-comparison

# A separate capture run for local solver replay. Capture is deliberately
# opt-in because journal serialization and file I/O affect worker runtimes.
python3 main_eval.py \
  --env aws \
  --benchmark-type deep-abstract \
  --benchmark-type deep-concrete \
  --capture-solver-journals \
  --name paper-aws-captures

# Later, refresh status for an AWS-backed run
python3 main_eval.py --aws-run-id <run-id> --status

# When the AWS run is complete, download artifacts and build the report
python3 main_eval.py --aws-run-id <run-id> --generate-report

# Deep AWS runs also upload every incremental solver capture. Download those
# captures and replay completed sessions locally through the matched stock and
# instrumented Z3 builds.
python3 main_eval.py compare-downloaded-instrumentation \
  --run-id <run-id> \
  --z3-build-dir /path/to/z3-builder-output

# Regenerate the combined workbook with the local replay measurements.
python3 main_eval.py generate-report --run-id <run-id> --full
```

Passing `--difficult-benchmarks` without a run id selects the newest downloaded
`main_eval` run containing both abstract BMC-cost and concrete results. The
threshold defaults to 30 seconds and can be changed with
`--difficult-threshold-seconds`. The resolved source, complete cohort, and
selection reason for each benchmark are recorded in the new run manifest.

Auxiliary-variable synthesis is configured per Garden parameter matrix:

```yaml
auxiliary_synthesis:
  trigger: non-local
  guard_policy: interpolant
```

Trigger-specific settings use `manual_after`, `refinement_limit_window`, and
`repeated_pattern_threshold` inside the same block. Synthesis settings are not
accepted as `main_eval.py` or Garden CLI overrides.

`--formula-research-cohort` combines the checked-in hard-tail wins, known
abstract Z3 regressions, and search-overhead cases with every benchmark where
concrete succeeds while abstract BMC-cost times out in the chosen baseline.
For this cohort, compare Z3 resource signals (`rlimit count`, decisions, added
equalities, clauses, and solver time) first. Raw abstract-instance count is a
diagnostic because frame unrolling and assertion deduplication deliberately
change how one abstract formula expands into solver assertions.

Phase-prefixed `abstract.*`, `concrete_validation.*`, and `total.*` statistics
are limited to the portable counters exposed by both Z3 and CVC5. Z3-only
signals such as `rlimit count`, `added eqs`, `mk clause`, and `mk bool var`
remain available under their backend-native names and are not synthesized for
CVC5 runs.

`compare_with_instrumentation` uses the benchmark selection and parameter matrix
named by `--run-type`. It builds Yardbird and Garden, captures each Z3-backed
solver session, enforces the captured SAT/UNSAT sequence during paired replay,
and writes the raw Garden JSON, captures, per-session comparison JSON, and
flattened comparison summary beneath
`benchmark_results/main_eval/<run-id>/`. If `--z3-build-dir` is omitted, the
command builds a matched Z3 pair under that run directory. It finds the
instrumented checkout from `--z3-checkout`, `YARDBIRD_Z3_CHECKOUT`, or a sibling
`z3` repository. Pass an existing builder output with `--z3-build-dir` to avoid
rebuilding.

The generated workbook retains the normal Garden strategy analysis and adds
paired stock/instrumented external timing, instrumentation overhead, and the
instrumented internal array-envelope versus non-array-residual breakdown. The
complete flattened data is exported as
`report/data/instrumentation_comparisons.csv`.

Artifacts are stored under `benchmark_results/main_eval/<run-id>/`. Raw benchmark JSON files land in per-matrix `raw/` directories using `MM_DD_YYYY_HH_MM.json` names, while generated figures and the Typst workbook live under `report/`.

AWS solver capture is disabled by default. With `--capture-solver-journals`,
workers run Garden with `--profile --solver-capture-root`, archive all capture
directories to S3, and preserve partial transcripts from timed-out benchmarks.
After download, captures are extracted beneath the run's `captures/<matrix>/`
directory. Only captures whose manifest is complete are replayed; unsuccessful
or interrupted results remain in the comparison summary as unavailable. Treat
the capture run's Yardbird runtimes as diagnostic rather than canonical; use a
separate capture-free run for end-to-end benchmark timing.

`--generate-report` also produces a self-contained analysis bundle:

- `report/workbook.pdf` defaults to a short coverage summary, runtime and instantiation cactus plots, and an annotated benchmark-by-strategy completed-depth heatmap for VMT inputs.
- Add `--full` to `--generate-report` (or the `generate-report` subcommand) for detailed baseline comparisons, solver plots/statistics, and instrumentation sections. The report builder also accepts `--full`.
- `report/data/completed_depths.csv` records exact completed/attempted/target depths and outcomes. Completed depths are zero-based: target 20 completes depths 0–19. Timeouts retain partial progress; missing progress is never inferred from the target.
- `report/analysis.json` contains the complete structured analysis
- `report/analysis.md` is a text-friendly summary
- `report/data/strategy_summary.csv` and `baseline_comparisons.csv` contain aggregate metrics
- `report/data/benchmark_results.csv` and `benchmark_comparisons.csv` contain normalized benchmark-level data for further exploration

The concrete strategy is selected as the comparison baseline when present. Shared runtimes within 5% are classified as ties, and missing strategy results are kept separate from unsuccessful results.

## Reproducing Paper Results

To fully reproduce the paper's evaluation:

```bash
cargo build --release -p yardbird
cargo build --release -p garden

# Run BMC Cost
./target/release/garden \
  --config garden/configs/benchmark_config.yaml \
  --matrix deep-abstract \
  --output paper_results_abstract.json

# Run AST Size
./target/release/garden \
  --config garden/configs/benchmark_config.yaml \
  --matrix deep-abstract-ast \
  --output paper_results_ast.json

# Run Z3 Array theory baseline
./target/release/garden \
  --config garden/configs/benchmark_config.yaml \
  --matrix deep-concrete \
  --output paper_results_z3.json

# Run Z3 MBQI
./target/release/garden \
  --config garden/configs/benchmark_config.yaml \
  --matrix deep-abstract-with-quantifiers \
  --output paper_results_mbqi.json

```

Each of these runs will take 1.5 to 2 hours on an AWS EC2 instance. Times may vary locally and by hardware.

These 4 runs will reproduce the main results from the paper. The additional cost functions can be run
in a similar way: `deep-abstract-prefer-write`, `deep-abstract-prefer-constants`, `deep-abstract-prefer-read`.

For the direct abstract strategy, term extraction and whole-instantiation
ranking are independent runtime choices. `--cost-function` ranks candidate
terms inside e-classes; `--instantiation-ranker prefer-source` (the default)
ranks a complete source-grounded formula ahead of formulas containing derived
model representatives. Use `--instantiation-ranker term-cost` for the baseline
that orders complete formulas only by the active term cost. Garden exposes the
same `instantiation_rankers` matrix dimension; see
`deep-abstract-instantiation-rankers` in `garden/configs/benchmark_config.yaml`.

Input quantifiers (including protocol guards and array lambdas) use the same
egg rule engine, term extractor, whole-instantiation ranker, and decision history
as built-in array axioms. Closure-converted binders match helper applications
and typed term domains in egg; equal model values from different SMT sorts do
not share a binding pool. Witness obligations are scheduled first, followed by
ordinary conflicts and, if needed, instances that introduce further terms.
These phases all use the configured cost function and ranker.

Binder conflict searches first evaluate the fixed rule obligation using cheap
original representatives of typed model-equivalent classes. Only violated
matches initialize the cost function, extract ranked representatives, and score
complete instances. The typed graph and obligation results are reused across
phases for one solver model and discarded before the next model. Expansion can
still admit satisfied instances to expose nested binders, including witnesses.

Use `--cost-function protocol-bmc` to try BMC scoring tuned for Boolean
protocol state. It gives `true` and `false` cost 0 (instead of BMC's 100),
and gives every other symbol a minimum cost of 1 so literals beat even
property and current-frame variables with the same model value. All other
scoring follows BMC. Garden configurations accept `protocol-bmc` in
`cost_functions`.

`--candidate-winners-per-group` also controls the source-stage array batch
budget, including preservation (write-does-not-overwrite) lemmas. Set it to
1 for one-at-a-time selection or increase it to allow multiple preservation
lemmas in the same batch.

The same setting limits input-binder winners per helper rule, including witness
and expansion batches. Previously those instances bypassed the ranker and this
budget. A budget of 1 can therefore require more protocol refinements than it
did before. Binder matching uses pages of 4,096 substitutions and continues past
known or satisfied pages when no winner is available. Each rule's search pass is
limited to a 65,536-substitution window; repeated prefix work is also bounded
and counted per pass. Later array stages can reconsider matches with updated
selection history while reusing model facts. Incomplete searches are reported
in the candidate batch and profiling counters, and exhaustion never establishes
satisfiability.
Built-in array rules retain their previous backoff search range.

Profiling separates raw egg matching (`rule_matching_total`) from grounding and
complete-instance scoring (`rule_grounding_total`). These replace the ambiguous
`rule_search_total` timer. `rule_search_continuations_available` counts rules
with another searchable page, while `rule_search_budget_exhausted` counts rules
whose search budget was exhausted with matches still remaining. Ordinary paging
does not count as budget exhaustion; the old `rule_search_truncated` counter is
retired. Search reports expose these states as `continuable_rules` and
`budget_exhausted_rules`.

If the first source-stage pass leaves that budget underfilled, Yardbird explores
additional intact source-write groundings round-robin across the existing
matches. Known, duplicate, and model-satisfied candidates do not consume the
budget. Scalar extraction stays unchanged; the existing whole-instantiation
ranker selects from the explored candidates.

These controls apply only to Yardbird's direct abstract strategy. The
`abstract-with-quantifiers` strategy intentionally sends the three global
array axioms to Z3 unchanged so it remains an MBQI comparison point.

### Functional Badge Criteria

#### 1. Documentation and Inventory

**Is the artifact documented with an inventory of artifacts and sufficient description to enable exercise?**

**YES.** Complete inventory:

- **Core Tool**: `src/` - Yardbird

  - `src/main.rs` - CLI entry point
  - `src/driver.rs` - Verification orchestration
  - `src/strategies/` - Proof strategies (abstract, concrete)
  - `src/theories/array/`, `src/theories/quantifiers/` - Theory-specific preparation, search, and refinement
  - `src/terms/` - Shared term language and SMT conversion
  - `src/rule_matching/` - Shared matching, extraction, and candidate construction
  - `src/policy/` - Proof effort, term selection, and whole-instance selection
  - `src/instance_installation/` - BMC placement, replay, and assertion tracking
  - `src/refinement_graph.rs` - Shared model-equivalence graph and vocabulary growth
  - `src/profiling.rs`, `src/training/` - Cross-theory observations and trajectories
  - `src/z3_ext.rs`, `src/vmt_bmc_session.rs` - Z3 integration and VMT BMC session state

- **Parsing Library**: `smt2parser/` - VMT and SMT2 parsing with array abstraction

- **Benchmarking Suite**: `garden/` - Automated benchmark runner

  - Configuration-driven execution
  - Supports parameter matrices
  - JSON output with metadata

- **Examples**: `examples/array/` - paper VMT benchmark files

- **Large local test corpus**: `examples/svcomp-vmt-bench/` - locally generated
  VMT inputs used for Yardbird stress testing and AWS benchmark runs. Exact
  upstream revisions and conversion provenance are still pending; see the
  corpus README before publishing or redistributing it independently.

**Is the artifact consistent and relevant to the associated paper, contributing to its main results?**

**YES.** The artifact directly supports the paper's claims:

- **Main Claim**: Yardbird performs bounded model checking with cost-guided abstraction refinement

  - Implemented in `src/strategies/abstract.rs` using egg-based term rewriting
  - Cost functions in `src/policy/term_selection/` implement heuristics discussed in paper

- **Evaluation Results**: All paper benchmarks are included in `examples/array/`

  - The `garden` tool reproduces the exact parameter configurations from the paper
  - Configuration `deep-abstract` matches paper's main evaluation (depth 50, 120s timeout)
  - All "deep" configurations in `garden/configs/benchmark_config.yaml` when run with garden will replicate results given in the paper

- **Comparison with Baselines**:

  - Concrete strategy (`src/strategies/concrete.rs`) implements baseline approach

- **Performance Claims**: Quantifier instantiation counts and runtimes are logged and can be reproduced and verified from the output
  JSON file.

#### 3. Completeness

**Is the artifact complete, with all components relevant to the paper included?**

**YES.** All paper components are included:

- All benchmarks from evaluation section
- All strategies discussed (abstract, concrete)
- All cost functions evaluated (bmc-cost, ast-size, prefer-read, prefer-write, prefer-constants)
- Complete source code (no proprietary components)
- Benchmark runner to reproduce all experiments

#### 4. Runnability

**Can the software be executed successfully and can data be accessed and manipulated?**

**YES.** Multiple execution modes:

1. **Direct CLI**: `cargo run -- --filename <file> [options]`

   Exact `select(store(A, i, v), i)` preprocessing is disabled by default. Enable
   it explicitly with `--preprocess-exact-read-after-write`.
   Recurrent-product abstraction is opt-in via `--abstract-recurrent-products`.
   Guarded read consequences are opt-in via `--guarded-read-updates` (VMT abstract
   strategy). For a guarded write `g => A' = store(A, i, v)`, this derives
   `g => read(A', j) = ite(j = i, v, read(A, j))` at indices found in the
   property and transitions, plus direct write-index equalities. It preserves
   the action guard and adds only consequences of the transition and array theory.
   Most schemas are added lazily when the current model violates them, in batches
   bounded by `--candidate-winners-per-group`. The recovered conservative planner
   skips nonlinear write values and eagerly installs a small subset of consequences
   for expensive read/arithmetic values. With the flag absent, no guarded schemas
   are planned or evaluated. Garden accepts `guarded_read_updates: true` on an
   individual configuration or parameter matrix and records it in run names/results.
   Unsupported input modes, theories, and strategies are rejected. Garden rejects
   selected matrices that enable this option for concrete or quantified strategies
   before launching benchmarks; put those baselines in separate configurations.

   Example: `target/release/yardbird -f examples/distributed_protocols/german/german.vmt
   -d 20 --candidate-winners-per-group 16 --property-check-mode assumptions
   --guarded-read-updates`.

2. **Benchmark Suite**: `garden --config <yaml> --matrix <name>`

All benchmarks are accessible VMT files in `examples/`. Results are output as:

- Human-readable logs to stdout
- Structured JSON for automated processing
- Compatible with graphics generation pipeline

### Reusable Badge Criteria

#### 1. License for Reuse

**Does the artifact have a license allowing reuse and repurposing?**

**YES.** This project is licensed under the **MIT License** (see `LICENSE` file), which allows:

**Special provision for artifact evaluation:**
The `LICENSE` file includes an explicit addendum granting artifact evaluation committees the right to download, execute, modify, and redistribute the artifact for evaluation purposes.

All dependencies are also permissively licensed:

- Rust standard library: MIT/Apache-2.0
- Z3: MIT
- egg (e-graphs): MIT

#### 2. Dependencies Documentation

**Are all dependencies and libraries well documented and up to date?**

**YES.** Complete dependency documentation:

**System Dependencies:**

- Rust 1.89.0 (specified in `rust-toolchain.toml`)
- Z3 SMT solver 4.15.2+ (any modern version compatible)
- libclang-dev (for Z3 bindings)
- Standard build tools (gcc/clang, cmake)

**Rust Dependencies:** (all pinned in `Cargo.lock`)

- `z3 = "0.8"` - Z3 solver bindings
- `egg = "0.9"` - E-graph library for term rewriting
- Full list in `Cargo.toml`

#### 3. Usage Beyond the Paper

**Does the README explain how the artifact can be used beyond the paper?**

**YES.** Multiple extension points:

**1. Verify New Programs:**

```bash
# Create your own VMT file describing a transition system
# Run yardbird on it
cargo run --release -- --filename my_program.vmt --depth 20
```

**2. Add New Cost Functions:**

Implement `egg::CostFunction` and `YardbirdCostFunction` under
`src/policy/term_selection/`. Policies for the shared `TermLanguage` also implement
`TermCostFactory`, which receives `TermCostContext` and the policy configuration.
Array-specific scoring belongs in `src/policy/term_selection/array/`.

Example: `src/policy/term_selection/array/ast_size.rs` shows a simple implementation.
Register the cost function in `src/lib.rs` to expose it through `--cost-function`.

**3. Extend with New Strategies:**

Add to `src/strategies/` following the pattern in `abstract.rs` or `array_concrete.rs`. Strategies coordinate:

- SMT problem construction
- Incremental solving
- Abstraction refinement

**4. Benchmark New Tool Configurations:**

Create custom YAML configs in `garden/`:

```yaml
parameter_matrices:
  my_experiment:
    depths: [10, 20, 30]
    strategies: ["my-new-strategy"]
    cost_functions: ["my-cost-function"]
    timeout_seconds: 60
```

Run with: `garden --config my_config.yaml --matrix my_experiment`

**5. Integration with Other Tools:**

- Use `--print-vmt` to output abstracted transition systems
- We can dump the solver state to SMTLIB2 at any time during execution, giving us the
  ability to use other solvers or tools.

#### 4. Documented Interfaces and Open Source

**Does the artifact provide documented interfaces for extensions, or is it open source?**

**YES, both:**

1. **Open Source**: Complete source code available, no proprietary components

2. **Documented Extension Interfaces:**

   - **Cost Functions**: `YardbirdCostFunction` and `TermCostFactory` in `src/policy/term_selection/mod.rs`
   - **Strategies**: Pattern established in `src/strategies/`
   - **Output Formats**: JSON schema in `garden/src/main.rs`
   - **VMT Parsing**: Public API in `smt2parser/`

#### 5. Cross-Environment Usage

**Can the artifact be used in different environments (different systems, outside VM)?**

**YES.**

- Z3 is available on all major platforms and available through a python package with necessary header files
- Rust provides consistent cross-platform builds
- VMT files are platform-independent text files
- No OS-specific system calls or dependencies

# Running Example

`cargo run -- --filename examples/array/array_copy.vmt`

# IC3IA

If `ic3ia` binary is located in your system PATH, you can run

```
cargo run -- --filename examples/array/array_copy.vmt --invoke-ic3ia --print-vmt
```

This gives you the IC3IA output on the decorated transition system generated by yardbird.

# Performance Sampling

We've found that using `samply` is a nice way to find out where yardbird is spending time.
Unsurprisingly, it spends a lot of time making Z3 calls, but we've still been able to get some
speedups by looking at the callgraphs graphs and heatmaps.

### If you don't have `samply` installed already

- `cargo install --locked samply`

### Running `yardbird` with `samply`

- `cargo build`

- `samply record ./target/debug/yardbird --filename examples/array/array_copy.vmt`

## Building on Linux

I encountered the following error when building on a Linux machine:

```
error: failed to run custom build command for `z3-sys v0.8.1`

Caused by:
  process didn't exit successfully: `/home/cole/Documents/yardbird/target/debug/build/z3-sys-6ba06f331cb40b8a/build-script-build` (exit status: 101)
  --- stdout
  cargo:rerun-if-changed=build.rs
  cargo:rerun-if-env-changed=Z3_SYS_Z3_HEADER
  cargo:rerun-if-changed=wrapper.h
  cargo:rerun-if-env-changed=TARGET
  cargo:rerun-if-env-changed=BINDGEN_EXTRA_CLANG_ARGS_x86_64-unknown-linux-gnu
  cargo:rerun-if-env-changed=BINDGEN_EXTRA_CLANG_ARGS_x86_64_unknown_linux_gnu
  cargo:rerun-if-env-changed=BINDGEN_EXTRA_CLANG_ARGS

  --- stderr

  thread 'main' panicked at /home/cole/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/bindgen-0.66.1/lib.rs:604:31:
  Unable to find libclang: "couldn't find any valid shared libraries matching: ['libclang.so', 'libclang-*.so', 'libclang.so.*', 'libclang-*.so.*'], set the `LIBCLANG_PATH` environment variable to a path where one of these files can be found (invalid: [])"
  note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace

```

This was resolved by running:

```
sudo apt install libclang-dev
```
