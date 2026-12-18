from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
from typing import Optional

SOLVER_INSTANCE_STATS = [
    "array ax1",
    "array ax2",
    "array ext ax",
    "quant instantiations",
]
SOLVED_RESULT_TYPES = {"Success", "_FoundProof"}
JSON_READ_CHUNK_SIZE = 1024 * 1024

GUIDED_SETTINGS_SECTION = {
    "llm-one-shot": "llm",
    "llm": "llm",
    "symbolic-llm": "llm",
    "one-shot": "decision_model",
    "conditional-binding": "decision_model",
    "random-instantiation": "random",
}


def guided_configuration(entry: dict) -> dict:
    """Keep active policy settings, excluding per-example logs and billing rates."""
    section = GUIDED_SETTINGS_SECTION.get(entry.get("policy"))
    settings = {
        key: value
        for key, value in (entry.get(section) or {}).items()
        if value is not None
        and not key.endswith("_log")
        and key != "pricing"
        and "_usd_per_million" not in key
    }
    return {section: settings} if settings else {}


def _slug(value: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", value.lower()).strip("-")


def hybrid_ownership(strategy, theory):
    return strategy == "abstract" and theory in ("array", "quantifiers")


@dataclass
class BenchmarkResult:
    """Represents a single benchmark result with strategy outcomes"""

    example_name: str
    strategy: str
    cost_function: Optional[str]
    runtime_ms: float
    depth: int
    result_type: str
    success: bool
    used_instantiations: int
    num_checks: int
    egraph_builder: Optional[str] = None
    solver: Optional[str] = None
    instantiation_ranker: Optional[str] = None
    candidate_winners_per_group: Optional[int] = None
    property_check_mode: Optional[str] = None
    instantiation_strategy: Optional[str] = None
    preprocess_exact_read_after_write: Optional[bool] = None
    abstract_recurrent_products: Optional[bool] = None
    guarded_read_updates: Optional[bool] = None
    synthesis_trigger: Optional[str] = None
    synthesis_guard_policy: Optional[str] = None
    synthesis_after: Optional[int] = None
    synthesis_refinement_limit_window: Optional[int] = None
    synthesis_repeated_pattern_threshold: Optional[int] = None
    solver_time_s: float = 0.0  # Time spent in Z3 solver (seconds)
    total_conflicts: Optional[float] = None
    solver_stats: dict[str, float] = field(default_factory=dict)
    run_progress: Optional[dict] = None
    policy: Optional[str] = None
    no_guided_fallback: Optional[bool] = None
    guidance_schedule: Optional[str] = None
    guidance_work: Optional[int] = None
    source_tuple_work: Optional[int] = None
    guidance_transition_order: Optional[str] = None
    guidance_action_requirements: Optional[str] = None
    prefer_axioms: Optional[bool] = None

    timeout_ms: Optional[float] = None
    guided_settings: dict = field(default_factory=dict)
    report_label: Optional[str] = None
    theory: str = "auto"
    # Older VMT runs recorded per-depth counts only in the final UNSAT events.
    unsat_instantiation_totals: dict[int, int] = field(default_factory=dict)

    # Native solver counters from completed checks in pre-checkpoint result files.
    native_unsat_snapshots: dict[int, dict] = field(default_factory=dict)
    native_terminal_snapshot: dict | None = None

    @property
    def uses_native_counts(self) -> bool:
        return self.strategy == "concrete" or hybrid_ownership(
            self.strategy, self.theory
        )

    def plot_runtime_ms(self) -> float:
        """Use the recorded limit for timeouts, elapsed time for other outcomes."""
        if self.result_type == "Timeout" and self.timeout_ms is not None:
            return self.timeout_ms
        return self.runtime_ms

    def has_extended_configuration(self) -> bool:
        return self.theory != "auto" or any(
            value is not None
            for value in (
                self.policy,
                self.guidance_schedule,
                self.guidance_work,
                self.source_tuple_work,
                self.guidance_transition_order,
                self.guidance_action_requirements,
                self.prefer_axioms,
                self.instantiation_ranker,
                self.candidate_winners_per_group,
                self.property_check_mode,
                self.instantiation_strategy,
                self.preprocess_exact_read_after_write,
                self.abstract_recurrent_products,
                self.guarded_read_updates,
                (
                    self.synthesis_trigger
                    if self.synthesis_trigger not in {None, "off"}
                    else None
                ),
                self.synthesis_after,
                self.synthesis_refinement_limit_window,
                self.synthesis_repeated_pattern_threshold,
            )
        )

    def get_configuration(self) -> dict[str, object]:
        return {
            **self.guided_settings,
            "theory": self.theory,
            "policy": self.policy,
            "no_guided_fallback": self.no_guided_fallback,
            "guidance_schedule": self.guidance_schedule,
            "guidance_work": self.guidance_work,
            "source_tuple_work": self.source_tuple_work,
            "guidance_transition_order": self.guidance_transition_order,
            "guidance_action_requirements": self.guidance_action_requirements,
            "prefer_axioms": self.prefer_axioms,
            "solver": self.solver,
            "strategy": self.strategy,
            "cost_function": self.cost_function,
            "depth": self.depth,
            "egraph_builder": self.egraph_builder,
            "instantiation_ranker": self.instantiation_ranker,
            "candidate_winners_per_group": self.candidate_winners_per_group,
            "property_check_mode": self.property_check_mode,
            "instantiation_strategy": self.instantiation_strategy,
            "preprocess_exact_read_after_write": (
                self.preprocess_exact_read_after_write
            ),
            "abstract_recurrent_products": self.abstract_recurrent_products,
            "guarded_read_updates": self.guarded_read_updates,
            "synthesis_trigger": self.synthesis_trigger,
            "synthesis_guard_policy": self.synthesis_guard_policy,
            "synthesis_after": self.synthesis_after,
            "synthesis_refinement_limit_window": (
                self.synthesis_refinement_limit_window
            ),
            "synthesis_repeated_pattern_threshold": (
                self.synthesis_repeated_pattern_threshold
            ),
        }

    def get_strategy_id(self) -> str:
        if self.strategy == "abstract" and self.cost_function:
            strategy_id = f"{self.strategy}_{self.cost_function}"
            if self.has_extended_configuration():
                components: list[tuple[str, object | None]] = [
                    ("theory", self.theory if self.theory != "auto" else None),
                    ("policy", self.policy),
                    (
                        "fallback",
                        None
                        if self.no_guided_fallback is None
                        else "disabled"
                        if self.no_guided_fallback
                        else "ordinary",
                    ),
                    ("guidance", self.guidance_schedule),
                    ("work", self.guidance_work),
                    ("tuple-work", self.source_tuple_work),
                    ("transition", self.guidance_transition_order),
                    ("requirements", self.guidance_action_requirements),
                    ("prefer-axioms", self.prefer_axioms),
                    ("solver", self.solver),
                    ("depth", self.depth),
                    ("egraph", self.egraph_builder),
                    ("ranker", self.instantiation_ranker),
                    ("winners", self.candidate_winners_per_group),
                    ("property", self.property_check_mode),
                    ("instantiation", self.instantiation_strategy),
                    (
                        "preprocess",
                        ("on" if self.preprocess_exact_read_after_write else "off"),
                    ),
                    (
                        "recurrent-products",
                        "on" if self.abstract_recurrent_products else "off",
                    ),
                    (
                        "guarded-read-updates",
                        "on" if self.guarded_read_updates else None,
                    ),
                    (
                        "synthesis",
                        self.synthesis_trigger
                        if self.synthesis_trigger not in {None, "off"}
                        else None,
                    ),
                    (
                        "guard",
                        self.synthesis_guard_policy
                        if self.synthesis_trigger not in {None, "off"}
                        else None,
                    ),
                    ("synthesis-after", self.synthesis_after),
                    (
                        "synthesis-limit-window",
                        self.synthesis_refinement_limit_window,
                    ),
                    (
                        "synthesis-repeat-threshold",
                        self.synthesis_repeated_pattern_threshold,
                    ),
                ]
                suffix = "__".join(
                    f"{name}-{_slug(str(value))}"
                    for name, value in components
                    if value is not None
                )
                if self.guided_settings:
                    # Bound filenames while preserving all active policy settings.
                    encoded = json.dumps(
                        self.guided_settings, sort_keys=True, separators=(",", ":")
                    )
                    digest = hashlib.sha256(encoded.encode()).hexdigest()[:16]
                    suffix += f"__guided-{digest}"
                return f"{strategy_id}__{suffix}"
            if self.egraph_builder and self.egraph_builder != "full":
                strategy_id = f"{strategy_id}_{self.egraph_builder}"
            return strategy_id
        if self.strategy == "concrete":
            components: list[tuple[str, object | None]] = [
                ("solver", self.solver),
                ("depth", self.depth),
                ("property", self.property_check_mode),
            ]
            suffix = "__".join(
                f"{name}-{_slug(str(value))}"
                for name, value in components
                if value is not None
            )
            return f"{self.strategy}__{suffix}" if suffix else self.strategy
        if self.strategy == "abstract-with-quantifiers" and self.solver == "cvc5":
            return f"{self.strategy}__solver-cvc5"
        return self.strategy

    def get_display_name(self) -> str:
        if self.report_label is not None:
            return self.report_label
        if self.strategy == "concrete":
            name = f"{(self.solver or 'z3').upper()} Array Theory"
            if not self.property_check_mode and self.solver in {None, "z3"}:
                return name
            if self.depth:
                name = f"{name} d{self.depth}"
            details = []
            property_names = {
                "scoped": "scoped",
                "assumptions": "assuming",
            }
            if self.property_check_mode:
                details.append(
                    property_names.get(
                        self.property_check_mode,
                        self.property_check_mode.replace("-", " "),
                    )
                )
            if details:
                name = f"{name} [{', '.join(details)}]"
            return name
        elif self.strategy == "abstract-with-quantifiers":
            if self.solver == "cvc5":
                return "CVC5 Quantified Axioms"
            return "Z3 MBQI"
        elif self.strategy == "abstract":
            display_names = {
                "bmc-cost": "BMC Cost",
                "symbol-cost": "BMC Cost",
                "a-s-t-size": "AST Size",
                "ast-size": "AST Size",
                "adaptive-cost": "Adaptive Cost",
                "split-cost": "Split Cost",
                "prefer-read": "Prefer Read",
                "prefer-write": "Prefer Write",
                "prefer-constants": "Prefer Constants",
                "logistic-regression": "Logistic Regression",
                "index-aware-cost": "Index-Aware Cost",
            }
            name = display_names.get(
                self.cost_function,
                self.cost_function.replace("-", " ").title()
                if self.cost_function
                else "Abstract",
            )
            if self.has_extended_configuration():
                if self.depth:
                    name = f"{name} d{self.depth}"
                details = []
                if self.policy:
                    details.append(self.policy)
                llm = self.guided_settings.get("llm", {})
                if llm.get("llm_model"):
                    details.append(llm["llm_model"])
                if llm.get("llm_reasoning_effort"):
                    details.append(llm["llm_reasoning_effort"])
                decision = self.guided_settings.get("decision_model", {})
                if decision.get("jev_model"):
                    details.append(decision["jev_model"])
                random = self.guided_settings.get("random", {})
                if "random_samples" in random:
                    details.append(f"samples={random['random_samples']}")
                if "random_seed" in random:
                    details.append(f"seed={random['random_seed']}")
                if self.no_guided_fallback is not None:
                    details.append(
                        "strict" if self.no_guided_fallback else "ordinary fallback"
                    )
                if self.theory != "auto":
                    details.append(f"theory={self.theory}")
                if self.guidance_work is not None:
                    details.append(f"work={self.guidance_work}")
                if self.source_tuple_work is not None:
                    details.append(f"tuple work={self.source_tuple_work}")
                if self.guidance_transition_order is not None:
                    details.append(self.guidance_transition_order)
                if self.guidance_action_requirements is not None:
                    details.append(f"requirements={self.guidance_action_requirements}")
                if self.prefer_axioms is not None:
                    details.append(
                        "axioms first" if self.prefer_axioms else "default axiom order"
                    )
                if self.guidance_schedule:
                    details.append(self.guidance_schedule)
                if self.solver and self.solver != "z3":
                    details.append(self.solver.upper())
                egraph_names = {
                    "full": "full",
                    "source-then-full": "source/full",
                    "cone-then-full": "cone/full",
                }
                if self.egraph_builder:
                    details.append(
                        egraph_names.get(
                            self.egraph_builder,
                            self.egraph_builder.replace("-", " "),
                        )
                    )
                ranker_names = {
                    "prefer-source": "source rank",
                    "term-cost": "term rank",
                }
                if self.instantiation_ranker:
                    details.append(
                        ranker_names.get(
                            self.instantiation_ranker,
                            self.instantiation_ranker.replace("-", " "),
                        )
                    )
                if self.candidate_winners_per_group is not None:
                    details.append(f"N={self.candidate_winners_per_group}")
                property_names = {
                    "scoped": "scoped",
                    "assumptions": "assuming",
                }
                if self.property_check_mode:
                    details.append(
                        property_names.get(
                            self.property_check_mode,
                            self.property_check_mode.replace("-", " "),
                        )
                    )
                if (
                    self.instantiation_strategy
                    and self.instantiation_strategy != "full-unroll"
                ):
                    details.append(self.instantiation_strategy.replace("-", " "))
                if self.preprocess_exact_read_after_write:
                    details.append("exact R/W")
                if self.guarded_read_updates:
                    details.append("guarded read updates")
                if self.abstract_recurrent_products:
                    details.append("recurrent products")
                if self.synthesis_trigger not in {None, "off"}:
                    details.append(f"aux {self.synthesis_trigger.replace('-', ' ')}")
                    if self.synthesis_guard_policy:
                        details.append(
                            f"{self.synthesis_guard_policy.replace('-', ' ')} guard"
                        )
                if self.synthesis_after is not None:
                    details.append(f"aux after {self.synthesis_after}")
                if self.synthesis_refinement_limit_window is not None:
                    details.append(
                        f"aux limit window {self.synthesis_refinement_limit_window}"
                    )
                if self.synthesis_repeated_pattern_threshold is not None:
                    details.append(
                        "aux repeat threshold "
                        f"{self.synthesis_repeated_pattern_threshold}"
                    )
                if details:
                    name = f"{name} [{', '.join(details)}]"
                return name
            if self.egraph_builder and self.egraph_builder != "full":
                name = f"{name} + {self.egraph_builder.replace('-', ' ').title()}"
            return name
        else:
            return self.strategy.replace("-", " ").title()

    def get_plot_style(self) -> Optional[str]:
        """Return a semantic PGFPlots style for an ablation configuration."""
        if self.strategy != "abstract" or not self.has_extended_configuration():
            return None
        if self.policy in {
            "one-shot",
            "conditional-binding",
            "llm-one-shot",
            "llm",
            "symbolic-llm",
        }:
            color = (
                "softPurple"
                if self.policy in {"llm-one-shot", "llm", "symbolic-llm"}
                else "softGreen"
            )
            line = "densely dashed" if self.no_guided_fallback is False else "solid"
            return f"color={color}, very thick, {line}, mark=none"
        if self.instantiation_ranker == "term-cost":
            return "color=black, very thick, solid, mark=none"

        winner_colors = {
            1: "softBlue",
            4: "softGreen",
            16: "softOrange",
            48: "softPurple",
        }
        color = winner_colors.get(self.candidate_winners_per_group, "softTeal")
        if self.egraph_builder in {"source-then-full", "cone-then-full"}:
            line = "densely dashed"
        else:
            line = "solid"
        marker = (
            "mark=*, mark repeat=12, mark size=1.1pt"
            if self.property_check_mode == "assumptions"
            else "mark=none"
        )
        return f"color={color}, {line}, {marker}"


def iter_benchmark_entries(json_path: Path):
    """Yield Garden benchmark entries without retaining the complete JSON file."""
    decoder = json.JSONDecoder()
    marker = re.compile(r'"benchmarks"\s*:\s*\[')

    with json_path.open(encoding="utf-8") as input_file:
        buffer = ""
        while True:
            match = marker.search(buffer)
            if match is not None:
                buffer = buffer[match.end() :]
                break
            chunk = input_file.read(JSON_READ_CHUNK_SIZE)
            if not chunk:
                raise ValueError(f"No benchmarks array found in {json_path}")
            buffer += chunk
            if len(buffer) > JSON_READ_CHUNK_SIZE * 2:
                buffer = buffer[-JSON_READ_CHUNK_SIZE * 2 :]

        reached_eof = False
        while True:
            buffer = buffer.lstrip()
            if buffer.startswith("]"):
                return
            if buffer.startswith(","):
                buffer = buffer[1:].lstrip()

            try:
                entry, end = decoder.raw_decode(buffer)
            except json.JSONDecodeError as error:
                if reached_eof:
                    raise ValueError(
                        f"Invalid or truncated benchmarks array in {json_path}"
                    ) from error
                chunk = input_file.read(JSON_READ_CHUNK_SIZE)
                if chunk:
                    buffer += chunk
                else:
                    reached_eof = True
                continue

            if not isinstance(entry, dict):
                raise ValueError(f"Invalid benchmark entry in {json_path}")
            yield entry
            buffer = buffer[end:]


def group_benchmark_results(
    results: list[BenchmarkResult],
) -> tuple[dict[str, dict[str, BenchmarkResult]], set[str]]:
    """Group results while rejecting configuration-identity collisions."""
    grouped: dict[str, dict[str, BenchmarkResult]] = {}
    strategy_keys: set[str] = set()
    for result in results:
        strategy_id = result.get_strategy_id()
        strategies = grouped.setdefault(result.example_name, {})
        if strategy_id in strategies:
            raise ValueError(
                "Duplicate benchmark/configuration pair: "
                f"{result.example_name} / {strategy_id}"
            )
        strategies[strategy_id] = result
        strategy_keys.add(strategy_id)
    return grouped, strategy_keys


def successful_payload(full_entry: dict, success: bool) -> dict:
    if not success:
        return {}
    result = full_entry.get("result", {})
    for result_type in SOLVED_RESULT_TYPES:
        payload = result.get(result_type)
        if isinstance(payload, dict):
            return payload
    return {}


def compute_axiom_instantiations(full_entry: dict, strategy: str, success: bool) -> int:
    """Compute axiom instantiations for a benchmark result"""
    if not success:
        return 10000000  # Large penalty for unsuccessful results
    entry = successful_payload(full_entry, success)
    if strategy == "abstract":
        installed = int(entry.get("total_instantiations_added") or 0)
        if hybrid_ownership(strategy, full_entry.get("theory")):
            stats = entry.get("solver_statistics", {}).get("stats", {})
            # Per-depth measurements are from the primary solver session.
            installed += sum(int(stats.get(key, 0)) for key in SOLVER_INSTANCE_STATS)
        return installed
    elif strategy in {"concrete", "abstract-with-quantifiers"}:
        # Native solving can instantiate source quantifiers as well as array
        # axioms. Prefer aggregated counters, without also adding their aliases.
        stats = entry.get("solver_statistics", {}).get("stats", {})
        count = 0
        for stat in SOLVER_INSTANCE_STATS:
            value = stats.get(f"total.{stat}", stats.get(stat, 0))
            try:
                count += int(value)
            except (ValueError, TypeError):
                pass
        return count

    raise ValueError(f"Unknown strategy: {strategy}")


def find_num_checks(full_entry: dict, strategy: str, success: bool) -> int:
    """Compute axiom instantiations for a benchmark result"""
    if not success:
        return 10000000  # Large penalty for unsuccessful results
    entry = successful_payload(full_entry, success)
    try:
        stats = entry["solver_statistics"]["stats"]
        return int(stats.get("total.num checks", stats.get("num checks")) or 0)
    except (KeyError, ValueError, TypeError):
        return 0


def extract_solver_time(full_entry: dict, success: bool) -> float:
    """Extract solver time from benchmark result (in seconds)"""
    if not success:
        return 0.0
    try:
        entry = successful_payload(full_entry, success)
        stats = entry["solver_statistics"]["stats"]
        solver_time = stats.get("total_solver_time", stats.get("solver_time", 0.0))
        return float(solver_time)
    except (KeyError, ValueError, TypeError):
        return 0.0


def extract_total_conflicts(full_entry: dict, success: bool) -> Optional[float]:
    """Extract the solver's cumulative conflict count for a solved benchmark."""
    if not success:
        return None
    try:
        entry = successful_payload(full_entry, success)
        stats = entry["solver_statistics"]["stats"]
        conflicts = stats.get("total.conflicts", stats.get("conflicts"))
        return float(conflicts) if conflicts is not None else None
    except (KeyError, ValueError, TypeError):
        return None


def extract_solver_stats(full_entry: dict, success: bool) -> dict[str, float]:
    """Extract all numeric Z3 statistics for later paired diagnostics."""
    if not success:
        return {}

    try:
        stats = successful_payload(full_entry, success)["solver_statistics"]["stats"]
    except (KeyError, TypeError):
        return {}

    numeric_stats: dict[str, float] = {}
    for key, value in stats.items():
        if isinstance(value, bool):
            continue
        try:
            numeric_stats[str(key)] = float(value)
        except (ValueError, TypeError):
            continue
    for key, value in list(numeric_stats.items()):
        if key.startswith("total."):
            numeric_stats[key.removeprefix("total.")] = value
    return numeric_stats


class BenchmarkParser:
    """Parser for benchmark JSON results"""

    def __init__(self, json_paths: list[Path]):
        self.all_results = []

        for json_path in json_paths:
            for benchmark in iter_benchmark_entries(json_path):
                example_full = benchmark["example"]
                example_name = self._extract_clean_example_name(example_full)

                for result_entry in benchmark.get("result", []):
                    result = self._parse_single_result(example_name, result_entry)
                    if result:
                        self.all_results.append(result)

    def _extract_clean_example_name(self, full_name: str) -> str:
        """Extract clean example name from full config-prefixed name"""
        if not full_name.startswith("examples/") and "_examples/" in full_name:
            return "examples/" + full_name.split("_examples/", 1)[1]
        return full_name

    def _parse_single_result(
        self, example_name: str, result_entry: dict
    ) -> Optional[BenchmarkResult]:
        """Parse a single strategy result"""
        strategy = result_entry.get("strategy", "unknown")
        cost_function = result_entry.get("cost_function")
        egraph_builder = result_entry.get("egraph_builder")
        solver = result_entry.get("solver")
        instantiation_ranker = result_entry.get("instantiation_ranker")
        candidate_winners_per_group = result_entry.get("candidate_winners_per_group")
        property_check_mode = result_entry.get("property_check_mode")
        instantiation_strategy = result_entry.get("instantiation_strategy")
        preprocess_exact_read_after_write = (
            result_entry.get("preprocess_exact_read_after_write")
            if "preprocess_exact_read_after_write" in result_entry
            else None
        )
        abstract_recurrent_products = (
            result_entry.get("abstract_recurrent_products")
            if "abstract_recurrent_products" in result_entry
            else None
        )
        auxiliary_synthesis = result_entry.get("auxiliary_synthesis", {})
        synthesis_trigger = auxiliary_synthesis.get("trigger")
        synthesis_guard_policy = auxiliary_synthesis.get("guard_policy")
        synthesis_after = auxiliary_synthesis.get("manual_after")
        synthesis_refinement_limit_window = auxiliary_synthesis.get(
            "refinement_limit_window"
        )
        synthesis_repeated_pattern_threshold = auxiliary_synthesis.get(
            "repeated_pattern_threshold"
        )
        runtime_ms = result_entry.get("run_time", 0)
        depth = result_entry.get("depth", 0)

        result_data = result_entry.get("result", {})
        result_type = list(result_data.keys())[0] if result_data else "Unknown"
        payload = result_data.get(result_type)
        run_progress = result_entry.get("run_progress")
        if run_progress is None and isinstance(payload, dict):
            run_progress = payload.get("run_progress")

        success = result_type in SOLVED_RESULT_TYPES

        used_instantiations = compute_axiom_instantiations(
            result_entry, strategy, success
        )
        solver_time = extract_solver_time(result_entry, success)
        total_conflicts = extract_total_conflicts(result_entry, success)
        solver_stats = extract_solver_stats(result_entry, success)

        return BenchmarkResult(
            theory=result_entry.get("theory", "auto"),
            guided_settings=guided_configuration(result_entry),
            policy=result_entry.get("policy"),
            no_guided_fallback=(
                result_entry.get("no_guided_fallback")
                if result_entry.get("policy") in GUIDED_SETTINGS_SECTION
                else None
            ),
            guidance_schedule=result_entry.get("guidance_schedule"),
            guidance_work=result_entry.get("guidance_work"),
            source_tuple_work=result_entry.get("source_tuple_work"),
            guidance_transition_order=result_entry.get("guidance_transition_order"),
            guidance_action_requirements=result_entry.get(
                "guidance_action_requirements"
            ),
            prefer_axioms=result_entry.get("prefer_axioms"),
            run_progress=run_progress,
            unsat_instantiation_totals={
                event["bmc_depth"]: event["total_instantiations_added"]
                for event in (payload.get("unsat_events") or [])
                if event.get("bmc_depth") is not None
                and event.get("total_instantiations_added") is not None
            }
            if isinstance(payload, dict)
            else {},
            native_unsat_snapshots={
                event["bmc_depth"]: {
                    key: event["solver_stats_snapshot"].get(key, 0)
                    for key in SOLVER_INSTANCE_STATS
                }
                for event in (payload.get("unsat_events") or [])
                if event.get("bmc_depth") is not None
                and event.get("solver_stats_snapshot")
            }
            if isinstance(payload, dict)
            else {},
            native_terminal_snapshot=(
                (payload.get("solver_statistics") or {}).get("stats")
                if isinstance(payload, dict)
                and (run_progress or {}).get("termination_reason") == "solver_unknown"
                and (run_progress or {}).get("last_completed_action") == "check"
                else None
            ),
            example_name=example_name,
            strategy=strategy,
            cost_function=cost_function,
            egraph_builder=egraph_builder,
            solver=solver,
            instantiation_ranker=instantiation_ranker,
            candidate_winners_per_group=candidate_winners_per_group,
            property_check_mode=property_check_mode,
            instantiation_strategy=instantiation_strategy,
            preprocess_exact_read_after_write=preprocess_exact_read_after_write,
            abstract_recurrent_products=abstract_recurrent_products,
            guarded_read_updates=result_entry.get("guarded_read_updates"),
            synthesis_trigger=synthesis_trigger,
            synthesis_guard_policy=synthesis_guard_policy,
            synthesis_after=synthesis_after,
            synthesis_refinement_limit_window=synthesis_refinement_limit_window,
            synthesis_repeated_pattern_threshold=(synthesis_repeated_pattern_threshold),
            timeout_ms=payload if result_type == "Timeout" else None,
            runtime_ms=runtime_ms,
            depth=depth,
            result_type=result_type,
            success=success,
            used_instantiations=used_instantiations,
            num_checks=find_num_checks(result_entry, strategy, success),
            solver_time_s=solver_time,
            total_conflicts=total_conflicts,
            solver_stats=solver_stats,
        )
