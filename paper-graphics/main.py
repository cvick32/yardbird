from pathlib import Path
import argparse
import hashlib
from datetime import datetime

from src.benchmark_parsing import BenchmarkParser, group_benchmark_results
from src.unique_solves import unique_solves
from src.data_generators import (
    RuntimeScatterPlotGenerator,
    CactusPlotGenerator,
    SolverCheckCactusPlotGenerator,
    SolverRuntimeCactusPlotGenerator,
    InstantiationScatterPlotGenerator,
    InstCactusPlotGenerator,
    ConflictCactusPlotGenerator,
    SolverStatRatioPlotGenerator,
    RuntimeBoundaryPlotGenerator,
    ABSTRACT_BETTER_COLOR,
    Z3_BETTER_COLOR,
    EQUAL_COLOR,
)
from src.tikz_generators import (
    ScatterPlotTikzGenerator,
    CactusPlotTikzGenerator,
    InstCactusPlotTikzGenerator,
    ConflictCactusPlotTikzGenerator,
    TableTikzGenerator,
)


SOLVER_STAT_PLOTS = (
    ("conflicts", "Conflicts", "conflicts"),
    ("decisions", "Decisions", "decisions"),
    ("propagations", "Propagations", "propagations"),
    ("added eqs", "Added Equalities", "added_equalities"),
    ("rlimit count", "Resource-Limit Count", "rlimit_count"),
    ("mk clause", "Clauses Created", "clauses_created"),
    ("mk bool var", "Boolean Variables Created", "bool_vars_created"),
)


def choose_baseline_strategy(strategy_keys):
    """Pick the most useful available baseline for generated comparisons."""
    concrete_assumptions = sorted(
        strategy_key
        for strategy_key in strategy_keys
        if strategy_key.startswith("concrete__")
        and "__property-assumptions" in strategy_key
    )
    if concrete_assumptions:
        return concrete_assumptions[0]

    concrete_scoped = sorted(
        strategy_key
        for strategy_key in strategy_keys
        if strategy_key.startswith("concrete__") and "__property-scoped" in strategy_key
    )
    if concrete_scoped:
        return concrete_scoped[0]

    concrete_configurations = sorted(
        strategy_key
        for strategy_key in strategy_keys
        if strategy_key.startswith("concrete__")
    )
    if concrete_configurations:
        return concrete_configurations[0]

    preferred_baselines = [
        "concrete",
        "abstract_bmc-cost",
        "abstract_symbol-cost",
    ]
    for strategy_key in preferred_baselines:
        if strategy_key in strategy_keys:
            return strategy_key
    legacy_policy = [
        strategy_key
        for strategy_key in strategy_keys
        if strategy_key.startswith("abstract_bmc-cost__")
        and "__egraph-full" in strategy_key
        and "__ranker-term-cost" in strategy_key
        and "__winners-1" in strategy_key
        and "__property-scoped" in strategy_key
        and "__instantiation-full-unroll" in strategy_key
        and "__preprocess-off" in strategy_key
    ]
    if legacy_policy:
        return sorted(legacy_policy)[0]
    return sorted(strategy_keys)[0] if strategy_keys else None


def display_name_for_strategy(grouped, strategy_key):
    for strategies in grouped.values():
        if strategy_key in strategies:
            return strategies[strategy_key].get_display_name()
    return strategy_key


def strategy_artifact_key(strategy_key: str) -> str:
    """Bound filenames without changing configuration identities or plot labels."""
    encoded = strategy_key.encode("utf-8")
    # Leave room for figure prefixes, .cropped.pdf, and tempfile random suffixes
    # within the common 255-byte filename-component limit.
    if len(encoded) <= 128:
        return strategy_key
    digest = hashlib.sha256(encoded).hexdigest()[:16]
    prefix = encoded[:111].decode("utf-8", errors="ignore")
    return f"{prefix}-{digest}"


def generate_figures(
    grouped,
    strategy_keys,
    all_results,
    output_dir,
    *,
    include_pairwise=True,
    full=True,
):
    """Generate all figures and save to output directory

    Args:
        grouped: Grouped benchmark results by example
        strategy_keys: Set of all strategy keys found in results
        all_results: List of all benchmark results (for cactus plot)
        output_dir: Directory to save generated figures
    """
    output_dir.mkdir(parents=True, exist_ok=True)

    print(f"Available strategies: {sorted(strategy_keys)}")
    baseline_strategy = choose_baseline_strategy(strategy_keys)
    if baseline_strategy is None:
        print("No strategies available; skipping figure generation")
        return
    baseline_display_name = display_name_for_strategy(grouped, baseline_strategy)
    print(f"Using baseline strategy: {baseline_strategy} ({baseline_display_name})")

    if full:
        # Generate all-benchmarks table (every benchmark × every strategy with solve times)
        print(f"\n{'=' * 60}")
        print("Generating all-benchmarks solve time table")
        print(f"{'=' * 60}")

        all_benchmarks_table = TableTikzGenerator.generate_all_benchmarks_table(
            grouped,
            strategy_keys,
            baseline_strategy=baseline_strategy,
        )
        all_benchmarks_file = output_dir / "all_benchmarks_table.tex"
        all_benchmarks_file.write_text(all_benchmarks_table)
        print(f"  Saved: {all_benchmarks_file}")

        # Generate summary statistics table for all strategies
        print(f"\n{'=' * 60}")
        print("Generating summary statistics table")
        print(f"{'=' * 60}")

        summary_table = TableTikzGenerator.generate_summary_statistics_table(
            grouped,
            strategy_keys,
            baseline_strategy=baseline_strategy,
            min_baseline_runtime_ms=1000.0,
        )
        summary_file = output_dir / "summary_statistics.tex"
        summary_file.write_text(summary_table)
        print(f"  Saved: {summary_file}")

        # Generate shared benchmark analysis table
        print(f"\n{'=' * 60}")
        print("Generating shared benchmark analysis table")
        print(f"{'=' * 60}")

        shared_analysis_table = (
            TableTikzGenerator.generate_shared_benchmark_analysis_table(
                grouped,
                strategy_keys,
                baseline_strategy=baseline_strategy,
                min_baseline_runtime_ms=1000.0,
            )
        )
        shared_analysis_file = output_dir / "shared_benchmark_analysis.tex"
        shared_analysis_file.write_text(shared_analysis_table)
        print(f"  Saved: {shared_analysis_file}")

    # Compare every non-baseline strategy against the selected baseline.
    non_baseline_strategies = sorted(
        [s for s in strategy_keys if s != baseline_strategy]
    )
    if not include_pairwise or not full:
        print(
            "Skipping per-configuration pairwise plots; "
            "the all-configuration plots and analysis remain enabled"
        )
        non_baseline_strategies = []

    series_styles = {}
    for result in all_results:
        style = result.get_plot_style()
        if style:
            series_styles.setdefault(result.get_display_name(), style)

    # Configuration sweeps often share the same semantic style. Distinguish
    # report series so ablations remain identifiable in both cactus plots.
    report_names = list(
        dict.fromkeys(r.get_display_name() for r in all_results if r.report_label)
    )
    colors = ["blue", "red", "teal", "orange", "violet", "brown", "magenta", "olive"]
    for index, name in enumerate(report_names):
        line = "solid" if index < len(colors) else "densely dashed"
        series_styles[name] = f"color={colors[index % len(colors)]}, {line}, mark=none"

    # Initialize generators
    runtime_gen = RuntimeScatterPlotGenerator(grouped)
    inst_gen = InstantiationScatterPlotGenerator(grouped)
    solver_stat_gen = SolverStatRatioPlotGenerator(grouped)
    runtime_boundary_gen = RuntimeBoundaryPlotGenerator(grouped)

    # Generate runtime and instantiation plots for each non-concrete strategy
    for strategy_key in non_baseline_strategies:
        artifact_key = strategy_artifact_key(strategy_key)
        print(f"\n{'=' * 60}")
        print(f"Generating figures for {strategy_key} vs {baseline_strategy}")
        print(f"{'=' * 60}")

        # Generate runtime scatter plot
        print("\n  Generating runtime scatter plot...")
        all_points = runtime_gen.generate_points(
            baseline_strategy, strategy_key, successful_only=False
        )
        success_points = runtime_gen.generate_points(
            baseline_strategy, strategy_key, successful_only=True
        )

        if all_points:
            display_name = display_name_for_strategy(grouped, strategy_key)

            tikz_code = ScatterPlotTikzGenerator.generate(
                all_points,
                label=f"fig:{strategy_key}_runtime_scatter",
                title=f"Runtime Comparison ({display_name} vs {baseline_display_name})",
                xlabel=f"{baseline_display_name} Runtime (s)",
                ylabel=f"{display_name} Runtime (s)",
                caption=f"Runtime comparison between {display_name} and {baseline_display_name}.",
                use_log_scale=True,
                series_labels={
                    ABSTRACT_BETTER_COLOR: f"{display_name} faster",
                    Z3_BETTER_COLOR: f"{baseline_display_name} faster",
                    EQUAL_COLOR: "Equal runtime",
                },
            )

            output_file = output_dir / f"runtime_scatter_{artifact_key}.tex"
            output_file.write_text(tikz_code)
            print(f"    Saved: {output_file}")

            # Generate table for successful runs
            if success_points:
                table_code = TableTikzGenerator.generate_simple_table(
                    success_points,
                    title=f"Runtime Results: {display_name} vs {baseline_display_name}",
                )
                table_file = output_dir / f"runtime_table_{artifact_key}.tex"
                table_file.write_text(table_code)
                print(f"    Saved: {table_file}")

        # Generate instantiation scatter plot
        print("\n  Generating instantiation scatter plot...")
        inst_points = inst_gen.generate_points(
            baseline_strategy, strategy_key, bmc_depth=50
        )

        if inst_points:
            display_name = display_name_for_strategy(grouped, strategy_key)

            tikz_code = ScatterPlotTikzGenerator.generate(
                inst_points,
                label=f"fig:{strategy_key}_inst_scatter",
                title=f"Instantiation Comparison ({display_name} vs {baseline_display_name})",
                xlabel=f"{baseline_display_name} Instantiations",
                ylabel=f"{display_name} Instantiations",
                caption=f"Array axiom instantiation comparison between {display_name} and {baseline_display_name} (only successful benchmarks shown).",
                use_log_scale=True,
                series_labels={
                    ABSTRACT_BETTER_COLOR: f"{display_name} fewer",
                    Z3_BETTER_COLOR: f"{baseline_display_name} fewer",
                    EQUAL_COLOR: "Equal count",
                },
            )

            output_file = output_dir / f"instantiation_scatter_{artifact_key}.tex"
            output_file.write_text(tikz_code)
            print(f"    Saved: {output_file}")

        # Generate paired solver-stat plots, colored by end-to-end runtime outcome.
        print("\n  Generating paired solver-stat plots...")
        display_name = display_name_for_strategy(grouped, strategy_key)
        for stat_key, stat_label, stat_slug in SOLVER_STAT_PLOTS:
            stat_points = solver_stat_gen.generate_points(
                baseline_strategy,
                strategy_key,
                stat_key,
            )
            if not stat_points:
                continue
            tikz_code = ScatterPlotTikzGenerator.generate(
                stat_points,
                label=f"fig:{strategy_key}_{stat_slug}_scatter",
                title=f"{stat_label} Reduction vs Z3 Speedup",
                xlabel=f"{stat_label} Reduction (Baseline / Candidate)",
                ylabel="Z3 Speedup (Baseline / Candidate)",
                caption=(
                    f"Paired {stat_label.lower()} reduction versus Z3 speedup for shared "
                    "successful solves. Values above 1 favor the candidate on each axis; "
                    "upper-left points are faster in Z3 despite more counter events. Point "
                    "color records end-to-end runtime outcome using a 5 percent tie band."
                ),
                use_log_scale=True,
                reference_mode="unit",
                series_labels={
                    ABSTRACT_BETTER_COLOR: f"{display_name} runtime win",
                    Z3_BETTER_COLOR: f"{baseline_display_name} runtime win",
                    EQUAL_COLOR: "Runtime tie",
                },
            )
            output_file = output_dir / f"solver_stat_{stat_slug}_{artifact_key}.tex"
            output_file.write_text(tikz_code)
            print(f"    Saved: {output_file}")

        boundary_points = runtime_boundary_gen.generate_points(
            baseline_strategy,
            strategy_key,
        )
        if boundary_points:
            tikz_code = ScatterPlotTikzGenerator.generate(
                boundary_points,
                label=f"fig:{strategy_key}_solver_boundary",
                title="Z3 Speedup vs End-to-End Speedup",
                xlabel="Z3 Speedup (Baseline / Candidate)",
                ylabel="End-to-End Speedup (Baseline / Candidate)",
                caption=(
                    "Paired time inside Z3 versus end-to-end runtime. Values above 1 favor "
                    "the candidate. Lower-right points are Z3 wins erased by work outside "
                    "check-sat, including refinement and model processing."
                ),
                use_log_scale=True,
                reference_mode="unit",
                series_labels={
                    ABSTRACT_BETTER_COLOR: f"{display_name} runtime win",
                    Z3_BETTER_COLOR: f"{baseline_display_name} runtime win",
                    EQUAL_COLOR: "Runtime tie",
                },
            )
            output_file = output_dir / f"solver_boundary_{artifact_key}.tex"
            output_file.write_text(tikz_code)
            print(f"    Saved: {output_file}")

        # Generate unique solves detail table
        print("\n  Generating unique solves detail table...")
        unique_solves_table = TableTikzGenerator.generate_unique_solves_detail_table(
            grouped, strategy_key, baseline_strategy=baseline_strategy
        )
        if "No unique solves" not in unique_solves_table:
            unique_file = output_dir / f"unique_solves_{artifact_key}.tex"
            unique_file.write_text(unique_solves_table)
            print(f"    Saved: {unique_file}")
        else:
            print(f"    No unique solves for {strategy_key}")

    # Generate runtime cactus plot
    print(f"\n{'=' * 60}")
    print("Generating runtime cactus plot")
    print(f"{'=' * 60}")

    cactus_gen = CactusPlotGenerator(all_results)
    cactus_data = cactus_gen.generate_data()

    if cactus_data:
        tikz_code = CactusPlotTikzGenerator.generate(
            cactus_data,
            title="Runtime Performance Comparison",
            xlabel="Number of Solved Instances",
            ylabel="Runtime (s)",
            caption=(
                "Successful runs only, sorted independently by runtime. "
                "Timeouts, no-progress outcomes, and errors are excluded. "
                "Curve endpoints show solve counts; lower runtimes are better."
            ),
            use_log_scale=True,
            series_styles=series_styles,
        )

        output_file = output_dir / "runtime_cactus_plot.tex"
        output_file.write_text(tikz_code)
        print(f"  Saved: {output_file}")

    if full:
        # Generate Z3-only runtime cactus plot
        print(f"\n{'=' * 60}")
        print("Generating Z3 runtime cactus plot")
        print(f"{'=' * 60}")

        solver_runtime_gen = SolverRuntimeCactusPlotGenerator(all_results)
        solver_runtime_data = solver_runtime_gen.generate_data()

        if solver_runtime_data:
            tikz_code = CactusPlotTikzGenerator.generate(
                solver_runtime_data,
                title="Z3 Runtime Performance Comparison",
                xlabel="Number of Solved Instances",
                ylabel="Time in Z3 (s)",
                caption=(
                    "Cactus plot of time spent inside Z3 for each strategy's successful "
                    "runs (lower lines are better). Runs without solver timing data are "
                    "omitted; curves may contain different solved benchmark populations."
                ),
                use_log_scale=True,
                label="fig:cactus_z3_runtime",
                series_styles=series_styles,
            )

            output_file = output_dir / "solver_runtime_cactus_plot.tex"
            output_file.write_text(tikz_code)
            print(f"  Saved: {output_file}")

        # Generate Z3 check-count cactus plot
        print(f"\n{'=' * 60}")
        print("Generating Z3 check-count cactus plot")
        print(f"{'=' * 60}")

        solver_check_gen = SolverCheckCactusPlotGenerator(all_results)
        solver_check_data = solver_check_gen.generate_data()

        if solver_check_data:
            tikz_code = InstCactusPlotTikzGenerator.generate(
                solver_check_data,
                title="Z3 Check Count Comparison",
                xlabel="Number of Solved Instances",
                ylabel="Z3 Checks",
                caption=(
                    "Cactus plot of cumulative check-sat calls for successful runs. "
                    "Lower curves indicate fewer solver queries."
                ),
                use_log_scale=True,
                label="fig:cactus_z3_checks",
                series_styles=series_styles,
            )

            output_file = output_dir / "solver_check_cactus_plot.tex"
            output_file.write_text(tikz_code)
            print(f"  Saved: {output_file}")

    # Generate instantiation cactus plot
    print(f"\n{'=' * 60}")
    print("Generating instantiation cactus plot")
    print(f"{'=' * 60}")

    inst_cactus_gen = InstCactusPlotGenerator(all_results)
    inst_cactus_data = inst_cactus_gen.generate_data()

    if inst_cactus_data:
        tikz_code = InstCactusPlotTikzGenerator.generate(
            inst_cactus_data,
            title="Instantiation Performance Comparison",
            xlabel="Number of Benchmarks",
            ylabel="Instantiations",
            caption=(
                "Successful runs only, sorted independently. Yardbird: installed refinement instances. "
                "Native solvers: quantifier instantiations plus array ax1, ax2, and extensionality lemmas. "
                "These are different operational counts, not equivalent units of work. "
                "Zero counts are displayed at 1 on the logarithmic axis."
            ),
            use_log_scale=True,
            series_styles=series_styles,
        )

        output_file = output_dir / "instantiation_cactus_plot.tex"
        output_file.write_text(tikz_code)
        print(f"  Saved: {output_file}")

    if full:
        # Generate solver conflict cactus plot
        print(f"\n{'=' * 60}")
        print("Generating solver conflict cactus plot")
        print(f"{'=' * 60}")

        conflict_cactus_gen = ConflictCactusPlotGenerator(all_results)
        conflict_cactus_data = conflict_cactus_gen.generate_data()

        if conflict_cactus_data:
            tikz_code = ConflictCactusPlotTikzGenerator.generate(
                conflict_cactus_data,
                title="Solver Conflict Count Comparison",
                xlabel="Number of Benchmarks",
                ylabel="Total Solver Conflicts",
                caption=(
                    "Marginal cactus plot of conflict counts for each strategy's successful "
                    "runs. The curves include different solved benchmark populations; use the "
                    "paired conflict-reduction panel for shared-solve comparisons."
                ),
                use_log_scale=True,
                series_styles=series_styles,
            )

            output_file = output_dir / "conflict_cactus_plot.tex"
            output_file.write_text(tikz_code)
            print(f"  Saved: {output_file}")

    print(f"\n{'=' * 60}")
    print(f"All figures saved to: {output_dir}")
    print(f"{'=' * 60}")


def find_benchmark_runs_by_date(date_str, results_dir):
    """Find all benchmark runs from a specific date.

    Args:
        date_str: Date string in format YYYY-MM-DD
        results_dir: Directory to search for benchmark runs

    Returns:
        List of Path objects pointing to results.json files
    """
    try:
        # Validate date format and convert to YYYYMMDD format
        date_obj = datetime.strptime(date_str, "%Y-%m-%d")
        date_compact = date_obj.strftime("%Y%m%d")  # e.g., "20251021"
    except ValueError:
        raise ValueError(f"Invalid date format: {date_str}. Expected YYYY-MM-DD")

    results_dir = Path(results_dir)
    if not results_dir.exists():
        raise FileNotFoundError(f"Results directory not found: {results_dir}")

    # Find all directories that contain the date string (YYYYMMDD format)
    matching_dirs = []
    for item in results_dir.iterdir():
        if item.is_dir() and date_compact in item.name:
            results_file = item / "results.json"
            if results_file.exists():
                matching_dirs.append(item)

    if not matching_dirs:
        print(f"No benchmark runs found for {date_str} in {results_dir}")
        return []

    print(f"\nFound {len(matching_dirs)} benchmark run(s) for {date_str}:")
    print("=" * 60)

    json_files = []
    for dir_path in sorted(matching_dirs):
        results_file = dir_path / "results.json"
        json_files.append(results_file)
        print(f"  - {dir_path.name}/results.json")

    print("=" * 60 + "\n")

    return json_files


def main():
    parser = argparse.ArgumentParser(
        description="Analyze benchmark results and generate figures"
    )
    parser.add_argument(
        "json_files",
        nargs="*",
        type=Path,
        help="Benchmark results JSON file(s)",
    )
    parser.add_argument(
        "--day-date",
        type=str,
        help="Find all benchmark runs from a specific date (format: YYYY-MM-DD)",
    )
    parser.add_argument(
        "--results-dir",
        type=Path,
        default=Path.cwd(),
        help="Directory to search for benchmark runs when using --day-date (default: current directory)",
    )
    parser.add_argument(
        "--figures",
        action="store_true",
        help="Generate all figures (scatter plots, cactus plots, tables)",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path.cwd(),
        help="Directory to save generated figures (default: current directory)",
    )

    args = parser.parse_args()

    # Determine which JSON files to process
    if args.day_date:
        json_files = find_benchmark_runs_by_date(args.day_date, args.results_dir)
        if not json_files:
            return
    else:
        if not args.json_files:
            parser.error("Either provide json_files or use --day-date")
        json_files = args.json_files

    # Parse benchmark results
    benchmark_parser = BenchmarkParser(json_files)

    # Default: show unique solves analysis
    grouped, strategy_keys = group_benchmark_results(benchmark_parser.all_results)

    if args.figures:
        # Generate all figures
        generate_figures(
            grouped, strategy_keys, benchmark_parser.all_results, args.output_dir
        )
    else:
        unique_solves(grouped, strategy_keys)


if __name__ == "__main__":
    main()
