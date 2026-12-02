"""TikZ/LaTeX code generators for benchmark visualization"""

import math
from typing import List, Dict, Optional
from src.data_generators import (
    TikzPoint,
    ABSTRACT_BETTER_COLOR,
    Z3_BETTER_COLOR,
    EQUAL_COLOR,
)


class ScatterPlotTikzGenerator:
    """Generates TikZ scatter plot code"""

    @staticmethod
    def generate(
        points: List[TikzPoint],
        label: str,
        title: str = "Runtime Comparison",
        xlabel: str = "Strategy A Runtime (s)",
        ylabel: str = "Strategy B Runtime (s)",
        caption: str = None,
        use_log_scale: bool = True,
        series_labels: Optional[Dict[str, str]] = None,
        reference_mode: str = "diagonal",
    ) -> str:
        """Generate TikZ scatter plot code

        Args:
            points: Data points to plot
            title: Plot title
            xlabel: X-axis label
            ylabel: Y-axis label
            caption: Optional figure caption
            use_log_scale: If True, use log-log scale; if False, use linear scale
            series_labels: Optional legend labels keyed by point color
            reference_mode: ``diagonal`` for x=y or ``unit`` for x=1/y=1

        Returns:
            TikZ/LaTeX code string
        """
        if not points:
            return "% No data points to plot"

        # Find data bounds
        x_vals = [p.x for p in points]
        y_vals = [p.y for p in points]

        x_min, x_max = min(x_vals), max(x_vals)
        y_min, y_max = min(y_vals), max(y_vals)

        # Use log scale bounds with safety margins
        if reference_mode == "unit":
            x_min_bound = min(0.5, max(0.0001, x_min * 0.5))
            y_min_bound = min(0.5, max(0.0001, y_min * 0.5))
        elif "Instantiation" in title:
            x_min_bound = max(10, x_min * 0.5)
            y_min_bound = max(10, y_min * 0.5)
        else:
            x_min_bound = max(0.1, x_min * 0.5)
            y_min_bound = max(0.1, y_min * 0.5)
        x_max_bound = max(x_max * 2, x_min_bound * 10)
        y_max_bound = max(y_max * 2, y_min_bound * 10)
        if reference_mode == "unit":
            x_max_bound = max(x_max_bound, 2)
            y_max_bound = max(y_max_bound, 2)
        axis_env = "loglogaxis"

        legend_options = ""
        if series_labels:
            legend_options = """
    legend style={font=\\scriptsize},
    legend pos=north west,"""

        tikz_code = f"""\\begin{{figure}}[htbp]
\\centering
\\begin{{tikzpicture}}
\\begin{{{axis_env}}}[
    title={{{title}}},
    xlabel={{{xlabel}}},
    ylabel={{{ylabel}}},
    xmin={x_min_bound:.3f}, xmax={x_max_bound:.3f},
    ymin={y_min_bound:.3f}, ymax={y_max_bound:.3f},
    grid=major,
    width=\\columnwidth,
    height=8cm,{legend_options}
]

% Data points"""

        # Group points by color
        abs_points = [p for p in points if p.color == ABSTRACT_BETTER_COLOR]
        z3_points = [p for p in points if p.color == Z3_BETTER_COLOR]
        equal_points = [p for p in points if p.color == EQUAL_COLOR]

        if abs_points:
            tikz_code += f"\n\\addplot[only marks, mark=*, color={ABSTRACT_BETTER_COLOR}] coordinates {{\n"
            for point in abs_points:
                tikz_code += f"    ({point.x:.6f}, {point.y:.6f})\n"
            tikz_code += "};\n"
            if series_labels and ABSTRACT_BETTER_COLOR in series_labels:
                tikz_code += (
                    f"\\addlegendentry{{{series_labels[ABSTRACT_BETTER_COLOR]}}}\n"
                )

        if z3_points:
            tikz_code += f"\n\\addplot[only marks, mark=*, color={Z3_BETTER_COLOR}] coordinates {{\n"
            for point in z3_points:
                tikz_code += f"    ({point.x:.6f}, {point.y:.6f})\n"
            tikz_code += "};\n"
            if series_labels and Z3_BETTER_COLOR in series_labels:
                tikz_code += f"\\addlegendentry{{{series_labels[Z3_BETTER_COLOR]}}}\n"

        if equal_points:
            tikz_code += (
                f"\n\\addplot[only marks, mark=*, color={EQUAL_COLOR}] coordinates {{\n"
            )
            for point in equal_points:
                tikz_code += f"    ({point.x:.6f}, {point.y:.6f})\n"
            tikz_code += "};\n"
            if series_labels and EQUAL_COLOR in series_labels:
                tikz_code += f"\\addlegendentry{{{series_labels[EQUAL_COLOR]}}}\n"

        if reference_mode == "unit":
            tikz_code += f"""
% Unit lines divide counter reduction and Z3 speedup quadrants.
\\addplot[dashed, color=black, forget plot] coordinates {{(1, {y_min_bound:.6f}) (1, {y_max_bound:.6f})}};
\\addplot[dashed, color=black, forget plot] coordinates {{({x_min_bound:.6f}, 1) ({x_max_bound:.6f}, 1)}};"""
        else:
            tikz_code += f"""
% Diagonal line (x=y)
\\addplot[dashed, color=black, forget plot, domain={min(x_min_bound, y_min_bound):.6f}:{max(x_max_bound, y_max_bound):.6f}] {{x}};"""

        tikz_code += f"""
\\end{{{axis_env}}}
\\end{{tikzpicture}}"""

        # Add caption if provided
        if caption:
            tikz_code += f"\n\\caption{{{caption}}}"

        tikz_code += f"\n\\label{{{label}}}\n\\end{{figure}}"

        return tikz_code


class CactusPlotTikzGenerator:
    """Generates TikZ cactus plot code"""

    @staticmethod
    def generate(
        strategy_data: Dict[str, List[float]],
        title: str = "Cactus Plot",
        xlabel: str = "Number of Solved Instances",
        ylabel: str = "Runtime (s)",
        caption: str = None,
        use_log_scale: bool = True,
        label: str = "fig:cactus_runtime",
        series_styles: Optional[Dict[str, str]] = None,
    ) -> str:
        """Generate a cactus plot comparing strategies

        A cactus plot shows the runtime to solve N instances, sorted by runtime.
        This gives a visual representation of how many instances each strategy
        can solve within a given time budget.

        Args:
            strategy_data: Dict mapping strategy names to sorted lists of runtimes (in seconds)
            title: Plot title
            xlabel: X-axis label (number of instances)
            ylabel: Y-axis label (runtime)
            caption: Optional figure caption
            use_log_scale: If True, use log scale for y-axis
            label: LaTeX figure label

        Returns:
            TikZ/LaTeX code string
        """
        if not strategy_data:
            return "% No strategy data to plot"

        # Find values for axis bounds
        max_instances = max(len(runtimes) for runtimes in strategy_data.values())
        max_time = max(
            (max(runtimes) for runtimes in strategy_data.values() if runtimes),
            default=1.0,
        )
        min_time = min(
            (min(runtimes) for runtimes in strategy_data.values() if runtimes),
            default=1.0,
        )

        # Determine axis type and bounds
        if use_log_scale:
            y_axis = "semilogyaxis"
            y_max = max_time * 1.2
            y_min = max(min_time * 0.8, 0.000001)
        else:
            y_axis = "axis"
            y_max = max_time * 1.05
            y_min = 0
        x_max = max(max_instances * 1.05, 1)
        # Color mapping for strategies
        strategy_colors = {
            "Z3 Array Theory": "softRed",
            "BMC Cost": "softBlue",
            "AST Size": "softGreen",
            "Prefer Read": "softPurple",
            "Prefer Write": "softOrange",
            "Prefer Constants": "softYellow",
            "Logistic Regression": "softTeal",
            "Z3 MBQI": "softBrown",
            "Adaptive Cost": "softBrown",
            "Split Cost": "softTeal",
            "Index-Aware Cost": "softPurple",
        }

        legend_options = (
            "legend columns=2,\n"
            "    legend style={font=\\tiny, at={(0.5,-0.2)}, anchor=north},\n"
            "    legend cell align=left,\n"
            "    legend style={cells={text width=0.38\\columnwidth, align=left, text height=, text depth=}, row sep=4pt},"
            if len(strategy_data) > 8
            else "legend style={font=\\scriptsize},\n    legend pos=south east,"
        )
        tikz_code = f"""\\begin{{figure}}[htbp]
\\centering
\\begin{{tikzpicture}}
\\begin{{{y_axis}}}[
    title={{{title}}},
    xlabel={{{xlabel}}},
    ylabel={{{ylabel}}},
    xmin=0, xmax={x_max:.0f},
    ymin={y_min:.6g}, ymax={y_max:.3f},
    grid=major,
    width=\\columnwidth,
    height=8cm,
    {legend_options}
]

"""

        # Plot each strategy
        for strategy_name, sorted_times in sorted(strategy_data.items()):
            style = (series_styles or {}).get(strategy_name)
            if style is None:
                style = f"color={strategy_colors.get(strategy_name, 'black')}"
            if not sorted_times:
                tikz_code += f"\\addlegendimage{{thick, {style}}}\n"
                tikz_code += f"\\addlegendentry{{{strategy_name}}}\n"
                continue
            tikz_code += f"\\addplot[thick, {style}] coordinates {{\n"
            for i, runtime in enumerate(sorted_times, start=1):
                tikz_code += f"    ({i}, {runtime:.6f})\n"
            tikz_code += f"}};\n\\addlegendentry{{{strategy_name}}}\n\n"

        tikz_code += f"""\\end{{{y_axis}}}
\\end{{tikzpicture}}"""

        # Add caption if provided
        if caption:
            tikz_code += f"\n\\caption{{{caption}}}"

        tikz_code += f"\n\\label{{{label}}}\n\\end{{figure}}"

        return tikz_code


class InstCactusPlotTikzGenerator:
    """Generates TikZ instantiation cactus plot code"""

    @staticmethod
    def generate(
        strategy_data: Dict[str, List[Optional[int]]],
        title: str = "Instantiation Cactus Plot",
        xlabel: str = "Number of Solved Instances",
        ylabel: str = "Instantiations",
        caption: str = None,
        use_log_scale: bool = True,
        label: str = "fig:cactus_inst",
        series_styles: Optional[Dict[str, str]] = None,
    ) -> str:
        """Generate an instantiation cactus plot comparing strategies

        Args:
            strategy_data: Dict mapping strategy names to sorted lists of instantiation counts.
                          None values represent failed benchmarks (pinned to top).
            title: Plot title
            xlabel: X-axis label (number of instances)
            ylabel: Y-axis label (instantiations)
            caption: Optional figure caption
            use_log_scale: If True, use log scale for y-axis
            label: LaTeX figure label

        Returns:
            TikZ/LaTeX code string
        """
        if not strategy_data:
            return "% No strategy data to plot"

        # Find max instantiation count (excluding None values) for setting bounds
        all_instantiations = []
        for inst_list in strategy_data.values():
            all_instantiations.extend([inst for inst in inst_list if inst is not None])

        if not all_instantiations:
            return "% No successful runs to plot"

        max_inst = max(all_instantiations)
        max_instances = max(len(inst_list) for inst_list in strategy_data.values())

        # Determine axis type and bounds
        if use_log_scale:
            y_axis = "semilogyaxis"
            y_max = max(max_inst * 2, 2)
            y_min = 0.5
        else:
            y_axis = "axis"
            y_max = max(max_inst * 1.2, 1)
            y_min = 0
        x_max = max_instances * 1.05

        # Color mapping for strategies
        strategy_colors = {
            "Z3 Array Theory": "softRed",
            "BMC Cost": "softBlue",
            "AST Size": "softGreen",
            "Adaptive Cost": "softPurple",
            "Split Cost": "softOrange",
            "Prefer Read": "softPurple",
            "Prefer Write": "softOrange",
            "Prefer Constants": "softYellow",
            "Logistic Regression": "softTeal",
            "Z3 MBQI": "softBrown",
        }

        legend_options = (
            "legend columns=2,\n"
            "    legend style={font=\\tiny, at={(0.5,-0.2)}, anchor=north},\n"
            "    legend cell align=left,\n"
            "    legend style={cells={text width=0.38\\columnwidth, align=left, text height=, text depth=}, row sep=4pt},"
            if len(strategy_data) > 8
            else "legend style={font=\\scriptsize},\n    legend pos=south east,"
        )
        tikz_code = f"""\\begin{{figure}}[htbp]
\\centering
\\begin{{tikzpicture}}
\\begin{{{y_axis}}}[
    title={{{title}}},
    xlabel={{{xlabel}}},
    ylabel={{{ylabel}}},
    xmin=0, xmax={x_max:.0f},
    ymin={y_min:.3f}, ymax={y_max:.3f},
    grid=major,
    width=\\columnwidth,
    height=8cm,
    {legend_options}
]

"""

        # Plot each strategy
        for strategy_name, inst_counts in sorted(strategy_data.items()):
            style = (series_styles or {}).get(strategy_name)
            if style is None:
                style = f"color={strategy_colors.get(strategy_name, 'black')}"
            tikz_code += f"\\addplot[thick, {style}] coordinates {{\n"
            for i, inst in enumerate(inst_counts, start=1):
                # Pin None (failed) values to the top of the graph
                if inst is not None:
                    if inst == 0:
                        tikz_code += f"    ({i}, 1)\n"
                    else:
                        tikz_code += f"    ({i}, {inst:.0f})\n"
            tikz_code += f"}};\\addlegendentry{{{strategy_name}}}\n\n"

        tikz_code += f"""\\end{{{y_axis}}}
\\end{{tikzpicture}}"""

        # Add caption if provided
        if caption:
            tikz_code += f"\n\\caption{{{caption}}}"

        tikz_code += f"\n\\label{{{label}}}\n\\end{{figure}}"

        return tikz_code


class ConflictCactusPlotTikzGenerator:
    """Generates TikZ cactus plots for cumulative solver conflict counts."""

    @staticmethod
    def generate(
        strategy_data: Dict[str, List[Optional[float]]],
        title: str = "Solver Conflict Cactus Plot",
        xlabel: str = "Number of Solved Instances",
        ylabel: str = "Total Solver Conflicts",
        caption: str = None,
        use_log_scale: bool = True,
        series_styles: Optional[Dict[str, str]] = None,
    ) -> str:
        return InstCactusPlotTikzGenerator.generate(
            strategy_data,
            title=title,
            xlabel=xlabel,
            ylabel=ylabel,
            caption=caption,
            use_log_scale=use_log_scale,
            label="fig:cactus_conflicts",
            series_styles=series_styles,
        )


class TableTikzGenerator:
    """Generates LaTeX table code"""

    @staticmethod
    def generate_simple_table(
        points: List[TikzPoint], title: str = "Benchmark Results"
    ) -> str:
        """Generate LaTeX table from benchmark data points

        Args:
            points: Data points with x, y coordinates (representing two strategies)
            title: Table title

        Returns:
            LaTeX table code
        """
        if not points:
            return "% No data to table"

        table_code = f"""
\\begin{{longtable}}{{lrrr}}
\\caption{{{title}}} \\\\
\\toprule
Example & Strategy A Runtime (s) & Strategy B Runtime (s) & Speedup \\\\
\\midrule
\\endfirsthead
\\multicolumn{{4}}{{c}}{{\\tablename\\ \\thetable\\ -- continued from previous page}} \\\\
\\toprule
Example & Strategy A Runtime (s) & Strategy B Runtime (s) & Speedup \\\\
\\midrule
\\endhead
\\midrule
\\multicolumn{{4}}{{r}}{{Continued on next page}} \\\\
\\endfoot
\\bottomrule
\\endlastfoot
"""

        # Sort points by example name
        sorted_points = sorted(points, key=lambda p: p.label)

        for point in sorted_points:
            speedup = point.x / point.y if point.y > 0 else float("inf")
            speedup_str = f"{speedup:.2f}x" if speedup != float("inf") else "∞"

            table_code += (
                f"{point.label} & {point.x:.3f} & {point.y:.3f} & {speedup_str} \\\\\n"
            )

        table_code += "\\end{longtable}"

        return table_code

    @staticmethod
    def generate_summary_statistics_table(
        grouped_results: Dict[str, Dict[str, any]],
        strategy_keys: set[str],
        baseline_strategy: str = "concrete",
        min_baseline_runtime_ms: float = 1000.0,
    ) -> str:
        """Generate comprehensive summary statistics table comparing strategies

        Args:
            grouped_results: Dict mapping example names to strategy results
            strategy_keys: Set of all strategy keys
            baseline_strategy: Strategy to use as baseline (default: "concrete")
            min_baseline_runtime_ms: Minimum baseline runtime in ms for speedup calculation (default: 1000)

        Returns:
            LaTeX table code with summary statistics
        """

        # Collect statistics for each strategy
        stats = {}

        for strategy_key in strategy_keys:
            successful_benchmarks = []
            failed_benchmarks = []
            instantiations = []
            z3_checks = []
            runtime_times = []
            solver_times = []
            display_name = None

            for example_name, strategies in grouped_results.items():
                if strategy_key in strategies:
                    result = strategies[strategy_key]
                    # Get display name from the first result we find for this strategy
                    if display_name is None:
                        display_name = result.get_display_name()

                    if result.success:
                        successful_benchmarks.append(example_name)
                        instantiations.append(result.used_instantiations)
                        z3_checks.append(result.num_checks)
                        runtime_times.append(
                            result.runtime_ms / 1000.0
                        )  # Convert to seconds
                        solver_times.append(result.solver_time_s)
                    else:
                        failed_benchmarks.append(example_name)

            stats[strategy_key] = {
                "total": len(successful_benchmarks) + len(failed_benchmarks),
                "solved": len(successful_benchmarks),
                "failed": len(failed_benchmarks),
                "avg_inst": (
                    sum(instantiations) / len(instantiations) if instantiations else 0
                ),
                "avg_z3_checks": (sum(z3_checks) / len(z3_checks) if z3_checks else 0),
                "total_runtime": sum(runtime_times),
                "total_solver_time": sum(solver_times),
                "avg_runtime": (
                    sum(runtime_times) / len(runtime_times) if runtime_times else 0
                ),
                "avg_solver_time": (
                    sum(solver_times) / len(solver_times) if solver_times else 0
                ),
                "successful_examples": set(successful_benchmarks),
                "display_name": display_name
                or strategy_key,  # Fallback to key if no results
            }

        # Calculate unique solves compared to baseline
        if baseline_strategy in stats:
            baseline_solved = stats[baseline_strategy]["successful_examples"]
            for strategy_key in strategy_keys:
                if strategy_key != baseline_strategy and strategy_key in stats:
                    strategy_solved = stats[strategy_key]["successful_examples"]
                    unique_solves = strategy_solved - baseline_solved
                    stats[strategy_key]["unique_solves"] = len(unique_solves)
                    stats[strategy_key]["unique_solve_examples"] = unique_solves
                else:
                    stats[strategy_key]["unique_solves"] = 0
                    stats[strategy_key]["unique_solve_examples"] = set()

        # Calculate geometric mean speedup for shared benchmarks
        if baseline_strategy in stats:
            for strategy_key in strategy_keys:
                if strategy_key != baseline_strategy and strategy_key in stats:
                    # Find benchmarks solved by both strategies
                    runtime_speedups = []
                    solver_speedups = []
                    inst_reductions = []

                    for example_name, strategies in grouped_results.items():
                        if (
                            baseline_strategy not in strategies
                            or strategy_key not in strategies
                        ):
                            continue

                        baseline_result = strategies[baseline_strategy]
                        strategy_result = strategies[strategy_key]

                        # Only include if both succeeded and baseline took >= min runtime
                        if (
                            baseline_result.success
                            and strategy_result.success
                            and baseline_result.runtime_ms >= min_baseline_runtime_ms
                        ):
                            # Runtime speedup
                            if strategy_result.runtime_ms > 0:
                                runtime_speedup = (
                                    baseline_result.runtime_ms
                                    / strategy_result.runtime_ms
                                )
                                runtime_speedups.append(runtime_speedup)

                            # Solver time speedup
                            if strategy_result.solver_time_s > 0:
                                solver_speedup = (
                                    baseline_result.solver_time_s
                                    / strategy_result.solver_time_s
                                )
                                solver_speedups.append(solver_speedup)

                            # Instantiation reduction percentage
                            if baseline_result.used_instantiations > 0:
                                inst_reduction = (
                                    baseline_result.used_instantiations
                                    - strategy_result.used_instantiations
                                )
                                inst_reduction_pct = (
                                    inst_reduction / baseline_result.used_instantiations
                                ) * 100
                                inst_reductions.append(inst_reduction_pct)

                    # Calculate geometric mean speedup and average instantiation reduction
                    avg_runtime_speedup = 0.0
                    avg_solver_speedup = 0.0
                    avg_inst_reduction_pct = 0.0

                    if runtime_speedups:
                        avg_runtime_speedup = math.exp(
                            sum(math.log(s) for s in runtime_speedups)
                            / len(runtime_speedups)
                        )

                    if solver_speedups:
                        avg_solver_speedup = math.exp(
                            sum(math.log(s) for s in solver_speedups)
                            / len(solver_speedups)
                        )

                    if inst_reductions:
                        avg_inst_reduction_pct = sum(inst_reductions) / len(
                            inst_reductions
                        )

                    stats[strategy_key]["shared_benchmark_count"] = len(
                        runtime_speedups
                    )
                    stats[strategy_key]["avg_runtime_speedup"] = avg_runtime_speedup
                    stats[strategy_key]["avg_solver_speedup"] = avg_solver_speedup
                    stats[strategy_key]["avg_inst_reduction_pct"] = (
                        avg_inst_reduction_pct
                    )

                    # Calculate instantiation metrics for ALL shared benchmarks (not just difficult)
                    all_shared_count = 0
                    inst_reduced_count = 0
                    inst_reductions_all = []

                    for example_name, strategies in grouped_results.items():
                        if (
                            baseline_strategy not in strategies
                            or strategy_key not in strategies
                        ):
                            continue

                        baseline_result = strategies[baseline_strategy]
                        strategy_result = strategies[strategy_key]

                        # Include all shared benchmarks where both succeeded (no runtime filter)
                        if baseline_result.success and strategy_result.success:
                            all_shared_count += 1

                            # Check if instantiations were reduced
                            if (
                                baseline_result.used_instantiations > 0
                                and strategy_result.used_instantiations
                                < baseline_result.used_instantiations
                            ):
                                inst_reduced_count += 1
                                inst_reduction = (
                                    baseline_result.used_instantiations
                                    - strategy_result.used_instantiations
                                )
                                inst_reduction_pct = (
                                    inst_reduction / baseline_result.used_instantiations
                                ) * 100
                                inst_reductions_all.append(inst_reduction_pct)

                    # Calculate percentage of benchmarks with reductions
                    pct_with_reduction = 0.0
                    avg_reduction_when_reduced = 0.0

                    if all_shared_count > 0:
                        pct_with_reduction = (
                            inst_reduced_count / all_shared_count
                        ) * 100

                    if inst_reductions_all:
                        avg_reduction_when_reduced = sum(inst_reductions_all) / len(
                            inst_reductions_all
                        )

                    stats[strategy_key]["all_shared_count"] = all_shared_count
                    stats[strategy_key]["pct_with_inst_reduction"] = pct_with_reduction
                    stats[strategy_key]["avg_inst_reduction_when_reduced"] = (
                        avg_reduction_when_reduced
                    )

        baseline_display_name = stats.get(baseline_strategy, {}).get(
            "display_name", baseline_strategy
        )

        # Generate table (table* spans both columns)
        table_code = """
\\begin{table*}[htbp]
\\centering
\\resizebox{\\textwidth}{!}{%
\\begin{tabular}{lrrrrrrrrr}
\\toprule
Strategy & Solved & Timeouts & Avg. Inst. & Unique Solves & \\% w/ Reduction & Inst. Reduction & Shared Difficult & \\textbf{Inst. Reduction} & \\textbf{Runtime Speedup} \\\\
\\midrule
"""

        # Sort strategies: baseline, abstract-with-quantifiers, bmc-cost, then others alphabetically
        def sort_key(s):
            if s == baseline_strategy:
                return (0, s)
            elif s == "abstract-with-quantifiers":
                return (1, s)
            elif s == "abstract_bmc-cost" or s == "abstract_symbol-cost":
                return (2, s)
            else:
                return (3, s)

        sorted_strategies = sorted(strategy_keys, key=sort_key)

        for strategy_key in sorted_strategies:
            if strategy_key not in stats:
                continue

            s = stats[strategy_key]

            # Use display name from BenchmarkResult object
            display_name = s["display_name"]
            if strategy_key == baseline_strategy:
                display_name = f"{display_name} (Baseline)"

            solved = s["solved"]
            failed = s["failed"]
            avg_inst = s["avg_inst"]
            unique_solves = s.get("unique_solves", 0)

            # Format average instantiations
            avg_inst_str = f"{avg_inst:.0f}" if avg_inst > 0 else "---"

            # Format unique solves
            if strategy_key == baseline_strategy:
                unique_solves_str = "---"
            else:
                unique_solves_str = str(unique_solves)

            # Format instantiation improvement metrics (all shared benchmarks)
            if strategy_key == baseline_strategy:
                pct_with_reduction_str = "---"
                avg_reduction_all_str = "---"
            else:
                pct_with_reduction = s.get("pct_with_inst_reduction", 0.0)
                avg_reduction_when_reduced = s.get(
                    "avg_inst_reduction_when_reduced", 0.0
                )

                pct_with_reduction_str = (
                    f"{pct_with_reduction:.1f}\\%" if pct_with_reduction > 0 else "---"
                )
                avg_reduction_all_str = (
                    f"{avg_reduction_when_reduced:.1f}\\%"
                    if avg_reduction_when_reduced > 0
                    else "---"
                )

            # Format shared difficult benchmark count
            if strategy_key == baseline_strategy:
                shared_count_str = "---"
            else:
                shared_count = s.get("shared_benchmark_count", 0)
                shared_count_str = str(shared_count) if shared_count > 0 else "---"

            # Format instantiation reduction and speedup metrics
            if strategy_key == baseline_strategy:
                inst_reduction_str = "---"
                runtime_speedup_str = "---"
            else:
                # Instantiation reduction percentage
                inst_reduction_pct = s.get("avg_inst_reduction_pct", 0.0)
                inst_reduction_str = (
                    f"{inst_reduction_pct:.1f}\\%"
                    if inst_reduction_pct != 0.0
                    else "---"
                )

                # Speedups (geometric mean)
                runtime_speedup = s.get("avg_runtime_speedup", 0.0)
                solver_speedup = s.get("avg_solver_speedup", 0.0)
                # Show speedup with 2 decimal places (e.g., 1.50x)
                runtime_speedup_str = (
                    f"{runtime_speedup:.2f}x" if runtime_speedup > 0 else "---"
                )

            table_code += f"{display_name} & {solved} & {failed} & {avg_inst_str} & {unique_solves_str} & {pct_with_reduction_str} & {avg_reduction_all_str} & {shared_count_str} & {inst_reduction_str} & {runtime_speedup_str} \\\\\n"

        table_code += f"""\\bottomrule
\\end{{tabular}}%
}}
\\vspace{{1em}}
\\caption{{Strategy performance comparison with {baseline_display_name} as the baseline. \\% w/ Reduction shows the percentage of all shared solved benchmarks where instantiations were reduced compared to baseline. Inst. Reduction shows the average instantiation reduction percentage across benchmarks where reduction occurred. Shared Difficult shows the number of benchmarks solved by both the strategy and baseline where baseline took $\\geq$1s. Bold metrics (\\textbf{{Inst. Reduction}} and \\textbf{{Runtime Speedup}}) are computed only over the shared difficult benchmarks, using geometric mean for speedup.}}
\\label{{tab:summary_statistics}}
\\end{{table*}}
"""

        return table_code

    @staticmethod
    def generate_unique_solves_detail_table(
        grouped_results: Dict[str, Dict[str, any]],
        strategy_key: str,
        baseline_strategy: str = "concrete",
    ) -> str:
        """Generate detailed table of benchmarks uniquely solved by a strategy

        Args:
            grouped_results: Dict mapping example names to strategy results
            strategy_key: Strategy to analyze
            baseline_strategy: Baseline strategy for comparison

        Returns:
            LaTeX table code listing unique solves
        """
        # Find benchmarks solved by strategy but not baseline
        unique_solves = []

        for example_name, strategies in grouped_results.items():
            if strategy_key not in strategies or baseline_strategy not in strategies:
                continue

            strategy_result = strategies[strategy_key]
            baseline_result = strategies[baseline_strategy]

            if strategy_result.success and not baseline_result.success:
                unique_solves.append(
                    {
                        "example": example_name.replace("examples/", "").replace(
                            ".vmt", ""
                        ),
                        "runtime": strategy_result.runtime_ms / 1000.0,
                        "instantiations": strategy_result.used_instantiations,
                        "depth": strategy_result.depth,
                    }
                )

        if not unique_solves:
            return "% No unique solves for this strategy"

        # Sort by example name
        unique_solves.sort(key=lambda x: x["example"])

        # Create display names
        display_name = strategy_key.replace("_", " ").replace("-", " ").title()
        baseline_display_name = (
            baseline_strategy.replace("_", " ").replace("-", " ").title()
        )
        for strategies in grouped_results.values():
            if strategy_key in strategies:
                display_name = strategies[strategy_key].get_display_name()
            if baseline_strategy in strategies:
                baseline_display_name = strategies[baseline_strategy].get_display_name()
            if strategy_key in strategies and baseline_strategy in strategies:
                break

        table_code = f"""
\\begin{{longtable}}{{lrrr}}
\\caption{{Benchmarks Uniquely Solved by {display_name} (Not Solved by {baseline_display_name})}} \\\\
\\toprule
Example & Runtime (s) & Instantiations & Depth \\\\
\\midrule
\\endfirsthead
\\multicolumn{{4}}{{c}}{{\\tablename\\ \\thetable\\ -- continued from previous page}} \\\\
\\toprule
Example & Runtime (s) & Instantiations & Depth \\\\
\\midrule
\\endhead
\\midrule
\\multicolumn{{4}}{{r}}{{Continued on next page}} \\\\
\\endfoot
\\bottomrule
\\endlastfoot
"""

        for solve in unique_solves:
            table_code += f"{solve['example']} & {solve['runtime']:.3f} & {solve['instantiations']} & {solve['depth']} \\\\\n"

        table_code += "\\end{longtable}"

        return table_code

    @staticmethod
    def generate_shared_benchmark_analysis_table(
        grouped_results: Dict[str, Dict[str, any]],
        strategy_keys: set[str],
        baseline_strategy: str = "concrete",
        min_baseline_runtime_ms: float = 1000.0,
    ) -> str:
        """Generate analysis table for shared solved benchmarks where baseline took >1s

        Compares average speedup and instantiation reduction for benchmarks that were
        successfully solved by both the baseline and each comparison strategy, where
        the baseline runtime exceeded the minimum threshold.

        Args:
            grouped_results: Dict mapping example names to strategy results
            strategy_keys: Set of all strategy keys to compare
            baseline_strategy: Strategy to use as baseline (default: "concrete")
            min_baseline_runtime_ms: Minimum baseline runtime in ms to include (default: 1000)

        Returns:
            LaTeX table code with shared benchmark analysis
        """

        # Collect statistics for each strategy comparison
        comparison_stats = {}

        for strategy_key in strategy_keys:
            if strategy_key == baseline_strategy:
                continue

            shared_benchmarks = []

            for example_name, strategies in grouped_results.items():
                if (
                    strategy_key not in strategies
                    or baseline_strategy not in strategies
                ):
                    continue

                baseline_result = strategies[baseline_strategy]
                strategy_result = strategies[strategy_key]

                # Only include if both succeeded and baseline took >1s
                if (
                    baseline_result.success
                    and strategy_result.success
                    and baseline_result.runtime_ms >= min_baseline_runtime_ms
                ):
                    speedup = (
                        baseline_result.runtime_ms / strategy_result.runtime_ms
                        if strategy_result.runtime_ms > 0
                        else float("inf")
                    )
                    inst_reduction = (
                        baseline_result.used_instantiations
                        - strategy_result.used_instantiations
                    )
                    inst_reduction_pct = (
                        (inst_reduction / baseline_result.used_instantiations * 100)
                        if baseline_result.used_instantiations > 0
                        else 0
                    )

                    shared_benchmarks.append(
                        {
                            "example": example_name,
                            "speedup": speedup,
                            "inst_reduction": inst_reduction,
                            "inst_reduction_pct": inst_reduction_pct,
                            "baseline_runtime_ms": baseline_result.runtime_ms,
                            "strategy_runtime_ms": strategy_result.runtime_ms,
                            "baseline_inst": baseline_result.used_instantiations,
                            "strategy_inst": strategy_result.used_instantiations,
                        }
                    )

            if shared_benchmarks:
                # Calculate geometric mean for speedup
                avg_speedup = math.exp(
                    sum(math.log(b["speedup"]) for b in shared_benchmarks)
                    / len(shared_benchmarks)
                )
                avg_inst_reduction_pct = sum(
                    b["inst_reduction_pct"] for b in shared_benchmarks
                ) / len(shared_benchmarks)

                # Get display name from first result
                display_name = None
                for example_name, strategies in grouped_results.items():
                    if strategy_key in strategies:
                        display_name = strategies[strategy_key].get_display_name()
                        break

                comparison_stats[strategy_key] = {
                    "display_name": display_name or strategy_key,
                    "shared_count": len(shared_benchmarks),
                    "avg_speedup": avg_speedup,
                    "avg_inst_reduction_pct": avg_inst_reduction_pct,
                    "benchmarks": shared_benchmarks,
                }

        if not comparison_stats:
            return "% No shared benchmarks meeting criteria"

        # Get baseline display name
        baseline_display_name = baseline_strategy
        for example_name, strategies in grouped_results.items():
            if baseline_strategy in strategies:
                baseline_display_name = strategies[baseline_strategy].get_display_name()
                break

        # Generate table
        table_code = """
\\begin{table}[htbp]
\\centering
\\resizebox{\\columnwidth}{!}{%
\\begin{tabular}{lrrr}
\\toprule
Strategy & Shared Benchmarks & Avg. Speedup & Avg. Inst. Reduction \\\\
\\midrule
"""

        # Sort strategies alphabetically
        sorted_strategies = sorted(comparison_stats.keys())

        for strategy_key in sorted_strategies:
            stats = comparison_stats[strategy_key]

            display_name = stats["display_name"]
            shared_count = stats["shared_count"]
            avg_speedup = stats["avg_speedup"]
            avg_inst_reduction_pct = stats["avg_inst_reduction_pct"]

            # Format speedup (handle infinity case)
            if avg_speedup == float("inf"):
                speedup_str = "$\\infty$"
            else:
                speedup_str = f"{avg_speedup:.2f}x"

            # Format instantiation reduction
            inst_str = f"{avg_inst_reduction_pct:-.1f}\\%"

            table_code += (
                f"{display_name} & {shared_count} & {speedup_str} & {inst_str} \\\\\n"
            )

        table_code += f"""\\bottomrule
\\end{{tabular}}%
}}
\\vspace{{1em}}
\\caption{{Performance Analysis for Shared Solved Benchmarks ({baseline_display_name} runtime > {min_baseline_runtime_ms / 1000:.1f}s)}}
\\label{{tab:shared_benchmark_analysis}}
\\end{{table}}
"""

        return table_code

    @staticmethod
    def generate_all_benchmarks_table(
        grouped_results: Dict[str, Dict[str, any]],
        strategy_keys: set[str],
        baseline_strategy: str = "concrete",
    ) -> str:
        """Generate a comprehensive table listing every benchmark with solve time per strategy.

        Columns: Benchmark | Strategy1 | Strategy2 | ... | StrategyN
        Cell values: runtime in seconds, "T/O" for timeouts, "ERR" for errors.

        Args:
            grouped_results: Dict mapping example names to strategy results
            strategy_keys: Set of all strategy keys
            baseline_strategy: Strategy listed first (default: "concrete")

        Returns:
            LaTeX longtable code
        """

        # Order strategies: baseline first, then sorted
        def sort_key(s):
            if s == baseline_strategy:
                return (0, s)
            elif s == "abstract-with-quantifiers":
                return (1, s)
            else:
                return (2, s)

        sorted_strategies = sorted(strategy_keys, key=sort_key)

        # Build display name mapping
        display_names = {}
        for strategy_key in sorted_strategies:
            for _example_name, strategies in grouped_results.items():
                if strategy_key in strategies:
                    display_names[strategy_key] = strategies[
                        strategy_key
                    ].get_display_name()
                    break
            if strategy_key not in display_names:
                display_names[strategy_key] = strategy_key

        timeout_limits = sorted(
            {
                result.timeout_ms / 1000.0
                for strategies in grouped_results.values()
                for key, result in strategies.items()
                if key in strategy_keys and result.timeout_ms is not None
            }
        )
        timeout_description = "timeout"
        if timeout_limits:
            limits = ", ".join(f"{limit:g}s" for limit in timeout_limits)
            timeout_description += f" ({limits})"

        num_strategies = len(sorted_strategies)
        col_spec = "l" + "r" * num_strategies

        # Header row with strategy display names
        header_cells = " & ".join(display_names[s] for s in sorted_strategies)
        header_row = f"Benchmark & {header_cells} \\\\"

        table_code = f"""
\\begin{{longtable}}{{{col_spec}}}
\\caption{{Benchmark solve times (seconds) for all strategies. T/O = {timeout_description}, ERR = error.}} \\\\
\\toprule
{header_row}
\\midrule
\\endfirsthead
\\multicolumn{{{num_strategies + 1}}}{{c}}{{\\tablename\\ \\thetable\\ -- continued from previous page}} \\\\
\\toprule
{header_row}
\\midrule
\\endhead
\\midrule
\\multicolumn{{{num_strategies + 1}}}{{r}}{{Continued on next page}} \\\\
\\endfoot
\\bottomrule
\\endlastfoot
"""

        # Sort benchmarks by baseline strategy runtime (successes ascending, then T/O, then ERR)
        def benchmark_sort_key(example_name):
            strategies = grouped_results[example_name]
            if baseline_strategy not in strategies:
                return (2, 0, example_name)  # missing → sort last
            result = strategies[baseline_strategy]
            if result.success:
                return (0, result.runtime_ms, example_name)
            elif result.result_type == "Timeout":
                return (1, 0, example_name)
            else:
                return (1, 1, example_name)

        sorted_examples = sorted(grouped_results.keys(), key=benchmark_sort_key)

        for example_name in sorted_examples:
            strategies = grouped_results[example_name]
            # Clean benchmark name
            clean_name = example_name.replace("examples/", "").replace(".vmt", "")
            # Escape underscores for LaTeX
            clean_name = clean_name.replace("_", "\\_")

            cells = []
            for strategy_key in sorted_strategies:
                if strategy_key not in strategies:
                    cells.append("---")
                    continue
                result = strategies[strategy_key]
                if result.success:
                    runtime_s = result.runtime_ms / 1000.0
                    cells.append(f"{runtime_s:.2f}")
                elif result.result_type == "Timeout":
                    cells.append("T/O")
                else:
                    cells.append("ERR")

            row = " & ".join(cells)
            table_code += f"{clean_name} & {row} \\\\\n"

        table_code += "\\end{longtable}\n"

        return table_code
