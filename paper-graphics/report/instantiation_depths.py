"""Yardbird installations and native solver instance counts by BMC depth."""

import csv
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap
from matplotlib.patches import Patch
from matplotlib.ticker import MaxNLocator
import numpy as np

from report.typst import typst_table
from src.benchmark_parsing import SOLVER_INSTANCE_STATS


@dataclass(frozen=True)
class DepthWork:
    depth: int
    outcome: str
    total: int | None
    added: int | None
    quant_at_depth: int | None = None
    array_at_depth: int | None = None
    yardbird_total: int | None = None
    yardbird_at_depth: int | None = None


def delta(current, previous):
    return current - previous if current is not None and previous is not None else None


def add_counts(first, second):
    return first + second if first is not None and second is not None else None


def native_counts(snapshot):
    if not snapshot:
        return None
    # A recorded solver snapshot omits unused counters. An absent snapshot is unknown.
    quant = int(snapshot.get("quant instantiations", 0))
    array = sum(
        int(snapshot.get(key, 0))
        for key in SOLVER_INSTANCE_STATS
        if key != "quant instantiations"
    )
    return quant, array


def depth_work(result):
    """Attribute cumulative counter changes to the depth being checked."""
    progress = result.run_progress or {}
    totals = result.unsat_instantiation_totals.copy()
    snapshots = result.native_unsat_snapshots.copy()
    late = set()
    for completion in progress.get("depth_completions", []):
        depth = completion["depth"]
        count = completion.get("total_instantiations_added")
        if count is not None:
            totals[depth] = count
        snapshot = completion.get(
            "solver_instance_counts", completion.get("z3_instance_counts")
        )
        if snapshot is not None:
            snapshots[depth] = snapshot
        if (
            result.timeout_ms is not None
            and completion["elapsed_wall_secs"] * 1000 > result.timeout_ms
        ):
            late.add(depth)
    deepest = progress.get("deepest_completed_depth")
    if deepest is None:
        deepest = max(totals.keys() | snapshots.keys(), default=-1)
    outcomes = {
        d: "after deadline" if d in late else "completed" for d in range(deepest + 1)
    }
    current = progress.get("current_depth")
    if current is not None and current > deepest:
        outcomes[current] = progress.get("termination_reason") or "unfinished"
        totals[current] = progress.get("total_instantiations_added")
        snapshots[current] = (
            progress.get("solver_instance_counts", progress.get("z3_instance_counts"))
            or result.native_terminal_snapshot
        )

    previous_depth = -1
    previous_installed = 0
    previous_quant = previous_array = 0
    for depth, outcome in outcomes.items():
        if depth != previous_depth + 1:
            previous_installed = previous_quant = previous_array = None
        installed = totals.get(depth)
        yardbird_added = delta(installed, previous_installed)
        counts = native_counts(snapshots.get(depth))
        quant, array = counts if counts is not None else (None, None)
        quant_added = delta(quant, previous_quant)
        array_added = delta(array, previous_array)

        if result.uses_native_counts:
            total = add_counts(quant, array)
            added = add_counts(quant_added, array_added)
            if result.strategy == "abstract":
                total = add_counts(total, installed)
                added = add_counts(added, yardbird_added)
        else:
            total, added = installed, yardbird_added
        yield DepthWork(
            depth,
            outcome,
            total,
            added,
            quant_added,
            array_added,
            installed,
            yardbird_added,
        )
        previous_depth, previous_installed = depth, installed
        previous_quant, previous_array = quant, array


def save_figure(fig, report_dir, stem, assets):
    for suffix in ("pdf", "png"):
        path = report_dir / "assets" / f"{stem}.{suffix}"
        fig.savefig(path, dpi=150, bbox_inches="tight")
        assets.append(str(path))
    plt.close(fig)
    return f'#image("assets/{stem}.png", width: 100%)'


def budget_figure(series, labels, keys, report_dir, stem, assets, maximum):
    fig, ax = plt.subplots(figsize=(9, 4.8), layout="constrained")
    right_edge = maximum * 1.25
    for index, key in enumerate(keys):
        counts = series[key]
        # A repeated budget can discharge multiple depths, including at budget zero.
        budgets = sorted({0, right_edge, *counts})
        coverage = np.cumsum([counts[b] for b in budgets])
        # Each page has up to 14 curves. Distinguish the repeated Matplotlib colors.
        ax.step(
            budgets,
            coverage,
            where="post",
            label=labels[key],
            linestyle="solid" if index < 10 else "dashed",
        )
    ax.set_xscale("symlog", linthresh=1)
    ax.set_xlim(0, right_edge)
    ax.set_ylim(bottom=0)
    ax.yaxis.set_major_locator(MaxNLocator(integer=True))
    ax.set_xlabel("Cumulative instances per input")
    ax.set_ylabel("Completed protocol–depth pairs")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=8, loc="upper left", bbox_to_anchor=(1, 1))
    return save_figure(fig, report_dir, stem, assets)


COLORS = [
    "#f3f4f5",
    "#b8bec6",
    "#eadfd0",
    "#e0f2ef",
    "#a9dcd0",
    "#65b9a6",
    "#278575",
    "#104e49",
]


def heatmap(work, grouped, labels, names, keys, start, stop, report_dir, stem, assets):
    fig, axes = plt.subplots(
        len(names),
        1,
        squeeze=False,
        layout="constrained",
        figsize=(10, len(names) * (1.05 + 0.22 * len(keys)) + 0.45),
    )
    for name, (ax,) in zip(names, axes):
        cells = np.zeros((len(keys), stop - start), dtype=int)
        for i, key in enumerate(keys):
            result = grouped[name].get(key)
            if result is None or not (
                result.run_progress or result.unsat_instantiation_totals
            ):
                cells[i, :] = 1
            for item in work.get((name, key), []):
                if not start <= item.depth < stop:
                    continue
                col = item.depth - start
                cells[i, col] = (
                    2
                    if item.added is None
                    else 3 + bisect_right([1, 10, 100, 1000], item.added)
                )
                if item.outcome != "completed":
                    marker = "×" if item.outcome == "timeout" else "•"
                    if item.outcome != "after deadline":
                        annotation = "?" if item.added is None else f"{item.added:,}"
                        if item.outcome == "timeout" and item.added is not None:
                            annotation = "≥" + annotation
                        ax.text(
                            1.01,
                            i,
                            annotation,
                            transform=ax.get_yaxis_transform(),
                            fontsize=8,
                            ha="left",
                            va="center",
                        )
                    ax.text(
                        col,
                        i,
                        marker,
                        ha="center",
                        va="center",
                        fontweight="bold",
                        color="white" if cells[i, col] >= 6 else "#742d21",
                    )
        ax.imshow(
            cells,
            cmap=ListedColormap(COLORS),
            vmin=0,
            vmax=len(COLORS) - 1,
            aspect="auto",
            interpolation="nearest",
        )
        ax.set_title(Path(name).stem, loc="left", fontsize=10)
        ax.set_yticks(range(len(keys)), [labels[k] for k in keys], fontsize=8)
        ticks = sorted({start, stop - 1, *range(start, stop, 5)})
        ax.set_xticks([d - start for d in ticks], ticks, fontsize=8)
        ax.set_xticks(np.arange(stop - start + 1) - 0.5, minor=True)
        ax.set_yticks(np.arange(len(keys) + 1) - 0.5, minor=True)
        ax.grid(which="minor", color="white", linewidth=0.6)
        ax.tick_params(which="both", length=0)
    axes[-1, 0].set_xlabel("BMC depth")
    legend = [
        "Unreached",
        "No record",
        "Count missing",
        "0",
        "1–9",
        "10–99",
        "100–999",
        "1,000+",
    ]
    fig.legend(
        [Patch(facecolor=c) for c in COLORS],
        legend,
        loc="outside lower center",
        ncol=4,
        fontsize=8,
        frameon=False,
    )
    return save_figure(fig, report_dir, stem, assets)


def matched_depth_comparison(work, grouped, labels, report_dir):
    """Pair cumulative counts at the deepest on-time completion shared by both runs."""
    completed = {
        pair: {item.depth: item.total for item in items if item.outcome == "completed"}
        for pair, items in work.items()
    }
    baselines = {
        key
        for name, key in completed
        if grouped[name][key].strategy == "concrete"
        and (grouped[name][key].solver or "z3") == "z3"
    }
    csv_rows = []
    sections = []
    for baseline in sorted(baselines):
        summary = []
        for key in labels:
            if key == baseline:
                continue
            pairs = []
            for name in sorted(grouped):
                base = completed.get((name, baseline), {})
                other = completed.get((name, key), {})
                depth = max(base.keys() & other.keys(), default=None)
                if depth is None or base[depth] is None or other[depth] is None:
                    continue
                pairs.append((base[depth], other[depth]))
                csv_rows.append(
                    (
                        name,
                        labels[baseline],
                        labels[key],
                        depth,
                        base[depth],
                        other[depth],
                    )
                )
            if pairs:
                summary.append(
                    [
                        labels[key],
                        len(pairs),
                        sum(c < b for b, c in pairs),
                        sum(c == b for b, c in pairs),
                        sum(c > b for b, c in pairs),
                        f"{sum(b for b, _ in pairs):,}",
                        f"{sum(c for _, c in pairs):,}",
                    ]
                )
        if summary:
            sections.extend(
                [
                    "#pagebreak()",
                    "= Instantiations at Matched Depths",
                    "",
                    f"Baseline: `{labels[baseline]}`. Each protocol contributes once at the deepest "
                    "bound both runs completed by the deadline. Pairs require measured counts at that bound. "
                    "Fewer, equal and more compare the configuration with the baseline. The last two "
                    "columns sum cumulative counts through those same bounds.",
                    "",
                    typst_table(
                        [
                            "Configuration",
                            "Paired",
                            "Fewer",
                            "Equal",
                            "More",
                            "Baseline total",
                            "Config. total",
                        ],
                        summary,
                        columns="(2.7fr, auto, auto, auto, auto, 1fr, 1fr)",
                    ),
                    "",
                    "Native counts include quantifier instantiations and array inferences. Yardbird "
                    "counts installations including replay. Hybrid totals include both. "
                    "Per-protocol bounds and counts are in `data/instantiations_matched_depth.csv`.",
                    "",
                ]
            )
    path = report_dir / "data" / "instantiations_matched_depth.csv"
    if not csv_rows:
        path.unlink(missing_ok=True)
        return [], {}
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            [
                "benchmark",
                "baseline",
                "configuration",
                "depth",
                "baseline_instances",
                "configuration_instances",
            ]
        )
        writer.writerows(csv_rows)
    return sections, {"instantiation_matched_depth_csv": str(path)}


def generate_instantiation_report(grouped, labels, report_dir):
    work = {}
    for name, results in grouped.items():
        if not name.lower().endswith(".vmt"):
            continue
        for key, result in results.items():
            if result.strategy == "abstract" or result.uses_native_counts:
                work[name, key] = list(depth_work(result))
    csv_path = report_dir / "data" / "instantiations_by_depth.csv"
    sections, matched_exports = matched_depth_comparison(
        work, grouped, labels, report_dir
    )
    if not any(work.values()):
        csv_path.unlink(missing_ok=True)
        return [], {}
    names = sorted({name for name, _ in work})
    keys = [key for key in labels if any((name, key) in work for name in names)]
    series = {key: Counter() for key in keys}
    missing = Counter()
    with csv_path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            [
                "benchmark",
                "strategy",
                "strategy_id",
                "depth",
                "outcome",
                "total_instantiations_added",
                "instantiations_at_depth",
                "count_source",
                "cumulative_instances",
                "z3_quant_instantiations_at_depth",
                "z3_array_lemmas_at_depth",
                "completion_wall_secs",
                "wall_secs_at_depth",
                "cvc5_quant_instantiations_at_depth",
                "cvc5_array_inferences_at_depth",
                "yardbird_instantiations_at_depth",
                "native_instances_at_depth",
            ]
        )
        for (name, key), items in sorted(work.items()):
            result = grouped[name][key]
            solver = result.solver or "z3"
            source = "yardbird"
            if result.uses_native_counts:
                source = f"{solver}_native"
                if result.strategy == "abstract":
                    source = f"yardbird+{source}"
            times = {
                entry["depth"]: entry["elapsed_wall_secs"]
                for entry in (result.run_progress or {}).get("depth_completions", [])
            }
            for item in items:
                elapsed = times.get(item.depth)
                previous = 0 if item.depth == 0 else times.get(item.depth - 1)
                seconds = (
                    elapsed - previous
                    if elapsed is not None and previous is not None
                    else None
                )
                writer.writerow(
                    [
                        name,
                        labels[key],
                        key,
                        item.depth,
                        item.outcome,
                        item.yardbird_total,
                        item.added,
                        source,
                        item.total,
                        item.quant_at_depth if solver == "z3" else None,
                        item.array_at_depth if solver == "z3" else None,
                        elapsed,
                        seconds,
                        item.quant_at_depth if solver == "cvc5" else None,
                        item.array_at_depth if solver == "cvc5" else None,
                        item.yardbird_at_depth,
                        add_counts(item.quant_at_depth, item.array_at_depth),
                    ]
                )
                if item.outcome == "completed":
                    if item.total is None:
                        missing[key] += 1
                    else:
                        series[key][item.total] += 1

    assets = []
    maximum = max([1] + [max(counts, default=0) for counts in series.values()])
    metric_note = (
        "Concrete solvers count native quantifier instantiations and read-over-write "
        "and extensionality inferences. Hybrid configurations add native counts and Yardbird "
        "installations. A missing component leaves the combined count unknown. "
        if any(
            result.uses_native_counts
            for results in grouped.values()
            for result in results.values()
        )
        else ""
    ) + "Yardbird counts installed instances, including replay."
    for i in range(0, len(keys), 14):
        page_keys = keys[i : i + 14]
        # A legacy run with no recorded costs cannot supply a coverage curve.
        plot_keys = [
            key
            for key in page_keys
            if series[key]
            or (not missing[key] and any(work.get((name, key)) for name in names))
        ]
        if plot_keys:
            sections.extend(
                [
                    "#pagebreak()",
                    "= Coverage vs. Instantiation Budget",
                    "",
                    "Higher curves mean more completed bounds at the same budget. Each bound with a measured "
                    "count contributes once, including "
                    "earlier bounds from timed-out runs. Work at the interrupted bound earns no coverage. "
                    + metric_note,
                    "",
                    budget_figure(
                        series,
                        {
                            key: (
                                f"{labels[key]} ({series[key].total()}/{series[key].total() + missing[key]} measured)"
                                if missing[key]
                                else labels[key]
                            )
                            for key in plot_keys
                        },
                        plot_keys,
                        report_dir,
                        f"instantiation_budget_{i + 1}",
                        assets,
                        maximum,
                    ),
                    "",
                ]
            )
            if any(missing[k] for k in page_keys):
                sections.append(
                    "Historical completed bounds with missing counts are omitted. "
                    "These curves show only measured coverage."
                )
        # Split both axes to retain legible policy labels and cells on printed pages.
        # Long requested horizons may contain thousands of entirely unreached depths.
        horizon = 1 + max(
            (
                item.depth
                for (_, key), items in work.items()
                if key in page_keys
                for item in items
            ),
            default=-1,
        )
        for row in range(0, len(names), 2):
            for start in range(0, horizon, 30):
                stem = f"instantiation_depths_{i + 1}_{row + 1}_{start}"
                sections.extend(
                    [
                        "#pagebreak()",
                        "= Instantiations at Each Depth",
                        "",
                        metric_note + " Color shows instances added during each bound. "
                        "A cross marks a timeout and a dot marks another unfinished or late "
                        "bound. In the margin, ≥ marks a lower bound and ? means the final count was unavailable. "
                        "Exact counts and outcomes are in `data/instantiations_by_depth.csv`.",
                        "",
                        heatmap(
                            work,
                            grouped,
                            labels,
                            names[row : row + 2],
                            page_keys,
                            start,
                            min(start + 30, horizon),
                            report_dir,
                            stem,
                            assets,
                        ),
                        "",
                    ]
                )
    return sections, {
        **matched_exports,
        "instantiation_depth_csv": str(csv_path),
        "instantiation_depth_assets": assets,
    }
