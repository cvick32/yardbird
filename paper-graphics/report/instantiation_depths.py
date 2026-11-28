"""Yardbird installation counts by BMC depth, including unfinished attempts."""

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


@dataclass(frozen=True)
class DepthWork:
    depth: int
    outcome: str
    total: int | None
    added: int | None


def depth_work(result):
    """Attribute cumulative counter changes to the depth being checked."""
    progress = result.run_progress or {}
    totals = result.unsat_instantiation_totals.copy()
    late = set()
    for completion in progress.get("depth_completions", []):
        depth = completion["depth"]
        count = completion.get("total_instantiations_added")
        if count is not None:
            totals[depth] = count
        if (
            result.timeout_ms is not None
            and completion["elapsed_wall_secs"] * 1000 > result.timeout_ms
        ):
            late.add(depth)
    deepest = progress.get("deepest_completed_depth")
    if deepest is None:
        deepest = max(totals, default=-1)
    previous = 0
    for depth in range(deepest + 1):
        total = totals.get(depth)
        added = total - previous if total is not None and previous is not None else None
        yield DepthWork(depth, "after deadline" if depth in late else "completed", total, added)
        previous = total
    current = progress.get("current_depth")
    if current is not None and current > deepest:
        total = progress.get("total_instantiations_added")
        added = total - previous if total is not None and previous is not None else None
        yield DepthWork(current, progress.get("termination_reason") or "unfinished", total, added)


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
    for key in keys:
        counts = series[key]
        # A repeated budget can discharge multiple depths, including at budget zero.
        budgets = sorted({0, right_edge, *counts})
        coverage = np.cumsum([counts[b] for b in budgets])
        ax.step(budgets, coverage, where="post", label=labels[key])
    ax.set_xscale("symlog", linthresh=1)
    ax.set_xlim(0, right_edge)
    ax.set_ylim(bottom=0)
    ax.yaxis.set_major_locator(MaxNLocator(integer=True))
    ax.set_xlabel("Cumulative Yardbird instances per input")
    ax.set_ylabel("Completed protocol–depth pairs")
    ax.grid(axis="y", alpha=0.25)
    ax.legend(fontsize=8, loc="upper left", bbox_to_anchor=(1, 1))
    return save_figure(fig, report_dir, stem, assets)


COLORS = ["#f3f4f5", "#b8bec6", "#eadfd0", "#e0f2ef", "#a9dcd0", "#65b9a6", "#278575", "#104e49"]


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
            if result is None or not (result.run_progress or result.unsat_instantiation_totals):
                cells[i, :] = 1
            for item in work.get((name, key), []):
                if not start <= item.depth < stop:
                    continue
                col = item.depth - start
                cells[i, col] = (
                    2 if item.added is None else 3 + bisect_right([1, 10, 100, 1000], item.added)
                )
                if item.outcome != "completed":
                    marker = "×" if item.outcome == "timeout" else "•"
                    if item.added is not None and item.outcome != "after deadline":
                        ax.text(
                            1.01,
                            i,
                            f"≥{item.added:,}" if item.outcome == "timeout" else f"{item.added:,}",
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
    legend = ["Unreached", "No record", "Count missing", "0", "1–9", "10–99", "100–999", "1,000+"]
    fig.legend(
        [Patch(facecolor=c) for c in COLORS],
        legend,
        loc="outside lower center",
        ncol=4,
        fontsize=8,
        frameon=False,
    )
    return save_figure(fig, report_dir, stem, assets)


def generate_instantiation_report(grouped, labels, report_dir):
    work = {}
    for name, results in grouped.items():
        if not name.lower().endswith(".vmt"):
            continue
        for key, result in results.items():
            if result.strategy == "abstract":
                work[name, key] = list(depth_work(result))
    csv_path = report_dir / "data" / "instantiations_by_depth.csv"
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
            ]
        )
        for (name, key), items in sorted(work.items()):
            for item in items:
                writer.writerow(
                    [name, labels[key], key, item.depth, item.outcome, item.total, item.added]
                )
                if item.outcome == "completed":
                    if item.total is None:
                        missing[key] += 1
                    else:
                        series[key][item.total] += 1

    sections = []
    assets = []
    maximum = max([1] + [max(counts, default=0) for counts in series.values()])
    for i in range(0, len(keys), 10):
        page_keys = keys[i : i + 10]
        # A legacy run with no recorded costs cannot supply a coverage curve.
        plot_keys = [
            key
            for key in page_keys
            if series[key] or (not missing[key] and any(work.get((name, key)) for name in names))
        ]
        if plot_keys:
            sections.extend(
                [
                    "#pagebreak()",
                    "= Coverage vs. Instantiation Budget",
                    "",
                    "Each completed bound contributes once at its cumulative Yardbird "
                    "installation count. Earlier bounds from timed-out runs count. "
                    "Concrete solver instantiations are excluded.",
                    "",
                    budget_figure(
                        series,
                        labels,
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
            (item.depth for (_, key), items in work.items() if key in page_keys for item in items),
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
                        "Color shows instances added during that bound, including replay. "
                        "A cross marks a timeout and a dot marks another unfinished or late "
                        "bound. The right margin gives the observed count. ≥ marks a lower bound. "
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
        "instantiation_depth_csv": str(csv_path),
        "instantiation_depth_assets": assets,
    }
