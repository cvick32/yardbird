"""Timing windows paired with the completed-depth matrix."""

from collections import Counter
from dataclasses import dataclass
from math import isfinite
from pathlib import PurePosixPath
from statistics import mean

from report.protocol_depths import depth_cell
from report.typst import typst_cell, typst_table


@dataclass(frozen=True)
class Timing:
    elapsed: float
    checking: float
    refinement: float | None
    source: str

    @property
    def yardbird(self):
        return self.elapsed - self.checking


def run_timing(result):
    if result is None:
        return None
    sample = (result.run_progress or {}).get("timing")
    if sample is not None:
        elapsed = sample.get("elapsed_secs")
        checking = sample.get("solver_check_secs")
        refinement = sample.get("refinement_secs")
        source = "checkpoint"
    else:
        # Legacy timeout rows use zero as a placeholder in solver_time_s.
        # Only a real terminal statistics payload can establish a measurement.
        stats = result.solver_stats or result.native_terminal_snapshot or {}
        checking = stats.get("total_solver_time", stats.get("solver_time"))
        elapsed = result.runtime_ms / 1000
        refinement = None
        source = "terminal"
    if not all(
        isinstance(n, (int, float)) and isfinite(n) for n in (elapsed, checking)
    ):
        return None
    if elapsed <= 0 or not 0 <= checking <= elapsed:
        return None
    if refinement is not None and not 0 <= refinement <= elapsed - checking + 1e-9:
        return None
    return Timing(elapsed, checking, refinement, source)


def timing_sections(grouped, benchmarks, labels, timings):
    if not any(timings.values()):
        return []
    keys = list(labels)
    filename_counts = Counter(
        PurePosixPath(n.replace("\\", "/")).name for n in benchmarks
    )
    summary = []
    for key in keys:
        samples = [t for name in benchmarks if (t := timings[name, key]) is not None]
        refs = [t.refinement / t.elapsed for t in samples if t.refinement is not None]
        solver = mean(t.checking / t.elapsed for t in samples) if samples else None
        summary.append(
            [
                labels[key],
                f"{len(samples)} / {len(benchmarks)}",
                f"{solver:.1%}" if samples else "—",
                f"{1 - solver:.1%}" if samples else "—",
                f"{mean(refs):.1%}" if refs else "—",
                len(refs),
            ]
        )
    lines = [
        "#pagebreak()",
        "= Solver and Yardbird time",
        "",
        "Each benchmark with timing contributes equally to its strategy mean, including timeouts. "
        "Solver time covers satisfiability calls. Yardbird time covers the rest of the measured wall time. "
        "Refinement is the part spent in strategy setup, seeding, SAT handling, and installation, "
        "excluding nested solver checks.",
        "",
        typst_table(
            [
                "Strategy",
                "Timed / total",
                "Solver",
                "Yardbird",
                "Refinement",
                "Refinement N",
            ],
            summary,
            columns="(2.4fr, 1fr, 1fr, 1fr, 1fr, 1fr)",
        ),
        "",
        "Checkpoint shares use driver wall time. On timeout Garden charges the interval from the last phase change "
        "to the configured deadline to that phase. Older checkpoints may cover a shorter window. Older terminal results use process wall time and supply only the solver split. "
        "The depth CSV includes the timing source, measured seconds, and full process runtime.",
        "",
    ]
    for start in range(0, len(keys), 4):
        page_keys = keys[start : start + 4]
        ids = [f"S{i}" for i in range(start + 1, start + 1 + len(page_keys))]
        measured_names = [
            name for name in benchmarks if any(timings[name, k] for k in page_keys)
        ]
        for offset in range(0, len(measured_names), 20):
            names = measured_names[offset : offset + 20]
            rows = []
            for name in names:
                benchmark = PurePosixPath(name.replace("\\", "/"))
                label = benchmark.name.removesuffix(".vmt")
                if benchmark.parent.name + ".encoding" == label:
                    label = benchmark.parent.name
                elif filename_counts[benchmark.name] > 1:
                    label = str(benchmark.with_suffix(""))
                cells = [label]
                for key in page_keys:
                    t = timings[name, key]
                    split = "—"
                    if t:
                        ref = (
                            f"{t.refinement / t.elapsed:.0%}"
                            if t.refinement is not None
                            else "—"
                        )
                        split = f"{t.checking / t.elapsed:.0%} / {t.yardbird / t.elapsed:.0%} / {ref}"
                    cells.append(f"{depth_cell(grouped[name].get(key))}\n{split}")
                rows.append(cells)
            lines.extend(
                [
                    "#pagebreak()",
                    "= Timing by benchmark and completed depth",
                    "",
                    "Each cell gives the depth and outcome, followed by solver / Yardbird / refinement "
                    "as shares of the measured window. Refinement is included in Yardbird. The table shows benchmarks with at least one measurement for these columns. A dash marks unavailable timing.",
                    "",
                    *[
                        typst_cell(f"{i}  {labels[k]}")[1:-1] + " #linebreak()"
                        for i, k in zip(ids, page_keys)
                    ],
                    "",
                    typst_table(
                        ["Benchmark", *ids],
                        rows,
                        columns="(1.65fr, " + ", ".join(["1fr"] * len(page_keys)) + ")",
                    ),
                    "",
                ]
            )
    return lines
