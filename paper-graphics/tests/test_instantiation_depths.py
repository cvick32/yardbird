import csv

import pytest
from collections import Counter
from dataclasses import replace
from unittest.mock import patch

from report.instantiation_depths import (
    DepthWork,
    depth_work,
    generate_instantiation_report,
)
from src.benchmark_parsing import BenchmarkParser, group_benchmark_results


def parse(result, progress, strategy="abstract"):
    entry = {
        "strategy": strategy,
        "depth": 5,
        "run_progress": progress,
        "result": result,
    }
    return BenchmarkParser([])._parse_single_result("array.vmt", entry)


def test_timeout_retains_work_but_only_completed_depths_count(tmp_path):
    r = parse(
        {"Timeout": 500},
        {
            "deepest_completed_depth": 2,
            "depth_completions": [
                {"depth": 0, "total_instantiations_added": 0, "elapsed_wall_secs": 0.1},
                {"depth": 1, "total_instantiations_added": 0, "elapsed_wall_secs": 0.2},
                {
                    "depth": 2,
                    "total_instantiations_added": 12,
                    "elapsed_wall_secs": 0.4,
                },
            ],
            "current_depth": 3,
            "total_instantiations_added": 19,
            "termination_reason": "timeout",
        },
    )
    assert list(depth_work(r)) == [
        DepthWork(0, "completed", 0, 0, yardbird_total=0, yardbird_at_depth=0),
        DepthWork(1, "completed", 0, 0, yardbird_total=0, yardbird_at_depth=0),
        DepthWork(2, "completed", 12, 12, yardbird_total=12, yardbird_at_depth=12),
        DepthWork(3, "timeout", 19, 7, yardbird_total=19, yardbird_at_depth=7),
    ]
    z3 = replace(r, strategy="concrete", solver="z3")
    grouped, keys = group_benchmark_results([r, z3, replace(z3, solver="cvc5")])
    labels = {key: key for key in keys}
    (tmp_path / "data").mkdir()
    (tmp_path / "assets").mkdir()
    with patch(
        "report.instantiation_depths.budget_figure", return_value="chart"
    ) as draw:
        sections, exports = generate_instantiation_report(grouped, labels, tmp_path)
    assert draw.call_args.args[0][r.get_strategy_id()] == Counter({0: 2, 12: 1})
    assert z3.get_strategy_id() not in draw.call_args.args[2]
    assert "Instantiations at Each Depth" in " ".join(sections)
    assert exports["instantiation_depth_assets"]
    with (tmp_path / "data" / "instantiations_by_depth.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 12
    z3_rows = [row for row in rows if row["count_source"] == "z3_native"]
    assert len(z3_rows) == 4
    assert all(row["instantiations_at_depth"] == "" for row in z3_rows)
    assert z3_rows[1]["wall_secs_at_depth"] == "0.1"
    assert z3_rows[3]["completion_wall_secs"] == ""
    cvc5_rows = [row for row in rows if row["count_source"] == "cvc5_native"]
    assert len(cvc5_rows) == 4
    assert all(row["instantiations_at_depth"] == "" for row in cvc5_rows)


def test_legacy_counts_missing_counts_and_overdue_completion():
    old = parse(
        {
            "Failed": {
                "unsat_events": [{"bmc_depth": 0, "total_instantiations_added": 8}]
            }
        },
        {
            "deepest_completed_depth": 0,
            "current_depth": 1,
            "termination_reason": "solver_unknown",
        },
    )
    assert list(depth_work(old)) == [
        DepthWork(0, "completed", 8, 8, yardbird_total=8, yardbird_at_depth=8),
        DepthWork(1, "solver_unknown", None, None),
    ]
    timeout = parse(
        {"Timeout": 500},
        {
            "depth_completions": [
                {
                    "depth": 1,
                    "elapsed_wall_secs": 0.501,
                    "total_instantiations_added": 7,
                }
            ],
            "deepest_completed_depth": 1,
            "current_depth": 1,
            "termination_reason": "timeout",
        },
    )
    assert list(depth_work(timeout)) == [
        DepthWork(0, "completed", None, None),
        DepthWork(
            1, "after deadline", 7, None, yardbird_total=7, yardbird_at_depth=None
        ),
    ]


@pytest.mark.parametrize(
    ("solver", "checkpoint_key"),
    [
        ("z3", "z3_instance_counts"),
        ("z3", "solver_instance_counts"),
        ("cvc5", "solver_instance_counts"),
    ],
)
def test_native_snapshots_and_timeout_checkpoints(solver, checkpoint_key):
    result = parse(
        {
            "Failed": {
                "unsat_events": [
                    {
                        "bmc_depth": 0,
                        "total_instantiations_added": 0,
                        "solver_stats_snapshot": {"quant instantiations": 8},
                    }
                ],
                "solver_statistics": {
                    "stats": {"quant instantiations": 20, "array ax2": 4}
                },
            }
        },
        {
            "deepest_completed_depth": 1,
            "depth_completions": [
                {"depth": 0, "elapsed_wall_secs": 0.1, "total_instantiations_added": 0},
                {
                    "depth": 1,
                    "elapsed_wall_secs": 0.2,
                    "total_instantiations_added": 0,
                    checkpoint_key: {"quant instantiations": 18, "array ax2": 2},
                },
            ],
            "current_depth": 2,
            "last_completed_action": "check",
            "termination_reason": "solver_unknown",
        },
        strategy="concrete",
    )
    result = replace(result, solver=solver)
    assert list(depth_work(result)) == [
        DepthWork(0, "completed", 8, 8, 8, 0, 0, 0),
        DepthWork(1, "completed", 20, 12, 10, 2, 0, 0),
        DepthWork(2, "solver_unknown", 24, 4, 2, 2),
    ]
    killed = replace(
        result,
        native_terminal_snapshot=None,
        run_progress={
            **result.run_progress,
            "termination_reason": "timeout",
        },
    )
    assert list(depth_work(killed))[-1] == DepthWork(2, "timeout", None, None)


@pytest.mark.parametrize("theory", ["array", "quantifiers"])
def test_hybrid_counts_require_both_sources(theory):
    run = parse(
        {"Timeout": 500},
        {
            "deepest_completed_depth": 1,
            "current_depth": 2,
            "termination_reason": "timeout",
            "depth_completions": [
                {
                    "depth": 0,
                    "elapsed_wall_secs": 0.1,
                    "total_instantiations_added": 3,
                    "solver_instance_counts": {
                        "quant instantiations": 7,
                        "array ax1": 2,
                    },
                },
                {
                    "depth": 1,
                    "elapsed_wall_secs": 0.2,
                    "total_instantiations_added": 8,
                    "solver_instance_counts": {
                        "quant instantiations": 9,
                        "array ax1": 4,
                    },
                },
            ],
            "total_instantiations_added": 12,
        },
    )
    work = list(depth_work(replace(run, solver="cvc5", theory=theory)))
    assert work == [
        DepthWork(0, "completed", 12, 12, 7, 2, 3, 3),
        DepthWork(1, "completed", 21, 9, 2, 2, 8, 5),
        DepthWork(2, "timeout", None, None, None, None, 12, 4),
    ]


def test_matched_comparison_uses_deepest_shared_on_time_bound(tmp_path):
    from report.instantiation_depths import matched_depth_comparison

    (tmp_path / "data").mkdir()
    z3 = replace(parse({"Timeout": 500}, {}, strategy="concrete"), solver="z3")
    candidate = replace(z3, strategy="abstract")
    labels = {"z": "Concrete", "a": "Yardbird"}
    grouped = {name: {"z": z3, "a": candidate} for name in ("shared", "missing")}
    work = {
        ("shared", "z"): [
            DepthWork(0, "completed", 0, 0),
            DepthWork(1, "completed", 8, 8),
            DepthWork(2, "timeout", None, None),
        ],
        ("shared", "a"): [
            DepthWork(0, "completed", 0, 0),
            DepthWork(1, "completed", 3, 3),
            DepthWork(2, "completed", 20, 17),
        ],
        ("missing", "z"): [
            DepthWork(0, "completed", 1, 1),
            DepthWork(1, "completed", None, None),
        ],
        ("missing", "a"): [
            DepthWork(0, "completed", 1, 1),
            DepthWork(1, "completed", 2, 1),
        ],
    }
    _, exports = matched_depth_comparison(work, grouped, labels, tmp_path)
    with open(exports["instantiation_matched_depth_csv"]) as f:
        assert list(csv.reader(f))[1:] == [
            ["shared", "Concrete", "Yardbird", "1", "8", "3"]
        ]
