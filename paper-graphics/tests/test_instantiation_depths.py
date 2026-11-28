from collections import Counter
from dataclasses import replace
from unittest.mock import patch

from report.instantiation_depths import DepthWork, depth_work, generate_instantiation_report
from src.benchmark_parsing import BenchmarkParser, group_benchmark_results


def parse(result, progress, strategy="abstract"):
    entry = {"strategy": strategy, "depth": 5, "run_progress": progress, "result": result}
    return BenchmarkParser([])._parse_single_result("array.vmt", entry)


def test_timeout_retains_work_but_only_completed_depths_count(tmp_path):
    r = parse(
        {"Timeout": 500},
        {
            "deepest_completed_depth": 2,
            "depth_completions": [
                {"depth": 0, "total_instantiations_added": 0, "elapsed_wall_secs": 0.1},
                {"depth": 1, "total_instantiations_added": 0, "elapsed_wall_secs": 0.2},
                {"depth": 2, "total_instantiations_added": 12, "elapsed_wall_secs": 0.4},
            ],
            "current_depth": 3,
            "total_instantiations_added": 19,
            "termination_reason": "timeout",
        },
    )
    assert list(depth_work(r)) == [
        DepthWork(0, "completed", 0, 0),
        DepthWork(1, "completed", 0, 0),
        DepthWork(2, "completed", 12, 12),
        DepthWork(3, "timeout", 19, 7),
    ]
    grouped, keys = group_benchmark_results([r, replace(r, strategy="concrete")])
    labels = {key: key for key in keys}
    (tmp_path / "data").mkdir()
    (tmp_path / "assets").mkdir()
    with patch("report.instantiation_depths.budget_figure", return_value="chart") as draw:
        sections, exports = generate_instantiation_report(grouped, labels, tmp_path)
    assert draw.call_args.args[0] == {r.get_strategy_id(): Counter({0: 2, 12: 1})}
    assert "Instantiations at Each Depth" in " ".join(sections)
    assert exports["instantiation_depth_assets"]
    csv = (tmp_path / "data" / "instantiations_by_depth.csv").read_text()
    assert "3,timeout,19,7" in csv
    assert "concrete" not in csv


def test_legacy_counts_missing_counts_and_overdue_completion():
    old = parse(
        {"Failed": {"unsat_events": [{"bmc_depth": 0, "total_instantiations_added": 8}]}},
        {"deepest_completed_depth": 0, "current_depth": 1, "termination_reason": "solver_unknown"},
    )
    assert list(depth_work(old)) == [
        DepthWork(0, "completed", 8, 8),
        DepthWork(1, "solver_unknown", None, None),
    ]
    timeout = parse(
        {"Timeout": 500},
        {
            "depth_completions": [
                {"depth": 1, "elapsed_wall_secs": 0.501, "total_instantiations_added": 7}
            ],
            "deepest_completed_depth": 1,
            "current_depth": 1,
            "termination_reason": "timeout",
        },
    )
    assert list(depth_work(timeout)) == [
        DepthWork(0, "completed", None, None),
        DepthWork(1, "after deadline", 7, None),
    ]
