"""Compare free finite BMC with frozen action-name hints, without reading the answer key."""

import argparse
import csv
import gzip
import hashlib
import json
import random
import subprocess
from pathlib import Path
from time import perf_counter

import z3

from .replay import replay_query
from .search import Problem, solve


def instantiate(actions, size):
    """Expand the one supported repetition rule. N is the default scope size."""
    if not isinstance(actions, list):
        raise TypeError("Expected a list of action names or repetitions")
    plan = []
    for item in actions:
        match item:
            case str(name):
                plan.append(name)
            case {"repeat": "N-1", "action": str(name)} if len(item) == 2:
                plan.extend([name] * (size - 1))
            case _:
                raise ValueError(f"Invalid action or repetition: {item!r}")
    return plan


def variants(hints, seed):
    scrambled = hints.copy()
    random.Random(seed + 107).shuffle(scrambled)
    return [
        ("ascending", None),
        ("length", ["*"] * len(hints)),
        ("scrambled", scrambled),
        ("guided", hints),
    ]


def verify(vmt, run, output):
    start = perf_counter()
    query = replay_query(vmt, run["scope"], run["steps"]).encode()
    digest = hashlib.sha256(query).hexdigest()
    path = output / "replays" / f"{digest}.smt2.gz"
    path.write_bytes(gzip.compress(query, compresslevel=1, mtime=0))
    run["replay"] = str(path.relative_to(output))
    for backend, cmd in [
        ("z3", ["z3", "-in", "-t:5000"]),
        ("cvc5", ["cvc5", "--lang=smt2", "--quiet", "--tlimit-per=5000"]),
    ]:
        answer = subprocess.run(cmd, input=query, capture_output=True, timeout=10, check=True)
        run[backend] = answer.stdout.decode().strip()
        if run[backend] != "sat":
            raise RuntimeError(f"{path} replay failed in {backend}: {run[backend]}")
    run["replay_ms"] = (perf_counter() - start) * 1000


def experiment(task, hints, args):
    start = perf_counter()
    text = task.read_text()
    problem = Problem.parse(text)
    scope = problem.scope(args.size)
    schedule = instantiate(hints, args.size)
    if not 1 <= len(schedule) <= args.bound or any(
        a != "*" and a not in problem.actions for a in schedule
    ):
        raise ValueError(f"Bad action or length outside bound for {task}: {schedule}")
    compiled = problem.compile(scope, args.bound)
    compile_ms = (perf_counter() - start) * 1000
    for seed in range(args.first_seed, args.first_seed + args.seeds):
        arms = variants(schedule, seed)
        random.Random(f"{task.stem}/{seed}").shuffle(arms)
        for name, plan in arms:
            run = solve(problem, compiled, scope, plan, seed, args.budget_ms)
            run.update(
                task=task.stem,
                arm=name,
                bound=args.bound,
                compile_ms=compile_ms,
                sha256=hashlib.sha256(text.encode()).hexdigest(),
            )
            if run["status"] == "sat":
                verify(text, run, args.output)
            yield run


def summary(r):
    trace = r["steps"]
    n = len(trace) if trace is not None else None
    return {
        "task": r["task"],
        "seed": r["seed"],
        "arm": r["arm"],
        "status": r["status"],
        "depth": n,
        "calls": len(r["attempts"]),
        "released": sum(len(x.get("release", [])) for x in r["attempts"]),
        "first": r["attempts"][0]["outcome"] if r["attempts"] else "",
        "compile_ms": round(r["compile_ms"], 2),
        "setup_ms": round(r["setup_ms"], 2),
        "search_ms": round(r["search_ms"], 2),
        "replay_ms": round(r.get("replay_ms", 0), 2),
        "replay": r.get("replay", ""),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tasks", type=Path, help="Directory of trusted pilot VMT files")
    parser.add_argument(
        "hints", type=Path, help="Directory of <stem>.json files with an actions list"
    )
    parser.add_argument("output", type=Path, help="New output directory")
    parser.add_argument("--bound", type=int, default=10)
    parser.add_argument("--size", type=int, default=2)
    parser.add_argument("--budget-ms", type=int, default=1000)
    parser.add_argument("--seeds", type=int, default=3)
    parser.add_argument("--first-seed", type=int, default=0)
    args = parser.parse_args()
    tasks = sorted(args.tasks.glob("*.vmt"))
    if (
        not tasks
        or min(args.bound, args.size, args.seeds, args.budget_ms) < 1
        or args.first_seed < 0
    ):
        parser.error("Supply at least one VMT and positive bounds, seeds and budget.")
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / "replays").mkdir()
    config = {
        **vars(args),
        "z3": z3.get_version_string(),
        "cvc5": subprocess.check_output(["cvc5", "--version"], text=True).splitlines()[0],
    }
    (args.output / "config.json").write_text(json.dumps(config, default=str, indent=2) + "\n")
    with (
        (args.output / "results.jsonl").open("w") as log,
        (args.output / "results.csv").open("w", newline="") as table,
    ):
        writer = None
        for task in tasks:
            hints = json.loads((args.hints / (task.stem + ".json")).read_text())["actions"]
            for run in experiment(task, hints, args):
                print(json.dumps(run), file=log, flush=True)
                row = summary(run)
                if writer is None:
                    writer = csv.DictWriter(table, fieldnames=row)
                    writer.writeheader()
                writer.writerow(row)
                table.flush()
                print(
                    row["task"],
                    row["seed"],
                    row["arm"],
                    row["status"],
                    row["depth"],
                    row["search_ms"],
                    flush=True,
                )


if __name__ == "__main__":
    main()
