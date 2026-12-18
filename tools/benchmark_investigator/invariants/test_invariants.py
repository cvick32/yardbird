"""Run with the investigator environment and the translator requirements."""

import json
import os
import subprocess
import sys

import pytest
import z3

from benchmark_investigator.artifacts import read_json

from .__main__ import Proposal, grade
from .tasks import NEGATIVE, ROOT, prepare, source_path


def test_private_material_is_stripped_and_all_goals_are_preserved(tmp_path):
    task = prepare("""
mutable relation p()
mutable relation q()
init !p & !q
transition flip()
    modifies q
    new(q)
safety !p
safety !q
# hidden trick
invariant !q
definition answer() = !p & !q
""")
    assert not any(s in task.source for s in ("hidden", "answer", "invariant"))
    result = grade(task, Proposal(clauses=[]), tmp_path, 1000)
    assert result["verdict"] == "cti"
    assert result["feedback"]["goal"] == 1
    assert result["feedback"]["model"]["tables"]["q'"] == [[]]
    assert (tmp_path / "cti.vmt").is_file()


def test_reject_unmarked_safety():
    with pytest.raises(ValueError, match="explicit safety"):
        prepare("mutable relation p()\ntransition noop() = p\ninvariant p")


@pytest.mark.parametrize(
    "clause",
    [
        "holds_lock(N) axiom false",
        "holds_lock(N) init false",
        "holds_lock(N) safety true",
        "holds_lock'(N)",
        "new(holds_lock(N))",
        "mutex",
        "undefined(N)",
        "invariant !lock_msg(N)",
    ],
)
def test_untrusted_formula_cannot_change_task(tmp_path, clause):
    task = prepare(source_path("lockserv").read_text())
    result = grade(task, Proposal(clauses=[clause]), tmp_path, 1000)
    assert result["verdict"] == "invalid"


def test_reject_initial_failure_and_vacuous_init(tmp_path):
    source = source_path("lockserv").read_text()
    task = prepare(source)
    assert (
        grade(task, Proposal(clauses=["!server_holds_lock"]), tmp_path / "bad", 1000)["verdict"]
        == "initial_violation"
    )
    empty = prepare(source + "\ninit !server_holds_lock\n")
    assert grade(empty, Proposal(clauses=[]), tmp_path / "empty", 1000)["verdict"] == "empty_init"


def test_delayed_report_requires_a_new_invariant(tmp_path):
    task = prepare(source_path("delayed_reports").read_text())
    old = prepare(source_path("paxos_epr").read_text())
    result = grade(task, Proposal(clauses=old.reference), tmp_path / "old", 2000)
    assert result["verdict"] == "cti"
    assert result["feedback"]["action"] == "propose"
    reference = grade(task, Proposal(clauses=task.reference), tmp_path / "reference", 2000)
    assert reference["verdict"] == "inductive"
    assert len(reference["checks"]) == 81


def test_deliberately_unsafe_control_does_not_pass(tmp_path):
    task = prepare(source_path(NEGATIVE).read_text())
    report = grade(task, Proposal(clauses=task.reference), tmp_path, 1000)
    assert report["verdict"] == "cti"
    assert report["feedback"]["action"] == "recv_unlock"


def test_one_unknown_prevents_acceptance(tmp_path, monkeypatch):
    task = prepare(source_path("lockserv").read_text())
    original = z3.Solver.check
    first_step = 1 + len(task.model.properties) + len(task.reference)
    calls = iter(range(100))

    def interrupted(solver):
        return z3.unknown if next(calls) == first_step else original(solver)

    monkeypatch.setattr(z3.Solver, "check", interrupted)
    report = grade(task, Proposal(clauses=task.reference), tmp_path, 1000)
    assert report["verdict"] == "unknown"
    assert report["feedback"]["action"] == "send_lock"


def test_one_step_export_reproduces_lock_failure_with_yardbird(tmp_path):
    binary = ROOT / "target/release/yardbird"
    if not binary.exists():
        pytest.skip("requires release Yardbird")
    task = prepare(source_path("lockserv").read_text())
    report = grade(task, Proposal(clauses=[]), tmp_path, 1000)
    assert report["feedback"]["action"] == "recv_grant"
    result = subprocess.run(
        [binary, "-f", tmp_path / "cti.vmt", "-d", "2", "--strategy", "concrete", "--json-output"],
        capture_output=True,
        timeout=10,
        check=False,
    )
    progress = json.loads(result.stdout)["run_progress"]
    assert progress["termination_reason"] == "counterexample"
    assert progress["current_depth"] == 1


def test_agent_retry_and_offline_replay(tmp_path):
    fake = tmp_path / "fake"
    fake.write_text(f"""#!{sys.executable}
import json, sys
from pathlib import Path
assert '--json' in sys.argv
prompt = sys.stdin.read()
assert 'RUN' not in prompt and 'invariant msg(D)' not in prompt and 'primary_backup' not in prompt
context = json.loads(prompt.split('CONTEXT:')[1])
clauses = []
if context['previous']:
    last = context['previous'][-1]
    assert last['verdict'] == 'cti' and last['feedback']['action'] == 'recv'
    assert 'msg' in last['feedback']['model']['tables']
    clauses = ['msg(D) -> le(D, primary)']
path = Path(sys.argv[sys.argv.index('--output-last-message')+1])
path.write_text(json.dumps(dict(clauses=clauses)))
print(json.dumps(dict(type='turn.completed', usage=dict(input_tokens=12))))
""")
    fake.chmod(0o755)
    command = [sys.executable, "-m", "tools.benchmark_investigator.invariants"]
    live, replay = tmp_path / "live", tmp_path / "replay"
    subprocess.run(
        command
        + [
            "--live",
            "--model",
            "fake",
            "--tasks",
            "misc/primary_backup",
            "--attempts",
            "3",
            "--output",
            str(live),
        ],
        cwd=ROOT,
        check=True,
        env={**os.environ, "CODEX_EXECUTABLE": str(fake)},
    )
    rows = read_json(live / "summary.json")
    assert [r["verdict"] for r in rows] == ["cti", "inductive"]
    assert rows[0]["usage"]["input_tokens"] == 12
    saved = live / "proposals.json"
    offline = command + ["--replay", str(saved), "--output"]
    subprocess.run(
        offline + [str(replay)],
        cwd=ROOT,
        check=True,
        env={**os.environ, "CODEX_EXECUTABLE": "/missing"},
    )
    rerun = read_json(replay / "summary.json")
    assert [(r["verdict"], r["model_calls"]) for r in rerun] == [("cti", 0), ("inductive", 0)]
    data = read_json(saved)
    data["misc/primary_backup"]["public_sha256"] = "0" * 64
    saved.write_text(json.dumps(data))
    result = subprocess.run(
        offline + [str(tmp_path / "drift")], cwd=ROOT, capture_output=True, check=False
    )
    assert result.returncode and b"Protocol drift" in result.stderr
