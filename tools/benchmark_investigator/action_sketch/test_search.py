"""Exercise the scheduler on a tiny protocol where only arm, fire reaches bad."""

import pytest
import z3

from .replay import replay_query
from .search import Problem, solve

VMT = """
(declare-sort N 0)
(declare-fun armed () Bool)
(declare-fun armed_next () Bool)
(declare-fun bad () Bool)
(declare-fun bad_next () Bool)
(define-fun link_0 () Bool (! armed :next armed_next))
(define-fun link_1 () Bool (! bad :next bad_next))
; action: arm
(define-fun action_0 () Bool (and (not armed) armed_next (= bad_next bad)))
; action: fire
(define-fun action_1 () Bool (and armed (= armed_next armed) bad_next))
(define-fun init () Bool (! (and (not armed) (not bad)) :init true))
(define-fun trans () Bool (! (or action_0 action_1) :trans true))
(define-fun property () Bool (! (not bad) :invar-property 0))
"""


def run(plan, source=VMT, budget=1000):
    p = Problem.parse(source)
    scope = p.scope(2)
    return solve(p, p.compile(scope, 3), scope, plan, 0, budget)


@pytest.mark.parametrize("plan", [["arm", "fire"], ["*", "fire"], ["*", "*"]])
def test_correct_schedule(plan):
    r = run(plan)
    assert r["status"] == "sat"
    assert len(r["attempts"]) == 1
    assert [s["action"] for s in r["steps"]] == ["arm", "fire"]
    solver = z3.Solver()
    solver.from_string(replay_query(VMT, r["scope"], r["steps"]))
    assert solver.check() == z3.sat


def test_release_only_implicated_pin():
    r = run(["fire", "*"])
    assert r["status"] == "sat"
    assert r["attempts"][0]["outcome"] == "unsat"
    assert r["attempts"][0]["release"] == [0]
    assert r["attempts"][1]["pinned"] == []
    assert [s["action"] for s in r["steps"]] == ["arm", "fire"]


def test_wrong_depth_falls_back():
    r = run(["*"])
    assert r["status"] == "sat"
    assert [t["depth"] for t in r["attempts"]] == [1, 0, 2]
    assert [t["depth"] for t in run(None)["attempts"]] == [0, 1, 2]


def test_no_counterexample_and_exhausted_budget():
    r = run(["arm", "fire"], VMT.replace("(not bad) :invar-property", "true :invar-property"))
    assert r["status"] == "bounded_unsat"
    assert {t["depth"] for t in r["attempts"]} == {0, 1, 2, 3}
    assert run(None, budget=0)["status"] == "timeout"


def test_initial_violation():
    r = run(["fire"], VMT.replace("(not bad) :invar-property", "bad :invar-property"))
    assert r["status"] == "sat" and r["steps"] == []


@pytest.mark.parametrize("plan", [[], ["missing"], ["arm"] * 4, "*"])
def test_invalid_hint(plan):
    with pytest.raises(ValueError, match="Invalid action sketch"):
        run(plan)


def test_rigid_array_and_parameter_completion():
    vmt = """
    (declare-sort N 0)
    (declare-fun leader () (Array N Bool))
    (declare-fun leader_next () (Array N Bool))
    (declare-fun bad () Bool)
    (declare-fun bad_next () Bool)
    (define-fun link_0 () (Array N Bool) (! leader :next leader_next))
    (define-fun link_1 () Bool (! bad :next bad_next))
    ; action: elect
    (define-fun action_0 () Bool (exists ((n N)) (and (select leader n) bad_next)))
    (define-fun init () Bool (! (not bad) :init true))
    (define-fun trans () Bool (! (and action_0 (= leader_next leader)) :trans true))
    (define-fun property () Bool (! (not bad) :invar-property 0))
    """
    r = run(["elect"], vmt)
    assert r["status"] == "sat"
    assert r["steps"][0]["parameters"][0] in {"N_d0", "N_d1"}
    solver = z3.Solver()
    solver.from_string(replay_query(vmt, r["scope"], r["steps"]))
    assert solver.check() == z3.sat


def test_repetition_is_data_and_occurrences_are_independent():
    from .__main__ import instantiate

    template = [{"repeat": "N-1", "action": "arm"}, "*"]
    assert instantiate(template, 3) == ["arm", "arm", "*"]
    assert instantiate(template, 2) == ["arm", "*"]
    assert run(instantiate(template, 2))["status"] == "sat"
    with pytest.raises(ValueError):
        instantiate([{"repeat": "N+7", "action": "arm"}], 3)
