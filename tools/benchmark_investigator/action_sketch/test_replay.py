import shutil
import subprocess

import pytest
from tools.benchmark_investigator.action_sketch.replay import replay_query

VMT = """
(declare-sort s_node 0)
(declare-fun seen () (Array s_node Bool))
(declare-fun after () (Array s_node Bool))
(define-fun link_0 () (Array s_node Bool) (! seen :next after))
; action: visit
(define-fun action_0 () Bool (exists ((n s_node))
  (and (not (select seen n)) (= after (store seen n true)))))
; action: wait
(define-fun action_1 () Bool (= after seen))
(define-fun init () Bool (! (forall ((n s_node)) (not (select seen n))) :init true))
(define-fun trans () Bool (! (and (or action_0 action_1) true) :trans true))
(define-fun property () Bool (! (exists ((n s_node)) (not (select seen n))) :invar-property 0))
"""
A = {"action": "visit", "parameters": ["s_node_d0"]}
B = {"action": "visit", "parameters": ["s_node_d1"]}
WAIT = {"action": "wait", "parameters": []}


@pytest.mark.parametrize("solver", [["z3", "-in"], ["cvc5", "--lang=smt2"]])
def test_replay(solver):
    if not shutil.which(solver[0]):
        pytest.skip(f"{solver[0]} unavailable")

    def check(steps, vmt=VMT):
        query = replay_query(vmt, {"s_node": 2}, steps)
        return subprocess.run(
            solver, input=query, text=True, capture_output=True, check=True, timeout=5
        ).stdout.strip()

    assert check([WAIT, A, B]) == "sat"
    assert check([A, A, B]) == "unsat"  # guard
    assert check([A, B, WAIT]) == "unsat"  # earlier violation
    assert check([A]) == "unsat"  # exact domain size
    assert check([A, B], VMT.replace("action_1) true", "action_1) (= seen after)")) == "unsat"


@pytest.mark.parametrize(
    "step",
    [dict(A, action="unknown"), dict(A, parameters=[]), B, dict(WAIT, parameters=["s_node_d0"])],
)
def test_bad_witness(step):
    with pytest.raises(ValueError):
        replay_query(VMT, {"s_node": 1}, [step])


@pytest.mark.parametrize("scope", [{}, {"s_node": 0}, {"s_node": True}, {"s_node": 2, "extra": 1}])
def test_bad_scope(scope):
    with pytest.raises(ValueError):
        replay_query(VMT, scope, [])


@pytest.mark.parametrize(
    "source",
    [
        VMT.replace("; action: wait", ""),
        VMT.replace("; action: wait", "; action: visit"),
        VMT.replace("(or action_0 action_1)", "action_1"),
        VMT + "(assert false)",
    ],
)
def test_unsupported_vmt(source):
    with pytest.raises(ValueError):
        replay_query(source, {"s_node": 2}, [A, B])
