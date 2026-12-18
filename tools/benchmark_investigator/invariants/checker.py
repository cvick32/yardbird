"""Independent Z3 induction checks over the relational mypyvy fragment."""

from dataclasses import replace
from itertools import product
from pathlib import Path
from time import monotonic

import z3
from tools.benchmark_translation.core import Model, neg, safe, sexpr, sha256

from benchmark_investigator.artifacts import write_json


def relational(t):
    """Replace complete read chains by source relation/function applications."""
    if not isinstance(t, list):
        return t
    if t and t[0] == "select":
        args = []
        while isinstance(t, list) and t[0] == "select":
            args.append(relational(t[2]))
            t = t[1]
        if not isinstance(t, str):
            raise ValueError("Expected a source symbol at the head of a read")
        return [t, *reversed(args)]
    return [relational(x) for x in t]


def declarations(m):
    for sort in m.sorts:
        yield ["declare-sort", sort, "0"]
    for name, sym in m.symbols.items():
        yield ["declare-fun", safe(name), sym.args, sym.result]
        if not sym.rigid:
            yield ["declare-fun", safe(name) + "_next", sym.args, sym.result]


def obligations(m: Model):
    # Require an inhabited initial state. Never accept a vacuous proof by inconsistent init.
    init = [*m.axioms, *m.init]
    yield "inhabited", None, None, init
    for i, goal in enumerate(m.properties):
        yield "initiation", None, i, [*init, neg(goal)]
    for action, body in m.actions:
        pre = [*m.axioms, *m.properties, body, *(m.shift(a) for a in m.axioms)]
        for i, goal in enumerate(m.properties):
            yield "preservation", action, i, [*pre, neg(m.shift(goal))]


def project(m, model, limit=128):
    """Compact finite tables for the agent. Unseen interpretations stay unspecified."""
    domains = {str(s): model.get_universe(s) for s in model.sorts()}
    symbols = {str(d): d for d in model.decls()}
    tables, omitted = {}, []
    for name, sym in m.symbols.items():
        for suffix in [""] if sym.rigid else ["", "_next"]:
            label = name + ("'" if suffix else "")
            f = symbols.get(safe(name) + suffix)
            if f is None or any(not domains.get(s) for s in sym.args):
                omitted.append(label)
                continue
            rows = []
            for i, args in enumerate(product(*(domains[s] for s in sym.args))):
                if i >= limit:
                    omitted.append(label)
                    break
                value = model.eval(f(*args), model_completion=False)
                if sym.result == "Bool" and not (z3.is_true(value) or z3.is_false(value)):
                    omitted.append(label)
                    break
                if (
                    sym.result != "Bool"
                    and str(value) not in {str(v) for v in domains.get(sym.result, [])}
                    and not z3.is_int_value(value)
                ):
                    omitted.append(label)
                    break
                if not z3.is_false(value):
                    row = list(map(str, args))
                    if not z3.is_true(value):
                        row.append(str(value))
                    rows.append(row)
            else:
                tables[label] = rows
    return {
        "domains": {k: list(map(str, v)) for k, v in domains.items() if v},
        "tables": tables,
        "omitted": omitted,
    }


def check(m: Model, directory: Path, timeout_ms: int) -> dict:
    """Save standalone SMT problems. Stop at the first refutation, never at unknown."""
    directory.mkdir(parents=True, exist_ok=True)
    decls = list(map(sexpr, declarations(m)))
    results = []
    verdict = "inductive"
    feedback = {}
    for phase, action, goal, terms in obligations(m):
        lines = [*decls, *(sexpr(["assert", relational(t)]) for t in terms)]
        text = "\n".join([f"(set-option :timeout {timeout_ms})", *lines, "(check-sat)", ""])
        path = directory / f"{len(results):03}.smt2"
        path.write_text(text)
        # Isolate the solver, including its symbol numbering, from previous proposals.
        solver = z3.Solver(ctx=z3.Context())
        solver.from_string("\n".join(lines))
        solver.set(timeout=timeout_ms)
        start = monotonic()
        status = solver.check()
        row = {
            "phase": phase,
            "action": action,
            "goal": goal,
            "result": str(status),
            "file": path.name,
            "seconds": monotonic() - start,
        }
        results.append(row)
        if status == z3.unknown:
            row["reason"] = solver.reason_unknown()
            if verdict == "inductive":
                verdict = "unknown"
                feedback = dict(row)
            continue
        if phase == "inhabited":
            if status == z3.unsat:
                verdict, feedback = "empty_init", dict(row)
                break
            continue
        if status == z3.sat:
            verdict = "cti" if action else "initial_violation"
            model = solver.model()
            (directory / "model.smt2").write_text(model.sexpr())
            feedback = {**row, "model": project(m, model)}
            if action:
                # Same failing obligation as a one-step Yardbird query. The initial
                # state is arbitrary under J. Only the selected action is enabled.
                query = replace(
                    m,
                    init=m.properties,
                    properties=[m.properties[goal]],
                    actions=[a for a in m.actions if a[0] == action],
                    notes=["Init is the proposed invariant. Check one transition with -d 2."],
                )
                vmt = query.render(path.name, sha256(text.encode()))
                (directory / "cti.vmt").write_text(
                    "\n".join(
                        line for line in vmt.splitlines() if not line.startswith("; Regenerate:")
                    )
                    + "\n"
                )
            break
    report = {"verdict": verdict, "feedback": feedback, "checks": results}
    write_json(directory / "check.json", report)
    return report
