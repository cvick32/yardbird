"""Finite search with an optional, retractable sequence of action names.

Only the generated mypyvy VMT dialect is supported. The search uses first-order
functions on finite sorts. replay.py checks traces separately with native arrays.
"""

from dataclasses import dataclass
from itertools import product
from time import perf_counter

import z3
from tools.benchmark_translation.core import both, either, sexpr

from .vmt import parse_vmt


def expand(t, dom, env):
    """Expand quantified variables and lower complete nested reads to applications."""
    if isinstance(t, str):
        return env.get(t, t)
    if t[0] in ("forall", "exists"):
        names, sorts = zip(*t[1], strict=True)
        values = product(*(dom[s] for s in sorts))
        join = both if t[0] == "forall" else either
        return join(
            [expand(t[2], dom, {**env, **dict(zip(names, xs, strict=True))}) for xs in values]
        )
    if t[0] == "select":
        indices = []
        while isinstance(t, list) and t[0] == "select":
            indices.append(expand(t[2], dom, env))
            t = t[1]
        if not isinstance(t, str):
            raise ValueError("Expected a complete read from a state variable")
        return [env[t], *reversed(indices)]
    return [expand(x, dom, env) for x in t]


def signature(sort):
    args = []
    while isinstance(sort, list) and sort[0] == "Array":
        args.append(sort[1])
        sort = sort[2]
    return args, sort


@dataclass
class Problem:
    sorts: list
    decls: dict
    links: dict
    actions: dict
    init: list
    common: list
    prop: list

    @classmethod
    def parse(cls, text):
        sorts, state, links, actions, init, common, prop = parse_vmt(text)
        bodies = {name: body for name, (_, body) in actions.items()}
        return cls(list(sorts), state, links, bodies, init, common, prop)

    def scope(self, size):
        # Public, deterministic scope policy per sort, shared across every arm.
        fixed = {
            "s_round": 3,
            "s_ticket": 3,
            "s_epoch": 3,
            "s_loc": 6,
            "s_proc": 2,
            "s_inst": 1,
            "s_key": 1,
        }
        return {s: fixed.get(s, size) for s in self.sorts}

    def compile(self, scope, bound):
        """Return SMT text and the top-level parameters of each action at each step."""
        if set(scope) != set(self.sorts) or any(
            type(n) is not int or n < 1 for n in scope.values()
        ):
            raise ValueError("Expected a positive size per sort")
        dom = {s: [f"{s}_d{i}" for i in range(scope[s])] for s in self.sorts}
        decls = [["declare-datatype", s, [[x] for x in vals]] for s, vals in dom.items()]
        # Top-level frame equalities are the only use of whole arrays in
        # generated mypyvy VMT. Aliasing their two symbols is exact.
        rigid = {n for n, p in self.links.items() if ["=", p, n] in self.common}
        frames = [["=", self.links[n], n] for n in rigid]
        common = [x for x in self.common if x not in frames]

        def symbols(i):
            return {n: n if n in rigid else f"{n}_frame{i}" for n in self.links}

        terms = [expand(self.init, dom, symbols(0)), expand(self.prop, dom, symbols(0))]
        params = []
        for i in range(bound + 1):
            current = symbols(i)
            for n, f in current.items():
                if i == 0 or n not in rigid:
                    decls.append(["declare-fun", f, *signature(self.decls[n])])
            if i == bound:
                break
            nxt = symbols(i + 1)
            env = {**current, **{p: nxt[n] for n, p in self.links.items()}}
            slot = f"slot_{i}"
            decls.append(["declare-const", slot, "Int"])
            branches = []
            table = {}
            for idx, (name, t) in enumerate(self.actions.items()):
                bs, body = (t[1], t[2]) if isinstance(t, list) and t[0] == "exists" else ([], t)
                args = {}
                table[name] = []
                for var, sort in bs:
                    arg = f"arg_{i}_{idx}_{var}"
                    decls.append(["declare-const", arg, sort])
                    table[name].append((arg, sort))
                    args[var] = arg
                branches.append(["and", ["=", slot, str(idx)], expand(body, dom, {**env, **args})])
            params.append(table)
            terms.extend(
                [
                    both([either(branches), expand(both(common), dom, env)]),
                    expand(self.prop, dom, nxt),
                ]
            )
        text = "\n".join(map(sexpr, [*decls, *(["assert", x] for x in terms)]))
        return text, params


def solve(problem, compiled, scope, plan, seed, budget_ms):
    """Try the guessed depth first, then revert to ascending depths. No reference length is read.

    None means no hint. A list of '*' gives only a depth guess. UNSAT cores
    retract implicated action assumptions, keeping unaffected positions fixed.
    """
    started = perf_counter()
    text, params = compiled
    names = list(problem.actions)
    bound = len(params)
    if plan is not None and (
        not isinstance(plan, list)
        or not 1 <= len(plan) <= bound
        or any(x not in names and x != "*" for x in plan)
    ):
        raise ValueError(f"Invalid action sketch {plan!r}")
    ctx = z3.Context()
    fs = z3.parse_smt2_string(text, ctx=ctx)
    if len(fs) != 2 + 2 * bound:
        raise ValueError("Invalid unrolling")
    solver = z3.Solver(ctx=ctx)
    solver.set(random_seed=seed)
    solver.add(fs[0])
    stack = 0
    attempts = []
    ready = perf_counter()
    result = {
        "plan": plan,
        "seed": seed,
        "budget_ms": budget_ms,
        "scope": scope,
        "attempts": attempts,
        "setup_ms": (ready - started) * 1000,
    }

    def finish(status, steps=None):
        result.update(status=status, steps=steps, search_ms=1000 * (perf_counter() - ready))
        return result

    depths = list(range(bound + 1))
    if plan:
        depths.remove(len(plan))
        depths.insert(0, len(plan))
    for d in depths:
        if stack > d:
            solver.pop(stack - d)
            stack = d
        while stack < d:
            solver.push()
            solver.add(fs[2 * stack + 1], fs[2 * stack + 2])  # safe prefix and transition
            stack += 1
        pins = {}
        if plan and d == len(plan):
            pins = {
                i: z3.Int(f"slot_{i}", ctx=ctx) == names.index(a)
                for i, a in enumerate(plan)
                if a != "*"
            }
        while True:
            left = budget_ms - int((perf_counter() - ready) * 1000)
            if left <= 0:
                return finish("timeout")
            solver.set(timeout=left)
            before = perf_counter()
            verdict = solver.check(z3.Not(fs[2 * d + 1]), *pins.values())
            record = {
                "depth": d,
                "pinned": sorted(pins),
                "outcome": str(verdict),
                "ms": round(1000 * (perf_counter() - before), 3),
            }
            attempts.append(record)
            if verdict == z3.sat:
                model = solver.model()
                vals = {str(n): str(model[n]) for n in model.decls() if n.arity() == 0}
                steps = []
                for i in range(d):
                    a = names[int(vals[f"slot_{i}"])]
                    steps.append(
                        {
                            "action": a,
                            "parameters": [
                                vals.get(arg, sort + "_d0") for arg, sort in params[i][a]
                            ],
                        }
                    )
                return finish("sat", steps)
            if verdict == z3.unknown:
                record["reason"] = solver.reason_unknown()
                return finish(
                    "timeout"
                    if "timeout" in record["reason"] or "canceled" in record["reason"]
                    else "unknown"
                )
            # If no pin is required to refute this length, try another length.
            core = {x.get_id() for x in solver.unsat_core()}
            rejected = [i for i, pin in pins.items() if pin.get_id() in core]
            if not rejected:
                break
            record["release"] = rejected
            for i in rejected:
                del pins[i]
    return finish("bounded_unsat")
