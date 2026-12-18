"""Replay a concrete action sequence against the original mypyvy VMT formulas."""

from itertools import product

from tools.benchmark_translation.core import both, either, sexpr

from .vmt import parse_vmt


def replay_query(vmt: str, scope: dict[str, int], steps: list[dict]) -> str:
    """Check a first violation at len(steps) in a trusted, generated mypyvy VMT.

    A step names the source action and supplies its leading existential
    witnesses in binder order. All remaining quantifiers are expanded over
    the enum constructors, keeping array reads and equality native.
    """
    sorts, state, links, actions, init, constraints, prop = parse_vmt(vmt)
    if scope.keys() != sorts.keys() or any(type(n) is not int or n < 1 for n in scope.values()):
        raise ValueError("scope must specify a positive size for every declared sort")
    domains = {s: [f"{s}_d{i}" for i in range(scope[s])] for s in sorts}
    commands = [["set-logic", "ALL"]]
    for sort, values in domains.items():
        commands.append(["declare-datatype", sort, [[v] for v in values]])

    def ground(term, env):
        if isinstance(term, str):
            if term in ("true", "false"):
                return term
            if term not in env:
                raise ValueError(f"unbound symbol: {term}")
            return env[term]
        op, *args = term
        if op in ("forall", "exists"):
            bindings, body = args
            names, types = zip(*bindings, strict=True)
            values = product(*(domains[s] for s in types))
            join = both if op == "forall" else either
            return join(ground(body, env | dict(zip(names, row, strict=True))) for row in values)
        if op not in ("select", "store", "ite", "and", "or", "not", "=>", "=", "distinct"):
            raise ValueError(f"unsupported operator: {op}")
        return [op, *(ground(arg, env) for arg in args)]

    def frame(i):
        env = {name: f"{name}@{i}" for name in state}
        commands.extend(["declare-const", env[name], sort] for name, sort in state.items())
        return env

    current = frame(0)
    commands.append(["assert", ground(init, current)])
    for i, step in enumerate(steps):
        if step.keys() != {"action", "parameters"} or step["action"] not in actions:
            raise ValueError(f"invalid action at step {i}")
        _, body = actions[step["action"]]
        bindings = []
        if isinstance(body, list) and body[0] == "exists":
            _, bindings, body = body
        params = step["parameters"]
        if not isinstance(params, list) or len(params) != len(bindings):
            raise ValueError(f"wrong parameter count at step {i}")
        following = frame(i + 1)
        env = current | {nxt: following[name] for name, nxt in links.items()}
        commands.append(["assert", ground(prop, current)])
        commands.extend(["assert", ground(term, env)] for term in constraints)
        for (var, sort), value in zip(bindings, params, strict=True):
            if value not in domains[sort]:
                raise ValueError(f"invalid {sort} parameter at step {i}")
            env[var] = value
        commands.append(["assert", ground(body, env)])
        current = following
    commands.extend([["assert", ["not", ground(prop, current)]], ["check-sat"]])
    return "\n".join(map(sexpr, commands)) + "\n"
