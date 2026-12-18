"""Recover array equalities from complete, pointwise action equations."""

from scripts.encode_distributed_protocols import free_vars, symbol_key
from .core import both, read, safe
from .split_updates import combine_split_updates


def _coordinates(condition, indices):
    """Require exactly one independent equality per coordinate, with no guards."""
    if not isinstance(condition, list) or not condition:
        return None
    clauses = condition[1:] if condition[0] == 'and' else [condition]
    targets = {}
    for clause in clauses:
        match clause:
            case ['=', x, y] if x in indices:
                index, target = x, y
            case ['=', x, y] if y in indices:
                index, target = y, x
            case _:
                return None
        if index in targets or free_vars(target).intersection(indices):
            return None
        targets[index] = target
    if len(targets) == len(indices):
        return [targets[index] for index in indices]
    return None


def _store(array, coordinates, value):
    # Each inner write starts from the old row, preserving all its other cells.
    first, *rest = coordinates
    if rest:
        value = _store(['select', array, first], rest, value)
    return ['store', array, first, value]


def _point_update(array, indices, rhs):
    old = read(array, indices)
    match rhs:
        case ['ite', condition, value, otherwise] if otherwise == old:
            if free_vars(value).intersection(indices):
                return None
        case ['or', a, b] if old in (a, b):
            condition, value = (b if a == old else a), 'true'
        case ['and', prev, ['not', condition]] | ['and', ['not', condition], prev] if prev == old:
            value = 'false'
        case _:
            return None
    coordinates = _coordinates(condition, indices)
    return _store(array, coordinates, value) if coordinates else None


def rewrite_updates(model, body, *, stores):
    """Use extensionality only for fully covered arrays. Leave slices and
    conditional constraints intact, including MCMT's possibly uncovered cases.
    """
    arrays = {safe(name) + '_next': s for name, s in model.symbols.items()
              if s.args and not s.rigid}

    def visit(term, bound):
        match term:
            case ['and', *parts]:
                if stores:
                    visible = {n: s for n, s in arrays.items() if n not in bound and safe(s.name) not in bound}
                    parts = combine_split_updates(parts, visible)
                results = [visit(p, bound) for p in parts]
                return both(results) if results != term[1:] else term
            case ['exists', bindings, inner]:
                names = {symbol_key(x) for x, _ in bindings}
                return ['exists', bindings, visit(inner, bound | names)]
            case ['forall', bindings, ['and', *parts]]:
                # mypyvy sometimes binds guards and several writes together.
                # Distribute only if a write or frame can be recovered. Keep
                # any other index-dependent constraints quantified together.
                names = {symbol_key(x) for x, _ in bindings}
                outside, residual = [], []
                changed = False
                for part in parts:
                    used = names.intersection(free_vars(part))
                    if not used:
                        outside.append(part)
                        continue
                    relevant = [b for b in bindings if symbol_key(b[0]) in used]
                    scoped = ['forall', relevant, part]
                    result = visit(scoped, bound)
                    if result == scoped:
                        residual.append(part)
                    else:
                        changed = True
                        outside.append(result)
                if changed:
                    if residual:
                        outside.append(['forall', bindings, both(residual)])
                    return both(outside)
            case ['forall', bindings, ['=', lhs, rhs]]:
                indices = [symbol_key(x) for x, _ in bindings]
                names = set(indices)
                if len(names) != len(indices) or names & bound:
                    return term
                for cell, value in ((lhs, rhs), (rhs, lhs)):
                    base = cell
                    while isinstance(base, list) and base[0] == 'select':
                        base = base[1]
                    if not isinstance(base, str) or base not in arrays:
                        continue
                    symbol = arrays[base]
                    array = safe(symbol.name)
                    if {base, array} & (bound | names):
                        continue
                    if symbol.args != [ty for _, ty in bindings] or cell != read(base, indices):
                        continue
                    if value == read(array, indices):
                        return model.frame(symbol.name)
                    if stores:
                        update = _point_update(array, indices, value)
                        if update is not None:
                            return ['=', base, update]
        return term

    return visit(body, set())
