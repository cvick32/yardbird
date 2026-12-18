"""Combine MCMT's local x-case and its exact all-other-processes frame."""

from scripts.encode_distributed_protocols import free_vars, symbol_key
from .core import both, safe


def _conjuncts(parts):
    for part in parts:
        match part:
            case ['and', *children]:
                yield from _conjuncts(children)
            case _:
                yield part


def combine_split_updates(parts, arrays):
    """Pair constraints within one conjunction, retaining any unmatched cases."""
    flat = list(_conjuncts(parts))
    points = {}
    for i, part in enumerate(flat):
        match part:
            case ['=', ['select', str(base), str(x)], value] if base in arrays:
                if arrays[base].args == ['Proc']:
                    points[base, x] = i, value
    if not points:
        return parts

    changed = False
    for i, part in enumerate(flat):
        match part:
            case ['forall', [[j, 'Proc']], ['=>', ['not', ['=', index, str(x)]] as guard, body]]:
                if index != j or symbol_key(j) == symbol_key(x):
                    continue
            case _:
                continue

        equations = list(_conjuncts([body]))
        remaining = []
        for eq in equations:
            match eq:
                case ['=', ['select', str(base), k], rhs] if k == j and (base, x) in points:
                    old = safe(arrays[base].name)
                    if symbol_key(j) not in (base, old) and rhs == ['select', old, j]:
                        pos, value = points.pop((base, x))
                        update = old if value == ['select', old, x] else ['store', old, x, value]
                        flat[pos] = ['=', base, update]
                        continue
            remaining.append(eq)
        if len(remaining) != len(equations):
            # The other-process guard may be vacuous on a singleton domain.
            # Drop it only when the same conjunction already enforces every
            # remaining equation independently of the bound index.
            changed = True
            redundant = all(eq in flat and symbol_key(j) not in free_vars(eq) for eq in remaining)
            flat[i] = None if redundant else ['forall', part[1], ['=>', guard, both(remaining)]]
    return [term for term in flat if term is not None] if changed else parts
