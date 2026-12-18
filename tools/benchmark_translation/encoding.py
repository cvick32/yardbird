"""Optional VMT encodings shared by all benchmark frontends."""

from dataclasses import replace

from .array_updates import rewrite_updates
from .core import subst


def _lift_parameters(term, inputs):
    """Expose witnesses in positive action conjunctions as per-step inputs.

    The frontends reserve s_ for state and generate their own binder names.
    Use a separate namespace and a fresh name even for repeated parameters.
    """
    match term:
        case ['exists', bindings, body]:
            env = {}
            for name, sort in bindings:
                arg = f'yb_arg_{len(inputs)}'
                inputs[arg] = sort
                env[name] = arg
            return _lift_parameters(subst(body, env), inputs)
        case ['and', *parts]:
            return ['and', *(_lift_parameters(p, inputs) for p in parts)]
        case _:
            return term


def encode(model, *, array_updates=None, action_selectors=None, lift_action_parameters=False):
    """Return a variant of a frontend model without changing the baseline."""
    inputs, actions = {}, []
    for name, body in model.actions:
        if array_updates:
            body = rewrite_updates(model, body, stores=array_updates == 'stores')
        if lift_action_parameters:
            body = _lift_parameters(body, inputs)
        actions.append((name, body))
    selectors = [f'yb_pick_{i}' for i in range(len(actions))] if action_selectors else []
    return replace(model, actions=actions, inputs=inputs, selectors=selectors,
                   tag_selectors=action_selectors == 'tagged')
