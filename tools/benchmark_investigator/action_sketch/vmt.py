"""Strict reader for the generated mypyvy VMT files used in this pilot."""

import re

from scripts.encode_distributed_protocols import parse_spans
from tools.benchmark_translation.core import either


def parse_vmt(vmt):
    sorts, declarations, links, actions, formulas = {}, {}, {}, {}, {}
    tags = {
        "init": [":init", "true"],
        "trans": [":trans", "true"],
        "property": [":invar-property", "0"],
    }
    names = set()
    previous = 0
    for command, start, end in parse_spans(vmt):
        comments = re.findall(r"(?m)^\s*; action:\s*(\S+)\s*$", vmt[previous:start])
        previous = end
        if not isinstance(command, list) or len(command) < 2 or command[1] in names:
            raise ValueError(f"invalid or duplicate declaration: {command}")
        names.add(command[1])
        match command:
            case ["declare-sort", name, "0"]:
                sorts[name] = None
            case ["declare-fun", name, [], sort]:
                declarations[name] = sort
            case ["define-fun", _, [], sort, ["!", current, ":next", nxt]]:
                if (
                    current in links
                    or declarations.get(current) != sort
                    or declarations.get(nxt) != sort
                ):
                    raise ValueError(f"invalid state link: {current}")
                links[current] = nxt
            case ["define-fun", name, [], "Bool", ["!", term, *tag]] if tags.get(name) == tag:
                formulas[name] = term
            case ["define-fun", name, [], "Bool", body] if re.fullmatch(r"action_\d+", name):
                if len(comments) != 1 or comments[0] in actions:
                    raise ValueError(f"missing or ambiguous action label: {name}")
                actions[comments[0]] = (name, body)
            case _:
                raise ValueError(f"unsupported VMT command: {command}")
    if formulas.keys() != tags.keys() or not actions:
        raise ValueError("expected init, trans, property and actions")
    if (
        len(links) * 2 != len(declarations)
        or set(links).union(links.values()) != declarations.keys()
    ):
        raise ValueError("expected paired current and next state declarations")
    # Model.formulas emits the choice alone or followed by frames and axioms.
    trans = formulas["trans"]
    parts = trans[1:] if isinstance(trans, list) and trans[0] == "and" else [trans]
    if not parts or parts[0] != either(name for name, _ in actions.values()):
        raise ValueError("unexpected transition action choice")
    return (
        sorts,
        {k: declarations[k] for k in links},
        links,
        actions,
        formulas["init"],
        parts[1:],
        formulas["property"],
    )
