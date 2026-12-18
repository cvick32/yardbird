"""Separate public protocol inputs from private calibration clauses."""

import contextlib
import io
import re
from dataclasses import dataclass, replace
from pathlib import Path

from tools.benchmark_translation import mypyvy
from tools.benchmark_translation.core import Model, Unsupported

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "examples/quantified-transition-systems/mypyvy/examples"
TASKS = (
    "misc/primary_backup",
    "lockserv",
    "client_server_db_ae",
    "sharded_kv_no_lost_keys",
    "toy_consensus_epr",
    "toy_leader_consensus_epr",
    "ring_leader_election",
    "sharded_kv_retransmit",
    "paxos_epr",
    "multi_paxos_epr",
    "fast_paxos_epr",
    "delayed_reports",
)
NEGATIVE = "misc/pd/lockserv_unsafe"


def source_path(name):
    if name not in (*TASKS, NEGATIVE):
        raise ValueError(f"Unknown task {name}")
    if name == "delayed_reports":
        return Path(__file__).with_name("delayed_reports.pyv")
    return EXAMPLES / (name + ".pyv")


def parse(text):
    parser, syntax, _, utils = mypyvy.frontend()
    utils.error_count = 0
    diagnostics = io.StringIO()
    with contextlib.redirect_stdout(diagnostics):
        program = parser.get_parser().parse(input=text, lexer=parser.get_lexer(), filename="input")
    if program is None or utils.error_count:
        raise Unsupported(diagnostics.getvalue().strip() or "Invalid mypyvy syntax")
    return program, syntax


@dataclass(frozen=True)
class Task:
    source: str
    model: Model
    reference: list[str]

    def strengthen(self, clauses: list[str]) -> Model:
        # Parse each formula separately. Never treat generated text as a program fragment
        # until we have ruled out extra declarations, including axioms and init constraints.
        if len(clauses) > 32 or sum(map(len, clauses)) > 16384:
            raise Unsupported("Proposal exceeds 32 clauses or 16384 characters")
        for clause in clauses:
            if re.search(r"#|\bsafety\b", clause):
                raise Unsupported("Expected a formula without comments or safety references")
            p, s = parse("safety " + clause)
            if len(p.decls) != 1 or not isinstance(p.decls[0], s.InvariantDecl) or p.decls[0].name:
                raise Unsupported("Expected exactly one unnamed formula per clause")
        candidate = mypyvy.convert(self.source + "".join(f"safety {c}\n" for c in clauses))
        n = len(self.model.properties)
        if (
            len(candidate.properties) != n + len(clauses)
            or replace(candidate, properties=candidate.properties[:n]) != self.model
        ):
            raise Unsupported("Candidate changed the frozen protocol or safety goals")
        return candidate


def prepare(text: str) -> Task:
    p, s = parse(text)
    if not list(p.safeties()) or not list(p.transitions()):
        raise Unsupported("This screen requires explicit safety and transitions")
    starts = [d.span[0].lexpos for d in p.decls] + [len(text)]
    public, reference = [], []
    for i, d in enumerate(p.decls):
        lines = text[starts[i] : starts[i + 1]].splitlines()
        chunk = "\n".join(line for x in lines if (line := x.partition("#")[0].rstrip()))
        if isinstance(d, s.InvariantDecl) and not d.is_safety:
            reference.append(re.sub(r"^invariant\s*(\[\w+\])?\s*", "", chunk))
        elif isinstance(
            d,
            (
                s.SortDecl,
                s.RelationDecl,
                s.ConstantDecl,
                s.FunctionDecl,
                s.InitDecl,
                s.AxiomDecl,
                s.InvariantDecl,
            ),
        ) or (isinstance(d, s.DefinitionDecl) and d.is_public_transition):
            public.append(chunk)
    source = "\n".join(public) + "\n"
    model = mypyvy.convert(source)
    if model != mypyvy.convert(text):
        raise Unsupported("Removing private material changed the protocol or safety goals")
    return Task(source, model, reference)
