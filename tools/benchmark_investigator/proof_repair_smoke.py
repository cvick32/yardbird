"""Offline proof-repair preflight on Yardbird's quorum fixtures. No model calls."""

import argparse
import re
import subprocess
import time
from pathlib import Path

from benchmark_investigator.artifacts import read_json, sha256, write_json

ROOT = Path(__file__).resolve().parents[2]
BINARY = ROOT / "target/release/yardbird"
LEAN = ["lean", "+leanprover/lean4:v4.35.0"]

# A hand-written consequence of the two transitions in the update fixture.
# Only the existential witness varies. No solver text is executed as Lean.
TEMPLATE = """import Std
set_option linter.unusedVariables false in
theorem quorumAfterUpdate {Node Quorum : Type}
    (member : Node → Quorum → Prop) (chosen0 chosen1 chosen2 : Quorum)
    (votes0 votes1 votes2 : Node → Prop) (newcomer : Node)
    (guard : ∀ n, member n chosen0 → votes0 n)
    (unchanged : votes1 = votes0)
    (update : ∀ n, votes2 n ↔ n = newcomer ∨ votes1 n) :
    ∃ q, ∀ n, member n q → votes2 n := by
  refine ⟨WITNESS, ?_⟩
  intro n hn
  apply (update n).mpr
  right
  rw [unchanged]
  exact guard n hn

#print axioms quorumAfterUpdate
"""


def capture(out, name, args):
    start = time.monotonic()
    run = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=20, check=False)
    (out / f"{name}.stdout").write_bytes(run.stdout)
    (out / f"{name}.stderr").write_bytes(run.stderr)
    write_json(
        out / f"{name}.json",
        {
            "argv": args,
            "exit": run.returncode,
            "seconds": time.monotonic() - start,
        },
    )
    return run


def check_fixture(out, variant, *, guided=False):
    fixture = ROOT / f"tests/fixtures/quantified_quorum_vote_{variant}.vmt"
    name = "guided" if guided else variant
    frozen = out / f"{variant}.vmt"
    if not frozen.exists():
        frozen.write_bytes(fixture.read_bytes())
    args = [
        str(BINARY),
        "-f",
        str(frozen),
        "-d",
        "3",
        "--wall-timeout-secs",
        "5",
        "--json-output",
    ]
    if guided:
        args.extend(
            ["--policy", "countermodel-guided", "--guidance-schedule", "supplement", "--profile"]
        )
    else:
        args.extend(["--strategy", "concrete"])
    run = capture(out, name, args)
    result = read_json(out / f"{name}.stdout")
    progress = result["run_progress"]
    observed = (
        run.returncode,
        progress["termination_reason"],
        progress["deepest_completed_depth"],
        result["counterexample"],
    )
    if variant == "erasure":
        if observed != (1, "counterexample", 1, True) or progress["current_depth"] != 2:
            raise RuntimeError(f"Missing expected counterexample at depth 2: {observed}")
    elif observed != (0, "depth_limit", 2, False):
        raise RuntimeError(f"{name} did not complete frames 0–2: {observed}")
    return result


def first_witness(profile):
    """Select by source and status, without filtering for the desired frame."""
    provenance = profile["quantifier_provenance"]
    for record in profile["cost_records"]:
        trace = record.get("countermodel_trace")
        if not trace or trace["depth"] != 2:
            continue
        for node in trace["nodes"]:
            if (
                node["reason"]["kind"] != "quantifier_match"
                or node["status"]["kind"] != "violated_quantifier_instance"
            ):
                continue
            rule = provenance["rules"][node["lemma"]["rule"]]
            source = provenance["sources"][rule["source_id"]]
            if source["command"] != "define-fun prop" or source["kind"] != "exists":
                continue
            return {
                "kind": "abstract_hint",
                "source": source["formula"],
                "depth": trace["depth"],
                "step": record["refinement_step"],
                "model": trace["model_version"],
                "node": node["id"],
                "expression": node["expression"],
                "instance": node["lemma"]["formula"],
            }
    raise RuntimeError("No violated existential property instance found")


def check_proof(out, name, witness):
    if witness not in {"chosen0", "chosen1", "chosen2"}:
        raise ValueError(witness)
    path = out / f"{name}.lean"
    path.write_text(TEMPLATE.replace("WITNESS", witness))
    run = capture(out, name, [*LEAN, str(path)])
    if name == "draft":
        if run.returncode != 1 or b"type mismatch" not in run.stdout.lower():
            raise RuntimeError("Expected Lean to reject the initial witness with a type mismatch")
    elif run.returncode or b"'quorumAfterUpdate' does not depend on any axioms" not in run.stdout:
        raise RuntimeError("Repaired lemma failed Lean or its axiom check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path, help="New run directory")
    out = parser.parse_args().output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    check_proof(out, "draft", "chosen2")
    check_fixture(out, "update")
    check_fixture(out, "erasure")
    hint = first_witness(check_fixture(out, "update", guided=True)["profiling"])
    common = {
        "draft": (out / "draft.lean").read_text(),
        "diagnostic": (out / "draft.stdout").read_text().replace(str(out), "."),
        "concrete": {"kind": "bounded_clear", "through": 2},
    }
    write_json(out / "control-view.json", common)
    write_json(out / "yardbird-view.json", {**common, "hint": hint})
    # Scripted stand-in for exactly one agent decision on this fixture.
    match = re.fullmatch(r"\(\S+ chosen@([012]) votes@2\)", hint["expression"])
    if not match:
        raise RuntimeError(f"Unexpected witness expression: {hint['expression']}")
    witness = "chosen" + match[1]
    check_proof(out, "repair", witness)
    summary = {
        "mode": "scripted_preflight",
        "model_calls": 0,
        "witness": witness,
        "lean": "lemma_checked_without_axioms",
        "erasure_counterexample_depth": 2,
        "yardbird_sha256": sha256(BINARY),
        "script_sha256": sha256(Path(__file__)),
        "artifacts": {p.name: sha256(p) for p in sorted(out.iterdir())},
    }
    write_json(out / "summary.json", summary)
    print(f"Scripted preflight passed: {witness}, erasure at depth 2. See {out}")


if __name__ == "__main__":
    main()
