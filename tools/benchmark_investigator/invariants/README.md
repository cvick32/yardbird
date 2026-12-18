# Agent-led invariant synthesis

Can a lower-cost agent use counterexamples to reach the checked success rate of
a stronger one-shot agent? Start with a strong concrete baseline. Keep the
[Yardbird explanation experiment](../../../plans/agent-led-proof-repair.md)
separate until we have failures that an explanation could fix.

## Run from the repository root

Use Python 3.11 or newer. The investigator provides the Codex adapter.
The translator supplies a pinned mypyvy frontend and Z3. Use fresh output
directories. Calibration and replay make zero model calls.

```sh
uv sync --project tools/benchmark_investigator
invariant_screen() {
  uv run --project tools/benchmark_investigator --no-sync \
    --with-requirements tools/benchmark_translation/requirements.txt \
    python -m tools.benchmark_investigator.invariants "$@"
}
invariant_screen --calibrate --output .scratch/invariants/calibration
invariant_screen --replay tools/benchmark_investigator/invariants/smoke.json \
  --output .scratch/invariants/replay
uv run --project tools/benchmark_investigator --no-sync \
  --with-requirements tools/benchmark_translation/requirements.txt \
  python -m pytest -q tools/benchmark_investigator/invariants
```

The live command below requires an authenticated Codex CLI. It sends stripped
protocols and feedback to the selected model, with at most 12 CLI turns.
Set `MODEL` to an available model ID. Set `--attempts 1` for a blind-only run.

```sh
invariant_screen --live --model "${MODEL:?set MODEL first}" --effort low \
  --tasks toy_leader_consensus_epr sharded_kv_retransmit paxos_epr \
          multi_paxos_epr fast_paxos_epr delayed_reports \
  --attempts 2 --turn-seconds 180 --timeout-ms 1000 \
  --output .scratch/invariants/low-01
```

Each turn gets the frozen protocol and any earlier proposals and feedback for
that task. The CLI runs in a fresh temporary directory with execution tools
disabled. It returns a JSON object with a list of auxiliary formulas in
`clauses`. A retry replaces the whole list. A checked solution stops attempts.
Inspect `summary.json` for per-turn verdicts, elapsed time, agent time and
reported usage. Missing usage remains null. A CLI or response-schema error
ends that trial as `agent_error` and causes nonzero exit after the campaign.
Count unsuccessful work. Billing is separate from token usage.

Each run saves hashes and configuration, public inputs, decisions and SMT
queries. Live turns also save prompts, schemas, responses and CLI logs. Replay
a run's `proposals.json` to check saved candidates again. Replay rejects
changed public inputs. It regenerates queries with the current checker.
Compare `config.json` to identify code or solver drift. Calibration includes
private reference answers. Never use it as a first-turn input.

## What counts as solved

The [task loader](tasks.py) selects explicit safety properties in the
[myPyvy corpus](../../../examples/quantified-transition-systems/mypyvy/examples)
and one [new model with delayed reports](delayed_reports.pyv). The separate
[Ivy VMT corpus](../../../examples/distributed_protocols/README.md) has different
state signatures and can include auxiliary properties alongside the target.
For example, Ivy Paxos has seven property declarations. Do not transfer scores
or feed full files to a blind agent.

We remove comments, traces, supplied invariants and private definitions using
declaration boundaries, then require the same typed model before and after
stripping. The curated subset uses public transitions without helper definitions.
Proposals must parse as individual unnamed state formulas. The original state,
axioms, transitions and every original safety clause must survive unchanged.

The [checker](checker.py) turns full nested array reads into applications of
native first-order functions and predicates. This applies to the selected
relational fragment with pointwise updates. Rigid symbols share one declaration,
mutable symbols have separate pre and post declarations, and the frontend
elaborates frame conditions. No domain size or execution depth is fixed.

Let J contain every safety clause and every proposed auxiliary. Require a
satisfiable initial state, then UNSAT on both rows for every conjunct C of J
and every applicable action A, including all background axioms.

| Check | Query | SAT diagnosis |
| --- | --- | --- |
| Initiation | Init(s) ∧ ¬C(s) | Fails initially |
| Preservation | J(s) ∧ A(s,t) ∧ ¬C(t) | Counterexample to induction (CTI) |

Only `inductive` counts. Unknown, empty initialization and invalid candidates
cannot pass. A CTI can start in an unreachable state. A bug requires a path
from real initialization to a violation of the original safety property.
This experiment trusts the translation and Z3. Lean reconstruction is a
separate goal.

The first concrete failure includes a raw model and a projection. Complete
tables enumerate true tuples and function outputs, with a cap of 128 input
tuples per symbol. Missing or unresolved tables are marked omitted. Each CTI
also exports `cti.vmt`, with J as initialization, the failing action alone and
C as the property. Another solver may pick a different model of the same
obligation. Never join values by their printed IDs across models.

## Local smoke test on 2026-12-16

* All 12 positive controls failed induction with safety alone. All 12 passed
  with their references. The unsafe lock variant's reference failed at
  `recv_unlock`. Reusing the original Paxos solution on delayed reports failed
  at `propose`. The CTI permits blank reports with no promises. The repair
  includes `blank(N,R) -> one_b(N,R)` and constraints on prior votes.
* Six fresh assistant contexts each produced one proposal using just stripped
  source and instructions. One saw the source inline and five read one prepared
  file each. All six passed without feedback. [Saved proposals](smoke.json)
  cover leader consensus, sharded KV with retransmission, Paxos, Multi-Paxos,
  Fast Paxos and delayed reports. Standalone Z3 4.15.4 replay agreed on six
  satisfiable initializations and 380 UNSAT obligations. This rechecks the
  same encoding with the same solver. The smoke test has no standardized
  generation costs, held-out claim or matched tool comparison.
* A cold probe used the safety-only CTIs for lockserv, leader consensus,
  sharded KV with retransmission, Paxos and Multi-Paxos. The local release
  binary hit a two-second cooperative timeout in all five guided runs.
  Each saved profile already had a violated transition quantifier instance at
  depth 1, refinement step 1. These concerned the update leading to the
  failed read. They might just repeat what the agent sees in the source.
  Full profiles are large and the CLI returns them at process end.

After calibration, run a single probe with the release binary. The first
command can exit nonzero and still produce a partial JSON profile.

```sh
target/release/yardbird -f .scratch/invariants/calibration/paxos_epr/safety/cti.vmt \
  -d 2 --policy countermodel-guided --guidance-schedule supplement \
  --wall-timeout-secs 2 --profile --json-output > .scratch/invariants/paxos.json
python3 tools/explain_countermodel.py .scratch/invariants/paxos.json --depth 1 --step 1
```

## Next experiment

1. **Find room for improvement.** Freeze a development set and a separate set
   of privately changed protocols. Precheck reference solutions and reject
   unchanged answers on intended repair tasks. Run a strong blind baseline
   and three cheaper blind attempts per task with fixed model settings. If the
   cheaper agent also solves nearly everything, move to harder protocol changes
   or Lean reconstruction. Treat variants within a family as correlated.
2. **Isolate the evidence.** For every semantic failure, fork identical saved
   drafts and concrete feedback. Give one copy one additional Yardbird hint.
   Use equal reply budgets, counterbalance order and pin checker settings.
   First return the relevant source read, action, binder and substitution,
   with provenance to the original trace. Show that this changes a repair
   before building MCP. Test a concrete-only source explanation as an ablation.
3. **Measure the policy.** Allow optional explanation requests, stopping
   refinement at the first relevant observation or a strict budget. Keep a
   separate real-initialization session per protocol for reachability queries.
   Grow it only when asked. Distinguish exact depth from all depths through k.
   Do not reuse future constraints at earlier bounds or abstract equalities
   across models. A failed reachability search through k proves no unbounded
   claim. The current export already supports one-step queries without this
   session.
4. **Decide on total cost.** Report first-try rate, paired wins/losses,
   unresolved outcomes, success by deadline and total spend divided by
   checked successes. Include failures, agent tokens, solver latency and
   retries. Count shared drafts in each arm's standalone cost. If one shot
   succeeds with probability p and both arms start identically, a post-failure
   intervention can improve absolute success by at most 1 − p. Measure
   savings against a strong blind run as well as cheap concrete-only retries.
