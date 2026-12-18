# Can Yardbird help a Lean agent repair a proof?

Draft experiment and implementation plan · 2026-12-16

**Decision for week one.** After a first attempt fails, does access to Yardbird's
explanations produce more checked repairs than the same agent with Lean and
concrete Z3? The agent decides what to investigate, which facts to generalize
and how to write the proof. Yardbird runs ordinary symbolic search. The runner
owns budgets, visibility, records and independent checking.

Start with a single changed proof obligation. A general bridge from Lean to
VMT, a persistent solver, an MCP server and changes to Yardbird's quantifier
policy can all wait. Stop early if plain Lean diagnostics already solve the tasks.

## A runnable starting point

The [offline preflight](../tools/benchmark_investigator/proof_repair_smoke.py)
uses the [preserving](../tests/fixtures/quantified_quorum_vote_update.vmt) and
[erasing](../tests/fixtures/quantified_quorum_vote_erasure.vmt) vote updates.
From the repository root, use the release binary, a synced investigator environment
and Lean 4.35.0 installed via elan. For a fresh checkout, build with
`cargo build --release -p yardbird` and run `uv sync --project tools/benchmark_investigator`.

```sh
uv run --project tools/benchmark_investigator --no-sync python \
  tools/benchmark_investigator/proof_repair_smoke.py \
  --output .scratch/agent-proof-repair/local-001
```

Use a new directory for each run. Compare `control-view.json` and
`yardbird-view.json`. They share the failed Lean draft, diagnostic and
bounded result. The latter adds one violated existential instance with its
source and trace coordinates. The selector takes the first such instance for
the property at depth 2 without looking for a particular witness. A script
maps its frame to one of three Lean variables and rechecks the lemma. The
directory includes the inputs, commands, outputs, elapsed times and a hash manifest.

**Observed locally.** The draft tried `chosen2`. The trace paired `chosen@0`
with `votes@2`. Lean accepted the repaired two-step lemma with no axiom
dependencies. Concrete Z3 via Yardbird checked frames 0–2 on the update and
reported a counterexample at 2 on the erasure. The Lean lemma is hand-written.
This checks the data flow, with zero model calls. The Lean diagnostic itself
names `chosen0`. Keep this example out of the scored suite.

## What a live trial should look like

Give the agent a previous solution on purpose. Show the old proof, the changed
specification, a fixed Lean goal, and a small menu of named queries. Keep the
new solution, task label, raw repository, other runs and all solver output
hidden on turn zero. A new semantic change makes verbatim reuse testable.

1. **Freeze a draft.** Ask for a complete proposed repair or explicit bug
   witness before any feedback. Store the exact model-visible input and output.
   Check it privately. A first-try success counts toward the baseline and ends
   the trial. Record ill-formed submissions separately from semantic failures.
2. **Fork each failed draft.** Start fresh sessions from the same saved bytes,
   including the same initial Lean diagnostic. Randomize which arm runs first
   using a recorded seed. Hold model, effort, task, prompt, budgets, tool names,
   earlier evidence and checker settings fixed. No cross-arm memory.
3. **Let the agent drive.** One structured decision per turn. Return only the
   requested evidence and remaining budget. Persist the exact response before
   the next decision. Accept a checked completion immediately.
4. **Replay independently.** Rebuild each accepted solution against the clean
   task in an isolated process. Save the checker log and outcome. Report
   unresolved tasks even when the agent says it has succeeded.

| Decision | Both arms | Extra evidence in the Yardbird arm |
|---|---|---|
| `check(patch)` | Recheck the editable Lean fragment, return the failing goal or diagnostics | None |
| `explore(goal, steps)` | Concrete verdict for a named query, including projected states and action when available | A short path through the abstract model, source quantifier and actual substitution, or explicit unavailability |
| `submit(patch or witness)` | Independent check of the original target or replay of a concrete violation | None |

For the first version, the goal IDs select prepared queries attached to the
task. Let the agent choose between the failing action and a short execution
from initialization. Accept only allowed bounds and IDs. No arbitrary solver
commands. A patch can include an auxiliary invariant and its proof in the editable
region. Automatic translation of newly invented Lean predicates is outside this pilot.

For example, a proposed request `{"action":"explore","goal":"after_update","steps":2}`
would return the same concrete result in both arms. On the development fixture
the extra evidence in the Yardbird arm would contain these fields, with the
helper name mapped back to the source existential by the harness.

```json
{
  "kind": "abstract_hint",
  "depth": 2, "step": 0, "model": 12, "node": 6,
  "source": "(exists ((q quorum)) (forall ((n node)) (=> (member n q) (select votes n))))",
  "expression": "(__yardbird_quantifier_8 chosen@0 votes@2)"
}
```

The agent can try the old quorum as a witness for the new vote array. The
checker decides whether that works. These coordinates identify one local run.

**Two comparisons answer different questions.** Start with one forced identical
query for both copies of a failed draft and one repair attempt. Precompute both
views from the same artifacts. This estimates the value of showing the evidence.
Then run the agent-directed version with optional queries. Count every actual
tool call and its latency in that comparison. Report use rates. If the agent
never requests the tool, the two experiments will tell us whether to improve
the evidence or its discoverability. For a later ablation, expose the same
ground instances without the links between them.

## Implementation order

| Time estimate | Deliverable | Acceptance test |
|---|---|---|
| Day 1 | A separate proof-repair mode beside the investigator. Load a task, collect one blind draft, save it and fork it. | A scripted agent and a recorded agent response produce identical visible inputs in both arms up to the first differing observation. A clean replay makes no model calls. |
| Day 2 | Check a fixed Lean goal and replay an unsafe execution. Render a bounded trace with source-level names. | Reject a changed statement, hidden axiom, unfinished proof and invalid trace. A missing profile gives `unavailable`. The erasure control cannot score as safe. |
| Day 3 | Prepare two small families with reviewed changes. Capture and compare one repair attempt per failed draft. | Every safe target has a checked private proof. Every bug has a replayable trace. If blind attempts mostly succeed, change difficulty before scaling. |
| Days 4–5 | Enable optional exploration, repeated trials, interruption handling and a paired report. | Rebuild the report solely from the run directory. Recheck all wins. Inspect each discordant pair and one failure in both arms. |

These estimates assume small hand-prepared tasks and existing local tools.
If preparing faithful models or sandboxing Lean takes longer, keep the fixed
query experiment and defer the interactive campaign.

### Reuse the existing modules

* [Investigator](../tools/benchmark_investigator/README.md) already pins artifacts,
  schedules trials and records lineage. Add a sibling decision loop under
  `tools/benchmark_investigator/src/benchmark_investigator/`. Reuse
  [structured Codex turns](../tools/benchmark_investigator/src/benchmark_investigator/codex_backend.py)
  with a configurable prompt prefix. The existing prefix restricts requests
  to tuning runs. Keep its current defaults for tuning. The proof mode needs
  its own decision schema and no mandatory baseline disclosures or source inspection.
* Reuse [process deadlines](../tools/benchmark_investigator/src/benchmark_investigator/runner.py)
  and [atomic artifacts](../tools/benchmark_investigator/src/benchmark_investigator/artifacts.py).
  The tuning command fixes `--theory array`. Build a separate command for
  quantified inputs. Start a fresh process per query. Never enable Bedrock,
  an LLM policy, or the existing [instantiation advisor](../src/agent_interaction/README.md).
* For Yardbird use `--policy countermodel-guided --guidance-schedule supplement
  --profile --json-output`. Project a few nodes from
  [the trace](../tools/explain_countermodel.py) with
  [source binder provenance](../tools/benchmark_investigator/QUANTIFIER_PROFILING.md).
  Identify a node by query digest, depth, refinement step, model version and
  node ID. Mark truncation. An abstract assignment is a hint even when the
  original query later closes. Never turn model equality into a premise.
* Concrete Yardbird JSON reports a counterexample without the full pre/post
  state. For week one, prepare a native SMT-LIB query with named observables
  and Z3 `get-value` on SAT. Generate matching formulas for the supported
  relational subset from [the existing transition representation](../tools/benchmark_translation/core.py).
  A thin Rust observer at [the SAT hook](../src/strategies/proof_strategy.rs)
  is an option once missing state observations are a measured bottleneck.
  Keep Garden for ordinary solver matrices.

Two setup details surfaced locally. The investigator test suite passed 23 of
24 tests. The [remaining test](../tools/benchmark_investigator/tests/test_profiles.py#L73)
reads an absent `fixtures/array-copy-result.json`. Its historical regression
data should be recovered or regenerated separately. The Python translator
also has [its own dependencies](../tools/benchmark_translation/requirements.txt).
Use its environment to prepare tasks offline. The investigator environment
alone lacks the Python Z3 package.

### Query semantics and acceptance

For a fixed candidate `J = safety ∧ strengthening` use the entire conjunction
as a precondition. Retain background axioms, rigid symbols, frame conditions
and the original transition. Check the following queries for satisfiability.

| Query | Formula | Meaning of a concrete SAT result |
|---|---|---|
| Initiation | `Init(s) ∧ ¬J(s)` | The candidate fails initially. |
| Preservation | `J(s) ∧ T_action(s,t) ∧ ¬J(t)` | The candidate fails induction. The starting state may be unreachable. |
| Reachability | `Init(s₀) ∧ Tⁱ ∧ ¬goal(sᵢ)` for each i through k | A reachable violation of that particular goal. Only a violation of the original safety property establishes a bug. |

For preservation in VMT, replace the initial predicate with J, set the
property to J and use `-d 2`. The frame-zero check is then tautological.
For reachability retain the true initial predicate and use `-d k+1`.
If checking one post-clause in isolation, keep the full J on the left.
For an auxiliary invariant without safety as a conjunct, also require
`J(s) → safety(s)`. Timeouts, unknown, incomplete abstraction and tool
errors remain distinct unresolved outcomes.

For the pilot, a success means a Lean proof of the frozen target with checked
dependencies, or a replayed violation from a real initial state. Distinguish
a local lemma from full protocol safety in all results. Use read-only imports
and a fixed theorem wrapper, check the expected declaration and type from a
trusted module, disallow unfinished terms and extra axioms, and run untrusted
edits without network or access to the private checker. A bounded success or
accepted solver axiom alone never counts. Cross-check small-instance behavior
between manually paired Lean and SMT tasks before paying for inference.

## Pilot and decision rule

Use two development families for the first week. The [lock service](../examples/quantified-transition-systems/mypyvy/examples/lockserv.pyv)
can stage a grant before delivery. The [sharded store](../examples/quantified-transition-systems/mypyvy/examples/sharded_kv_no_lost_keys.pyv)
can require an acknowledgement before deleting a transfer. These are proposed
changes. Check their semantics and expected outcomes independently. Keep file
names, tutorial comments and supplied new invariants out of the prompt. Reserve
other families such as [toy consensus](../examples/quantified-transition-systems/mypyvy/examples/toy_consensus_epr.pyv)
and [client/server](../examples/quantified-transition-systems/mypyvy/examples/client_server_db_ae.pyv)
for a later held-out evaluation.

Per family prepare one unchanged-proof control, one missing proof step with
the correct invariant supplied, one safe change requiring a different
strengthening, and one reachable bug. Keep those four strata separate.
Start with one draft per task. With eight tasks and at most one repair per
arm, the initial screen costs **at most 24 model calls**. The screen is a
pilot, with no statistical claim about protocol families.

If informative failures remain, run three fresh drafts per task with up to
four decisions per failed draft per arm. Proposed ceilings are 5 minutes per
arm, 20 seconds per solver process and 216 model calls total, including the
24 initial drafts of this separate campaign. Count retries against the cap.
Require explicit live mode. Use a fixed model revision and effort where
available. Save the reported version and unknown usage as unknown.

| Report | What it tells us |
|---|---|
| Blind success / all drafts | How often prior knowledge already suffices |
| Both, control only, Yardbird only, neither / paired failures | Incremental value on identical failures |
| End-to-end solved / all drafts, by family and stratum | Whether repairs change the overall outcome |
| Wall time, model calls, tokens, tool calls and costs | Whether a gain survives the cost of exploration |

Track shared draft cost once in actual spend and include it for each arm's
standalone cost. Never drop timeouts or invalid proposals. Report infrastructure
failures separately. Group repeated samples by task and protocol family.
Archive the task and checker hashes, executable hashes, source
revision and local changes, tool versions, budgets, seed and order, prompts,
responses, visible observations, raw tool output and terminal verdicts.
Reuse completed trials on resume. Preserve interrupted attempts, with explicit
retry IDs. Replay saved decisions and recheck proofs separately from sampling a
fresh stochastic run.

**Go or stop.** If at most one of the four substantive safe tasks fails on
the blind pass, make harder variants. If the fixed-query comparison shows no
useful extra information, inspect the failures before building more tools.
If gains are confined to known-invariant goals, pursue Lean proof reconstruction.
If new invariants emerge, prioritize countermodel exploration. Expand to
held-out families only after a checked repair can be traced to a specific
piece of evidence and reproduced on a second task.
