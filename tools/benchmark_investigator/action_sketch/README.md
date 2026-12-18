# Searching for protocol violations from action names

This pilot accepts a sequence of source action names from an agent. Z3 chooses each action's arguments, participants, shared state and values, fills in wildcards, and checks whether a first violation can occur at the end of the sequence. Each SAT answer must pass a second encoding of the witness using native arrays in Z3 and cvc5. This is an experimental Python tool for the generated mypyvy VMT dialect, separate from the Rust Yardbird driver.

## Running a comparison

From the Yardbird root, supply a directory containing trusted VMT files and another containing one JSON hint per matching filename stem. The output directory must be new. Requires Python 3.11+, z3-solver from the translation requirements, plus Z3 and cvc5 executables on PATH. For the frozen pilot, keep the extracted files under `.scratch/action-sketch/`.

```sh
D=.scratch/action-sketch
uv run --project tools/benchmark_investigator --with-requirements tools/benchmark_translation/requirements.txt \
    python -m tools.benchmark_investigator.action_sketch "$D/tasks" "$D/hints" "$D/repeat" \
    --size 2 --seeds 3 --budget-ms 1000 --bound 10
uv run --project tools/benchmark_investigator --with-requirements tools/benchmark_translation/requirements.txt \
    python -m tools.benchmark_investigator.action_sketch "$D/repair/tasks" "$D/repair/template" "$D/repeat-n5" \
    --size 5 --seeds 3 --budget-ms 5000 --bound 13
```

The runner only reads the input VMTs and the frozen proposals. It makes no agent calls. For a new experiment, give each agent a single VMT and any public scope assumptions. Keep the control versions, labels, edit metadata, reference lengths and solutions out of the prompt. Record model cost and latency separately.

```json
{"actions":["send_lock","recv_lock","*","unlock","recv_unlock","send_lock","recv_lock","recv_grant","recv_grant"]}
```

A wildcard consumes exactly one step. An item like `{"repeat":"N-1","action":"do_bus_read_invalid"}` expands to N−1 calls with independently chosen parameters. N denotes the default sort size passed through `--size`. Round, ticket and epoch are fixed at three, location at six, process at two, instance and key at one. All sizes are exact. The total expanded length must be between one and the bound.

## Comparison and replay

* **ascending** checks for first violations from depth zero through the bound.
* **length** tries the predicted depth first, with every position unconstrained.
* **scrambled** permutes the hinted sequence with a seeded shuffle, retaining repeats and holes.
* **guided** tries the agent's sequence at its predicted depth.

All four arms get fresh Z3 contexts and the same compiled system. For each depth, Z3 checks the initial condition, the transitions, the property at every earlier state, and its negation at the target state. A pin is an assumption on a transition selector. An UNSAT core releases implicated pins together, preserving the rest. Once the selected depth is impossible without pins, the search falls back to the remaining depths in ascending order. This procedure does not certify minimality for a guided answer.

`results.csv` summarizes every run. `results.jsonl` records search attempts, pins, released positions, scopes, solver answers, and step parameters in existential binder order. `search_ms` covers incremental assertions, checks, core processing and witness extraction. Compilation, initial solver setup and replay are reported separately. The search budget is cooperative and may overrun slightly. The order of the four methods is randomized per input and solver seed. Repeating a solver seed does not resample an agent.

`replays/*.smt2.gz` contains the queries checked by both executables. To inspect one, use `gzip -dc path.smt2.gz | z3 -in` or `gzip -dc path.smt2.gz | cvc5 --lang=smt2`. Replay fixes the action choices and their arguments while allowing any consistent state and rigid data. The search and replay share a VMT reader. Search implements complete nested reads using functions and aliases rigid frames. Replay separately expands the original actions, frames and property with native arrays. A replay failure stops the run.

A bounded negative result only excludes violations in the chosen finite scope and depth range. Timeouts and unknown answers are inconclusive. Success at one exact size need not persist at a larger size because guards and axioms can quantify over every participant.
