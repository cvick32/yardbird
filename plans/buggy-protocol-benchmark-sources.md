# Distributed protocol safety failures for Yardbird

Source review · 2026-12-16

Start with the two-participant atomic commit pair, the RingMaster lease
optimization and the two-process Tenderbake failure. Each has a named safety
property and a small TLC configuration. These are TLA+ sources. Yardbird's
[offline translator](../tools/benchmark_translation/README.md) has no TLA+
frontend. The counts below come from upstream artifacts. I did not run TLC
or translate the models.

## Models with documented failures

| Source | What to reproduce |
| --- | --- |
| [Nonblocking atomic commit](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/acp) | `ACP_NB_WRONG_TLC` delivers locally before forwarding. Check consistency `AC1` against the successful `ACP_NB_TLC` control with the same two participants. |
| [RingMaster checkpoint coordination](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/CheckpointCoordination) | The author reports a 12-step design error. Compare the three-node base and failure configurations. The latter overrides `ShouldReplaceLease` with an incorrect optimization. |
| [StaleViewShrink](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications/StaleViewShrink) | Compare `V3Cascade` with `V6Wait2x` at equal lag and wait. `V6TooShort` changes the timing assumption. Both failures belong to one model. |
| [InVeil Tenderbake](https://github.com/verse-lab/InVeil/tree/42ff1c9eada0d815972577d3b9ce71c5009b5c23/results/counterexamples/tenderbake-counterexamples/counterexamples) | `MC_tb.tla` with `MC_tb_validity.cfg` reaches a `Validity` violation at depth 9 by ordinary BFS. The two-process model simplifies hashing. A separate 26-step replay uses upstream bounds. |
| [InVeil PBFT](https://github.com/verse-lab/InVeil/tree/42ff1c9eada0d815972577d3b9ce71c5009b5c23/results/counterexamples/pbft-counterexamples/counterexamples) | Two guided executions of 44 and 47 steps violate `OneResultInv` on the same four-replica specification. |
| [InVeil TLAPS-Bench replays](https://github.com/verse-lab/InVeil/tree/42ff1c9eada0d815972577d3b9ce71c5009b5c23/results/counterexamples/tlaps-bench-counterexamples) | PirateShip violates an action property at state 33. ZooKeeper LowLevel violates prefix consistency at states 135 and 140 on different revisions. The earlier replay passes on the later revision. These are specification failures. |

At the pinned [TLA+ Examples revision](https://github.com/tlaplus/Examples/tree/59fd4c8af32d7e4d6787a5547a8955a0e0aa893e/specifications),
I counted 19 `safety failure` model entries in 13 manifests. They include puzzles
and animations. The [InVeil catalog](https://github.com/verse-lab/InVeil/tree/42ff1c9eada0d815972577d3b9ce71c5009b5c23/results/counterexamples)
also distinguishes an etcd Raft liveness loop and an I3DP inductiveness failure.
Exclude both from reachable safety failures.

## Deliberately injected defects

- [RSInfer](https://github.com/open-agent-infra/RSInfer/tree/d4a24285d2eaac353c66fe28bd7173a94e6f43c3/tests/framework/formal)
  has four transaction and process-lifecycle models. Its [runner](https://github.com/open-agent-infra/RSInfer/blob/d4a24285d2eaac353c66fe28bd7173a94e6f43c3/tests/framework/formal/run.py)
  distinguishes 17 faulty variants, 12 clean configurations and 14 reachability
  witnesses. Tag the cross-incarnation delivery case as a relaxed transport assumption.
- [Orleans.Lattice](https://github.com/NSTA1/Orleans.Lattice/tree/ebbbd603f4ce88447afb0d1af30420b6aad8e489/spec)
  has 1,854 mutations across 84 modules of one system, summing `counts.mutations`
  in `spec/*/*.manifest.json`. The [single-cluster](https://github.com/NSTA1/Orleans.Lattice/tree/ebbbd603f4ce88447afb0d1af30420b6aad8e489/spec/atomic-commit/mutations)
  and [cross-cluster](https://github.com/NSTA1/Orleans.Lattice/tree/ebbbd603f4ce88447afb0d1af30420b6aad8e489/spec/atomic-commit/mutations-cross-cluster)
  atomic commit catalogs list 21 and 66 mutations. Of those, 9 and 39 target state
  invariants. Excluding one `TypeOK` target per catalog leaves 46 candidates.
  Preserve the clean controls at matching bounds.

For a bug-finding experiment, retain the original transition relation and keep
scripted replays as held-out witnesses. Confirm each translated witness reaches
the intended violation with the same constants and assumptions. Report protocol
families, revisions, faulty variants and traces separately.
