# Production block 51–58

This is the final CRT threshold block for the R=17 route. The unconditional
kernel target is `PrimeComplete.A118478Certificate.ThresholdTree.block51_indexed :
(2 : ℕ)^183 < A118478 51`. The analytic link is the exact theorem
`PrimeComplete.ExactThreshold.primary_51_58_threshold` in
`PrimeComplete/Track1/ExactThreshold.lean`. No change is made to the x1z
hypothesis or its constants.

The fixed data and independent traversal are documented in [BLOCK51_PILOT.md](BLOCK51_PILOT.md).
Claude independently confirmed all 33,554,432 leaves, 21,550,636 positive
candidates at or below the threshold, and zero admissible candidates.

## Production layout

- 8192 frontier indices, 4096 terminal leaves per index.
- 4096 width-two chunks, 512 eight-chunk groups, 64 next-layer modules,
  eight regions, and one final assembly.
- 128 producer shards, 32 chunks per shard; two workers per runner.
- 128 independent replay shards; at most 16 runners per matrix stage.
- 4685 standard-only audited declarations, including the four data theorems.

The committed proof sources and policy must match the deterministic generator
byte-for-byte. Each job regenerates and checks the exact plan. The producer
builds and kernel-replays its chunks, strictly audits them and exports
source/artifact hashes. The second runner independently kernel-replays the
downloaded bytes, checks its four groups and partial interval, and exports
the replay receipt and checked groups. The final runner checks exact receipt,
artifact and source coverage, assembles the remaining 64 + 8 + 1 modules,
kernel-replays them, and strictly audits all declarations including the
registered production headline.

Each of the 4,096 chunk proofs is kernel-checked on both the producer and
independent replay runners. The 512 group modules are compiled and kernel-
replayed on the independent replay runners only; they contain no computational
decision procedure, just `interval_cases` and `exact` applications. The final
runner compiles and kernel-replays the 73 higher assembly modules. Every
production declaration is kernel-checked at least once and covered by the
final transitive axiom audit. The shared data module is replayed separately.

The width-two, two-worker configuration passed the full shard-127 rehearsal
(run 49692921120), including 32 independent chunk replays and a standard-only
37-declaration partial assembly for [8128,8192). Measured computation:
463.40 s build, 443.00 s producer replay, 528.63 s cross-runner replay.
The full 128-shard extrapolation is about 51 runner-hours before setup,
transfers and assembly. Memory guards fail production jobs closed.

## Status

The production workflow `threshold-distributed51.yml` passed in full on
December 16, 2026 (UTC), at reviewed head
`537c3060c2c2c31366b21156d75a07310d8fe313`. All 128 producer jobs,
128 independent replay jobs, and the final assembly job succeeded in
[run 49701918145](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49701918145).
The final log reports:

```text
PASS complete block51: 33554432 leaves, 4096 chunks, 584 intermediate modules, 4685 standard-only declarations
```

The [final audit artifact 16972379299](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49701918145/artifacts/16972379299)
contains the axiom log and report, the plan, the 128 bound receipts, and the
compiled assembly. Claude independently reviewed the complete archive,
recomputed its source-plan and assembly/audit hashes, checked the receipt
coverage and independently parsed the raw axiom log. The shared compiled data
module is not included in this archive; its hash is consistently pinned
across all producer, replay and assembly jobs. The source data and full CRT
traversal were independently checked.

PR #49 was approved and merged at
`41a4140311552978af87bc3a36e116813099f31e`, with a source tree identical to
both the reviewed head and the tested temporary PR merge commit `333a423`.
The final report has 4,685 declarations, no errors and no native-computation
axioms.

This proves only the unconditional lower bound for order 51; application to
orders 51–58 uses the separately proved exact analytic inequality and the
conditional effective x1z premise.
