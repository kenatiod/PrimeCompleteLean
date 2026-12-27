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

The width-two, two-worker configuration passed the full shard-127 rehearsal
(run 49692921120), including 32 independent chunk replays and a standard-only
37-declaration partial assembly for [8128,8192). Measured computation:
463.40 s build, 443.00 s producer replay, 528.63 s cross-runner replay.
The full 128-shard extrapolation is about 51 runner-hours before setup,
transfers and assembly. Memory guards fail production jobs closed.

## Status

The production workflow is `threshold-distributed51.yml`. Registration of
the headline is a requirement for the strict audit, not a claim of successful
verification. Do not count the block as certified until the complete
production workflow, receipt checks and headline audit have passed and the
source has been independently reviewed.

This proves only the unconditional lower bound for order 51; application to
orders 51–58 uses the separately proved exact analytic inequality and the
conditional effective x1z premise.
