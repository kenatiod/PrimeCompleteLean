# Block 39–44 distributed certificate

Threshold 2^142; depth 21; 2097152 leaves; 4194302 non-root nodes.
Independent exact BigInt traversal found zero admissible candidates.
Non-branch-first ordering credited to Claude; 9-step prefix gives
512 indexed subtrees; 128 width-four chunks of 16384 leaves each.
Sixteen groups of eight chunks and a final uniform-width assembly
avoid a single large interval_cases proof. All 149 declarations are
subject to a dedicated standard-axiom-only audit.

Sixteen producer shards, at most eight concurrent, each compile and
replay eight chunks and replay the shared data. The assembler verifies
pinned source/toolchain/manifest/shared-data and artifact hashes, imports
chunks, checks and replays the 16 groups and final theorem. The same
trusted-CI-output boundary as block 35 applies; cross-runner downloaded
artifact replay is required before the last two blocks. This pilot
retains the previously validated fixed-block script design rather
than changing the block-35 workflow. Per-shard CI logs record compilation
and replay times; no extrapolation is a measured final-block runtime.

Independent source verification:
```sh
lake build +PrimeComplete.A118478Certificate.Block39Assembly
lake env lean benchmarks/Block39Audit.lean > block39-axioms.log
python3 scripts/check_axioms.py root block39-axioms.log --policy benchmarks/block39_axiom_policy.json --report block39-axioms.json
```
The separate workflow runs weekly, on relevant changes and manually.
The dependency trigger list is conservative but not a formally derived
transitive dependency closure; maintain it as imports change.
Scheduled failure notification preferences still need maintainer confirmation.
The full Track 1 closure theorem is not part of this PR.
