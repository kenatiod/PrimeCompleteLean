# Final production block 51–58: pilot and resource sizing

The target is 2^183 < A118478(51), with the existing exact analytic
inequality primary_51_58_threshold. All 51 primes through 233 are
checked. Descending CRT steps stop after 25 primes (233 down to 103);
the final modulus is 19089543291025914980185209019245554462347941541927643161,
strictly larger than 2^183.

Independent exact C++ traversal (scripts/verify_block51.cpp):
33,554,432 leaves; 21,550,636 positive candidates <= 2^183;
zero admissible. The fixed 256-bit arithmetic is sufficient because
every direct lift remains smaller than the final modulus (184 bits).
This is numerical evidence, not Lean certification.

Block45 had 23 steps, prefix 11, 2048 frontier indices, 512 chunks
of width four, 32 producer and 32 replay shards. In PR #48 logs
(workflow 49551038747), samples from producer shards 0, 7, 15, 23
show individual chunk builds 6.0–9.2 s and roughly 19–26 s between
successive chunk-build completions (including replay and overhead).
These are samples, not a full-run timing distribution.

For block51 use prefix 13 and suffix 12, giving 8192 frontier
indices and 4096 terminal leaves per index. The four benchmark
modules cover [0,4), [2048,2052), [4096,4100), [8188,8192).
Each checks 16,384 leaves using decide +kernel and the existing
IndexChecks soundness theorem. The pilot workflow records GNU time
wall-clock and maximum resident memory for compilation and leanchecker
replay, plus a strict axiom report. It does NOT assert a full block
exclusion or register one in the production headline registry.

After measuring pilot results, select final chunk width, producer/replay
shard size and hierarchical assembly fanout. A width-four baseline would
require 2048 chunk modules; 64 shards of 32 chunks would give 524,288
terminal leaves per producer, twice the work per producer of block45.
Actual limits must be checked before choosing that configuration.
Preserve exact half-open interval coverage, cross-runner replay receipts,
source/artifact pins and the final standard-only headline audit.

Do not change the R=17 constants or count this block as certified until
the full distributed production workflow succeeds.
