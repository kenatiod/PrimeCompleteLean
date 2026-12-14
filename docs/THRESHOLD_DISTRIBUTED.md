# Distributed threshold pilot: block 35–38

PR #44 uses the prime ordering suggested and independently tested by Claude:
non-branch primes first (descending), then branch primes. The paired
block-24 experiment at commit 80a9112d4811e92e8f113afef9087619504725c6,
run 49181641076, gave mean 8.4375 s versus 5.4300 s (35.6% less time).
Mean peak RSS fell from approximately 7.41 to 6.96 GiB.
No general soundness theorem changes.

Block 35: T=2^125, depth 19, 524288 leaves and 1048574 non-root nodes.
Prefix depth 7, 128 subtrees; 32 width-four modules each have 16384
terminal leaves, finite 160M heartbeat cap. Exact independent traversal
found zero admissible leaves. The production module is deliberately
not imported by PrimeComplete.lean; its dedicated audit covers 37
declarations (four data facts, 32 chunks, assembly).

Four CI shards each build and audit eight modules. Final job checks
exact shard coverage, commit/toolchain/manifest pins, source and olean
SHA256, then invokes Lean directly on the assembly and audits every
declaration. Rerun failed jobs in the same workflow run; artifact
names are stable and overwritten on retry. Cross-run reuse is not
implemented. The .olean files are trusted outputs of pinned CI,
not self-authenticating proofs; hashes establish integrity, not
kernel soundness. Independent replay from source:
```sh
lake build +PrimeComplete.A118478Certificate.Block35Assembly
lake env lean benchmarks/Block35Audit.lean > block35-axioms.log
python3 scripts/check_axioms.py root block35-axioms.log --policy benchmarks/block35_axiom_policy.json --report block35-axioms.json
```
No new native computation or mathematical axioms are permitted.
Independent external kernel replay is not yet implemented for these
artifacts. A successful distributed run does not replace source replay.

The separate memory benchmark runs distinct 16384-leaf certificates at
1, 2, 4, 8 processes. It samples descendant aggregate RSS/PSS/USS,
host available memory, swap free and cgroup memory.current when
available. Linux only; shared pages are apportioned by PSS. Sampling
is approximate, not an exact instantaneous peak. A 1.5 GiB host
available-memory guard terminates all active processes and records
memory_guard, explicitly incomplete, rather than claiming success.
The guard is best effort; an OOM can still occur between samples.
Results on hosted Linux cannot establish macOS memory behavior.
The 16384-leaf production choice is provisional pending measurements.
