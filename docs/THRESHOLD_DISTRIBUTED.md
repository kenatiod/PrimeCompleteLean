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

## Review corrections (Claude, PR #44)

Each shard manifest now pins the shared Block35Data.olean SHA256,
and assembly checks it against its own build. A mismatch fails closed.
Each shard replays its compiled modules with the bundled checker:
```sh
lake env leanchecker -v PrimeComplete.A118478Certificate.Block35Chunk00
```
The final assembly is also replayed. This is the same Lean kernel,
not an independent implementation, and the replay is performed on
the producing runner, not after transfer. Artifact hashes still
protect the transfer; a separately sharded replay of downloaded
artifacts or external kernel replay remains a future strengthening.
The distributed workflow now runs weekly and on main pushes or PRs
affecting any local Lean source, dependency pin, or its audit/build
scripts. The eventual full closure module must import all block
assemblies and have its own production verification workflow.
That closure theorem is not yet implemented.

Original memory run 49182875507 (GiB):
workers / RSS / PSS / USS / cgroup peak / min MemAvailable
1 / 0.802 / 0.798 / 0.798 / 13.62 / 12.76
2 / 1.578 / 0.871 / 0.171 / 14.61 / 11.12
4 / 3.200 / 1.019 / 0.290 / 14.69 / 7.71
8 / 6.448 / 1.294 / 0.557 / 14.82 / 3.68
All 15 benchmark audits passed, but process-level memory is suspect.
The revised sampler scans process PPid relationships rather than
only the main thread's children file, records executable and PID
details, and independently measures per-command peak RSS using
GNU time. The report explicitly marks whether all Lean workers
were observed concurrently and whether aggregate sampled RSS
reaches at least 90% of the largest individual peak. This is a
sanity check, not a guarantee of precise simultaneous peaks.
Do not interpret private-memory scaling when validation is false.
