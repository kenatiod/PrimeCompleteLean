# Indexed threshold chunks

The index selects left or right at each prefix step by comparison
with 2^(remaining depth). The membership equivalence proves complete
coverage without constructing a list in each certificate module.
IndexChecks covers a half-open interval. Singleton and append
theorems combine independent certificates into an exact full range.

Block 22–23 benchmark: T=2^73, 13 branch levels, 8192 leaves.
The monolithic proof and four independently compiled depth-two
chunks prove the same exclusion. Each chunk has 2048 leaves.
All constants are checked in Lean. No native evaluation is used.
Local heartbeat limits are finite (20M monolithic, 10M per chunk);
these are initial experimental limits, not calibrated performance
budgets. CI module times are useful but may be affected by parallelism.
Peak RSS and isolated wall-clock measurements remain to be collected.

The index coverage equivalence does not assert uniqueness of residues
for arbitrary invalid step lists; soundness requires valid prefixes
and suffixes. Full index range coverage is checked by the assembly
theorem, not by trusting a manifest or generator.

## Recorded CI comparison

PR #41, commit 6a11510d78ce24c44c37f80e4c163fe8f46530d4,
push run 49156186624, job 151214175539, ubuntu-latest.
Module wall times: unpartitioned 18 s; chunk 0 8.8 s, chunk 1 8.7 s,
chunk 2 8.7 s, chunk 3 5.8 s; assembly 3.2 s; data 3.4 s;
general indexed module 3.2 s. Parallel scheduling and module
overhead confound these measurements; RSS was not measured.
The order-20 pilot module took 10 s in run 49141498595.

The duplicate benchmark is no longer imported by the default root
or root audit. Reproduce separately, after the usual cache setup:
```sh
/usr/bin/time -v lake build +PrimeComplete.A118478Certificate.Block22Unpartitioned
lake env lean benchmarks/ThresholdBenchmarkAudit.lean > benchmark-axioms.log
python3 scripts/check_axioms.py root benchmark-axioms.log --policy benchmarks/threshold_axiom_policy.json --report benchmark-axioms.json
```
On macOS use /usr/bin/time -l instead of -v.

## Uniform width and production pilots

Blocks 24–26 and 27–29 each have depth 15, 32768 leaves,
65534 non-root nodes. Prefix depth 5 gives 32 indexed subtrees.
Sixteen separate modules each certify two adjacent indices
(2048 terminal leaves total), using a bounded List.range Boolean
check and the general indexChecks_of_range theorem. A uniform
width theorem combines the exact interval [0,32). The generator
is not trusted; all steps, ranges, support and exclusions are checked.
Local heartbeat cap 20M per chunk, recursion cap 8192.
No isolated performance or memory result yet.

## Block 30–34: scaling experiment

T=2^111, depth 18, 262144 terminal leaves, 524286 non-root
nodes. The production prefix has depth 6; 64 indexed subtrees
of 4096 leaves are grouped in 32 width-two certificates.
Each module has 8192 leaves and an 80M heartbeat cap.
The full range [0,64) is assembled with indexChecks_uniform.
An independent exact BigInt traversal found no admissible
candidate before submission; only the Lean certificate establishes
the theorem in the kernel.

The Threshold certificate benchmark workflow runs independent
matrix jobs for 4096, 8192 and 16384 leaves, using the same
initial index range starting at zero and common data. It records
elapsed time, peak RSS, CPU/memory environment, commit/toolchain
and strict axiom audit. The measured command excludes cache
setup and dependency compilation, but includes Lean startup
and audit printing. The three sizes use finite limits of
40M, 80M and 160M heartbeats. The workflow runs on this PR
when benchmark files change, and can be dispatched manually
after merge. Benchmark-only declarations are not imported
into the root library.

The previously documented Block22 reproduction command is
corrected to supply the required --report option.

## Terminal prime ordering experiment

Claude observed that branch primes are guaranteed to pass the
terminal allocation tests. The alternate block-24 benchmark lists
the nine non-branch primes first, descending, followed by the 15
branch primes in their original order. Both variants check exactly
indices [0,2), using unchanged CRT steps, threshold and prime set.
The paired workflow runs four measurements of each on one runner,
alternating order and using fresh Lean processes, with identical
20M heartbeat limits. It audits each result independently.
These are benchmark declarations, not production support or
validity certificates; existing production proofs are unchanged.
No measured speedup is claimed before the workflow completes.

Pre-optimization block-30 isolated measurements, PR #43 original
commit 053cd4461a9d49014225fc602e88b3847300bc5e, run 49179272200:
4096 leaves: 11.85 s, 8369208 KiB peak RSS;
8192 leaves: 20.15 s, 9515408 KiB;
16384 leaves: 36.89 s, 11888576 KiB.
All three benchmark audits passed.
