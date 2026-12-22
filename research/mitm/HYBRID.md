# Short CRT scans with prime tests for close differences

[Checked sources](https://github.com/kenatiod/PrimeCompleteLean/tree/49b40c1624de1654a0f0f49380382e5920b9eac0) · [CI verification](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50930055412) · [Timing and audit extracts](hybrid-results.txt)

The four unconditional statements are `(2 : ℕ)^b < A118478 s`.
They bound the least positive start covering the first s primes. They make no
minimality claim about the selected subsets. [HybridAbove13](../../PrimeComplete/Mitm/HybridAbove13.lean)
feeds the four results to the original `R13.exclude_above13` with the same
`TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)` assumption. This proves conditional
exclusion above 13. The separate through-13 classification and the full
December release are outside this replay.

## Reproduce on macOS or Linux

Use Git, elan and Python 3.11+ in a fresh directory. Leave any ongoing
release replay in its own checkout. No generated archive is needed.

```sh
git clone --depth 1 --branch research/r13-hybrid https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-Hybrid
cd PrimeCompleteLean-Hybrid
lake exe cache get
bash research/mitm/replay-hybrid.sh 35
```

Run `bash research/mitm/replay-hybrid.sh all` for the four proofs and the R13
application. Either command works on its own. A single block also accepts
39, 45 or 51. Replay uses Lean's leanchecker for each named module, without
rechecking all imported Mathlib proofs. Logs and the targeted axiom report
are under `.lake/hybrid-evidence/<mode>/`. Repeating a build uses the Lake cache.
Allow room for the OS in addition to the memory below. Run one at a time.
The CI timing driver `hybrid.sh` uses Linux GNU time. The portable launcher
uses Bash time and the same Lean targets.

## How it works

[Scan](../../PrimeComplete/Mitm/Scan.lean) supplies CRT projection, membership
of every selected sum and the merge. [Hybrid](../../PrimeComplete/Mitm/Hybrid.lean)
adds a test for close differences. Let M be the product of selected primes
and T the threshold. For a covering m, the checked weights give a left
residue a and right residue b with m+b congruent to a modulo M.
The sweep checks that the merged stream is nondecreasing and that b+T < M
at every right entry. Thus 0 < m ≤ T would force b < a ≤ b+T and m = a-b.

For each b, look ahead through the entire interval ending at b+T. Every
left entry strictly above b in this interval must miss at least one extra
prime q, meaning q does not divide (a-b)(a-b+1). The scan checks this by
natural-number remainder. Equal entries cannot yield positive starts.
The lower-bound lemma on suffixes justifies stopping at the first larger
entry. All extra primes are proved to belong to the required prefix.
Block 51 splits the left list on one choice to bound the peak list size.
The remaining three blocks take one scan each.

## Independent numerical control

`python3 research/mitm/hybrid_check.py` reconstructs roots on interleaved
subproducts and uses cyclic interval searches. It reads the Lean data,
checks each weight and counts all candidates before and after each extra
prime. Lean does not use these counts or Python as a proof input.

| s | b | Selected primes | Extra primes in order | Candidate counts |
|---:|---:|---|---|---|
|35|125|47–149|43, 41, 37|788 → 36 → 1 → 0|
|39|142|59–167|53, 47, 43, 41|1600 → 73 → 5 → 1 → 0|
|45|162|73–197|71, 67, 61|2750 → 73 → 1 → 0|
|51|183|97–233|89, 83, 79|8831 → 138 → 6 → 0|

## Four-block measurements

Linux hosted runner, seconds per Lake command. Peak RSS in GiB includes
mapped imports. These are incremental costs once the shared lemmas are built.
The [earlier pilot](README.md) column comes from a different run.

| s | Build | Replay | Total | Peak RSS | Earlier pilot total |
|---:|---:|---:|---:|---:|---:|
|35|16.17|14.41|30.58|7.19|40.96|
|39|23.19|20.03|43.22|8.00|112.25|
|45|37.02|31.77|68.79|9.65|221.72|
|51|84.35|75.97|160.32|11.17|852.56|
|Total|160.73|142.18|302.91||1227.49|

The two shared modules were built before the timed loop. Their build lines
in the extract are cache hits. The loop also replayed those modules and
built and replayed the conditional application. The entire timed script,
including its 16-declaration audit, took about 350 seconds after setup.
All 16 passed with zero native allowances.

## Same-runner Block 35 comparison

[Comparison commit](https://github.com/kenatiod/PrimeCompleteLean/tree/20140ea9123a8130e3de796d3f6d398f7bc8384a) · [Successful job](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50932210612/job/157227152694) · [All 80 timing rows](block35-comparison.tsv)

The job checked each proof against the identical proposition and audited
all four with only the three standard axioms. Commands ran sequentially
after building Spine. Each total sums the build and leanchecker commands,
including their per-process startup. The original group includes data,
32 chunks and assembly. The other rows are single numerical modules.
The last column adds the directly timed shared modules for each path
(ThresholdUniform, Scan, or Scan plus Hybrid). It excludes initial setup,
the shared Spine build and the final comparison file.

| Route | Build s | Replay s | Total s | Peak GiB | With shared modules s |
|---|---:|---:|---:|---:|---:|
|Original|492.22|524.66|1016.88|7.46|1029.45|
|24 primes|24.08|21.61|45.69|8.57|64.03|
|23 primes|18.68|18.21|36.89|8.03|55.23|
|21 plus three tests|16.15|14.45|30.60|7.19|65.81|

For a standalone Block 35 check the compact 23-prime option was fastest
including shared work. For a suite the hybrid proof amortizes its extra
generic module. Hardware and shared caches vary. Do not extrapolate this
ratio to a full R13 build. The first comparison run finished its proofs
but its report parser rejected multiline axiom lists. The linked rerun
allows whitespace and includes the hybrid case.
