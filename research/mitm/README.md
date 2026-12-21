# Short CRT certificates for the four large R13 thresholds

[Checked revision](https://github.com/kenatiod/PrimeCompleteLean/tree/e1f876cfce98054ecaf8f7300013004424145797) · [GitHub run 50863567168](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50863567168) · [Proof sources](../../PrimeComplete/Mitm)

The four bounds below are unconditional. [Above13.lean](../../PrimeComplete/Mitm/Above13.lean)
supplies them directly to the existing `PrimeComplete.R13.exclude_above13`.
Its conclusion excludes every order r > 13 under the released hypothesis
`TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)`. It does not prove that hypothesis.
The new modules do not import the old large CRT assemblies. This check leaves the
through-13 Pell and interval-sieve certificates separate. It does not rebuild the
complete published closure or recheck every imported Mathlib declaration.

## Reproduce in a separate checkout

With Git, Python 3 and elan installed, use a new directory so a long-running
release replay retains its checkout and build products.

```sh
git clone --depth 1 --branch research/r13-mitm-pilot https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-Mitm
cd PrimeCompleteLean-Mitm
lake exe cache get
bash research/mitm/verify.sh 51
# For all four, the generic proof and the conditional R13 application
bash research/mitm/verify.sh all
```

Either command works by itself. Logs go in `.lake/mitm-evidence/` by mode.
The script runs the same targets sequentially, with replay immediately after
each build. The timed CI job built the blocks before replaying them. Use
`lake build +PrimeComplete.Mitm.Block51` for just the proof build. No
generated Pell archive, historical CI artifacts or R13 release checkout is
needed. The timings below used Linux hosted runners. Peak RSS includes
memory-mapped imports. Allow extra memory for the OS and avoid running two
such checks concurrently on a 16 GB machine.

## Measured costs

Wall time in seconds, including each Lake command's startup. RSS in GiB is
the larger of build and replay. Caches and hardware affect these numbers.

| Order | Prime interval | Bound exceeded | Scan proofs | Entries per scan | Build | leanchecker | Peak RSS |
|---|---|---|---:|---:|---:|---:|---:|
| 35 | 37–149 | 2^125 | 1 | 8192 | 21.27 | 19.69 | 8.55 |
| 39 | 41–167 | 2^142 | 2 | 16384 | 57.41 | 54.84 | 10.81 |
| 45 | 61–197 | 2^162 | 4 | 16384 | 112.43 | 109.29 | 11.16 |
| 51 | 79–233 | 2^183 | 16 | 16384 | 425.08 | 427.48 | 11.25 |

The combined job took about 23 minutes including setup, generic proof,
integration and audit. A second [Block 35 and 51 run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50860651149)
measured 503.03 and 488.43 seconds for Block 51 build and replay.
A single unsplit Block 51 run ended with a runner shutdown (exit 143).
Its cause was not established. The original Block 51 uses 4096 chunk
modules with two frontier indices each. The new version uses one block
module and 16 case proofs. This is a structural comparison, not a
same-machine speedup measurement.

[Timings](times.txt) and [axiom printouts](axioms.txt) are extracted from
job 156991505440, with timestamps removed. All six new modules were replayed
by leanchecker. All 26 audited declarations passed with no native allowances.
To recheck the retained reports alone from the repository root, run

```sh
python3 scripts/check_axioms.py root research/mitm/axioms.txt --policy research/mitm/policy.json --report audit.json
```

## Why the proof works

Let M be the product of the selected primes. Every admissible m is 0 or −1
modulo each selected prime. At each p choose its weight exactly when p does
not divide m. The tables are checked so that weights at other labels vanish
modulo p and the total right weight equals the total left weight plus one
modulo p. Therefore m plus the chosen right sum equals the chosen left sum
modulo every p, hence modulo M. This only requires a subset of the prefix.
See [Scan.lean](../../PrimeComplete/Mitm/Scan.lean), especially project,
combine and bound.

Reduce both sums modulo M. Write a for a left entry, b for a right entry.
The scan proves b+T < M and either a ≤ b or b+T < a for every such pair.
For 0 < m ≤ T the congruence forces m+b = a, contradicting both alternatives.
The scan carries a lower bound for future entries and the largest forbidden
right endpoint plus one for future left entries. Equal zero residues are
allowed, with the left tag first. The merge only needs to preserve membership.
The scan itself checks ordering.

For Block 51 the first two choices on each side are handled by splitL and
splitR. All 16 combinations give two lists of 2^13 entries each. Their
union covers 16 × 2^26 = 2^30 assignments. The same proof uses one right
split for Block 39 and one split per side for Block 45. The result establishes
the required lower bounds, without assuming the [computed exact subset
minima](../bank/Minima.md).
