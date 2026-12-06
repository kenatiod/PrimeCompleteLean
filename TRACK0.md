# Track 0 — forced prime-support extension (memo v0.3)

Human–AI collaboration: Ken Clements and ChatGPT (OpenAI). This development
follows the December 3, 2026 Track 0 research memo, with the pinned toolchain
and definitions of the Størmer/Brocard/primorial branches. The development was stacked on PR #3 and is now merged into main.
It does not replace the independent Track 1 xyz package.

## Main theorem and open targets

For positive n, `through n x` is the inclusive consecutive product.
`landing n p = n + (p - n % p) % p` is the first multiple of p at or
above n; `G n x` is the maximum prime support of the block, and
`R n P` is the maximum landing point of primes through P.
`NextPrime n q` specifies the next prime, and `Eligible n q` requires
n composite and n+4<q. Using a relational boundary keeps the recurrence
computable while making the prime-gap requirement explicit.

The central reductions are:
- `required_extension`: a complete extension through u must reach R(n,G(n,x)).
- `pc_iff_required_le`: the prefix through x (at least two factors) is
  complete iff R(n,G(n,x))≤x.
- `forced_dichotomy`: within q steps the process crosses the boundary or
  reaches the least candidate endpoint.
- `crossing_iff_no_candidate`: crossing iff no complete endpoint exists
  between n+4 and q-1.
- `forced_iff_composite_exclusion`: the universally quantified iteration
  theorem is equivalent to exclusion of every all-composite block of
  length at least five.
- `R_ge_iff_threshold`: crossing iff G reaches the least missing prime.
- `not_universal_one_step`: the one-step condition fails at n=1330,
  q=1361; the recurrence instead goes from 1334 to 1353 to 1983.

**Open, not axioms**: `ForcedExclusion` and `TwoStepExclusion`.
The latter implies the former. Neither is claimed to have been proved.
`Brocard.TerminalPairBound` remains the separate open Track 1/2 interface.
The qualitative xyz-finiteness result alone does not establish that bound.

## File map

| File | Scope |
| --- | --- |
| `PrimeComplete/Track0/Support.lean` | Block and prime support definitions; factorial support; M3/M4 algebraic equivalences and bounds; symmetric reduction |
| `PrimeComplete/Track0/ForcedExtension.lean` | Landing lemmas, G and R, recurrence, termination and equivalence, threshold, explicit numerical counterexample |
| `PrimeComplete/Track0/Catalogue.lean` | 28-element pair catalogue; executable checker and its correctness; finite filters and conditional classifications |
| `PrimeComplete/Track0/Factorials.lean` | Cancellation, factorial-block reduction, hierarchy of exclusion statements, Surányi/Hickerson conditional reductions and short single-factorial audit |
| `PrimeComplete/Track0/Multisets.lean` | Bounded sorted factorial-representation enumeration, completeness proof and finite Hickerson audit |
| `PrimeComplete/Track0/Structural.lean` | GPF, floor threshold, cofactor criteria/cascade, permanent PC, FEF-to-PC, selected historical proof obligations |
| `PrimeComplete/Track0/A403173.lean` | Prime-gap maximum and equivalence to forced exclusion; explicit open terminal-to-forced-exclusion bridge |

**Verified milestone:** [CI run 47471134607](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47471134607)
at commit `9e09a6b` passed the full integrated build (8,704 Lake jobs).
All seven Track 0 modules, including Multisets and A403173, compiled.
The finite pair catalogue, short single-factorial audit, and complete
bounded factorial-multiset audit are certified. Principal symbolic
forced-extension and A403173 equivalence audits list only standard axioms;
numerical certificates use `native_decide`. See PROOF_STATUS.md for
the explicit remaining conjectures. No universal exclusion is claimed.

## Finite certificates and limitations

The catalogue and finite filters/audits use `native_decide` (compiled
decision procedures), explicitly distinct from a kernel-only computation.
The pair checker factors each term separately and applies a proved necessary
small-prime test before checking all primes through the ceiling.
The catalogue proof is partitioned into bounded index chunks.
Audit native-decision trust dependencies with `#print axioms`.

The C++ audit from the memo below 10^7 has NOT been reproduced in Lean.
The OEIS gap-length sequence A403173 and its exclusion equivalence are now
formalized. The asymptotic smoothness proposition, remaining carrier-capacity
bounds and deeper FEF characterizations still need formalization or completion.
The logarithmic squeeze and aggregate lattice-budget theorems are proved in
Track2/Squeeze.lean and Track1's lattice modules; uniform arithmetic exclusion
is open. Some of their prerequisites are provided in Structural.lean.
No finite audit is promoted to a universal tail theorem.

## Local checking

```sh
git checkout main
lake exe cache get
lake build
lake env lean PrimeComplete/Track0/ForcedExtension.lean
```

The integrated development is merged. Future changes should preserve the
verified baseline and explicit distinction between theorems and hypotheses.

## December 5 structural update

The binomial identity, factorial FEF, and both elementary composite-block restrictions are verified. Sylvester–Schur is now available through the attributed, audited dependency described in [SYLVESTER_SCHUR.md](SYLVESTER_SCHUR.md). `basic_composite_restrictions_proved` discharges the three-part structural obligation; the universal forced-exclusion and terminal bridge remain open.

## Prime-factor growth development (PR #13)

`PrimeGrowth.lean` gives exact equivalences `twoStep_iff_thresholdJump` and `forced_iff_strictReachableGrowth`, unconditional reachable GPF bounds, large-prime carrier capacity, binomial prime-support divisibility and Chebyshev mass bounds, and sufficient cofactor-layer crossing witnesses. These are reductions and necessary or sufficient conditions, not proofs of the universal exclusion propositions. The two localized tactic errors from the first CI run are corrected on the combined per-order/Track 0 branch, pending machine verification.
