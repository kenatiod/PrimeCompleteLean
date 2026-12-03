# Track 0 — forced prime-support extension (memo v0.3)

Human–AI collaboration: Ken Clements and ChatGPT (OpenAI). This development
follows the December 3, 2026 Track 0 research memo, with the pinned toolchain
and definitions of the Størmer/Brocard/primorial branches. The branch is
stacked on draft PR #3; it does not replace the independent Track 1 package.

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

**Verified milestone:** [CI run 47171017181](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47171017181)
at commit `e73c3255db4a7178f35ef7fcc3b4cfff0c53e27a` passed the default
build, including Support, ForcedExtension, Catalogue, Structural and
Factorials. The 28-element finite pair catalogue and the short single-factorial
audit compiled successfully. The axiom audit reported only
`propext`, `Classical.choice`, and `Quot.sound` for
`required_extension`, `forced_dichotomy`,
`forced_iff_composite_exclusion`, and `R_ge_iff_threshold`.
This is a **draft** development; the Multisets module was added after that
verified commit and requires its own successful build. Consult Actions for
the exact head; do not infer validation of later declarations from the
earlier run.

## Finite certificates and limitations

The catalogue and finite filters/audits use `native_decide` (compiled
decision procedures), explicitly distinct from a kernel-only computation.
The pair checker factors each term separately and applies a proved necessary
small-prime test before checking all primes through the ceiling.
The catalogue proof is partitioned into bounded index chunks.
Audit native-decision trust dependencies with `#print axioms`.

The C++ audit from the memo below 10^7 has NOT been reproduced in Lean.
The proposed OEIS gap-length sequence, the asymptotic smoothness proposition,
mass/logarithmic and carrier-capacity bounds, and the deeper FEF
characterizations and permanence proofs still need formalization or
completion. Some of their prerequisites are provided in Structural.lean.
No finite audit is promoted to a universal tail theorem.

## Local checking

```sh
git checkout bootstrap/track0-forced-extension
lake exe cache get
lake build
lake env lean PrimeComplete/Track0/ForcedExtension.lean
```

Keep the draft unmerged until the full build, exact finite checks, dependency
audit, and review of the mathematical statements are complete.
