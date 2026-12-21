# Prime-complete consecutive products · results inventory

Ken Clements and collaborators · research snapshot · 21 December 2026

For m > 0 put N = m(m+1), P = P⁺(N), s = π(P), Δ = s − ω(N).
A141399 consists of the starts m with Δ = 0. Write N = D z² with D squarefree.
Omissions from D count primes in the prefix absent from **D**. Deficit counts
primes absent from **N**. The Pell level of D can be smaller than s.
Unless specified, log is natural. No entry proves termination unconditionally.

## Reading the evidence

The two distinctions are mathematical hypotheses and verification method.
K3 denotes a reported Comparator comparison plus three kernels, KR a
standard-axiom build with independent replay, K a standard-axiom Lean check
without a documented independent replay here, N compiled decision dependencies,
S source inspection pending a declaration audit. CA denotes a computer-assisted
argument outside Lean. P2 means a paper argument reviewed within the collaboration
by ChatGPT and Claude. P1 awaits a consolidated second review. Neither paper
label implies external peer review. Labels describe specific revisions and
declarations. A theorem with an explicit premise can pass every axiom check.
Use the linked releases for their original trust records. Only the focused
Track 0 and Track 1 audit and the orders script are reproduced in this directory.

## Audit of 21 December

[Source revision](https://github.com/kenatiod/PrimeCompleteLean/tree/65fe2eeeb632690acb7c3c52e27a3d582136b815) · [successful run 50847087854](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50847087854) · [declarations](Audit.lean) · [axiom reports](axioms.txt)

Lean 4.33.0-rc1. **133 K, one N** in this focused audit. A10–A13, the
four x1z/xyz implications in C1–C2, the C7 implication and the conditional
C8–C10 declarations pass with standard axioms. The 795 and 1125 finite
filters, both steps at 1330, the single-factorial audit and the multiset
certificate now use kernel proofs. The one N is the legacy
`PrimeComplete.Track0.finite_pair_catalogue` through 633555.
`catalogue_of_kernel_range` in Audit.lean proves the same certificate from
`KernelSieve.RangeCatalogue 1 633556`. That bridge has standard axioms.
The earlier sieve assembly supplies the interval theorem separately.
This job did not regenerate that assembly or run a second kernel.
An implication checked here still requires the premises in its signature.

To verify the retained reports, run from the repository root

```sh
python3 research/bank/check.py research/bank/axioms.txt
```

The retained text consists of the 134 printouts from the audit step with
CI timestamps removed, in order. Its SHA-256 is
`aebb69b32b5c4cdd0702cdf6516bec531a5b934b8f45de6268b4ef42d7ad8fc5`.
The checker writes `bank.json`. It rejected test logs with a duplicate,
a missing entry, sorryAx, an unexpected axiom or the recorded native
dependency removed. For a fresh Linux build with elan and GNU time installed

```sh
lake exe cache get
bash research/bank/run.sh
```

The build runs focused targets sequentially. The largest observed maximum
resident set size was 11433200 KiB for the ForcedExtension build. No
A118478 block or six-omission replay is part of this job.

## Unconditional results

| ID | Statement and scope | Evidence | Paper |
|---|---|---|---|
| A1–A2 | The 28 listed starts are exactly the starts through 633555, and separately exactly those of order at most 13 at all heights. Their orders are at most 8. | [Kernel assembly](https://github.com/kenatiod/PrimeCompleteLean/blob/76f1e99fc9ad14f87866232191f4bea4fdb9dc0a/PrimeComplete/OEIS/A141399Kernel.lean), [run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48686817372), KR per project record | I |
| A3 | CRT lower bounds for A118478 at block starts 20, 22, 24, 27, 30, 35, 39, 45, 51, used through 58. These are thresholds, distinct from exact minima through 66 computed outside Lean. | [R13 evidence](https://github.com/kenatiod/PrimeCompleteLean/blob/A141399-R13-closure-v1/docs/R13_CLOSURE.md), KR distributed | I |
| A4–A5 | Odd-coordinate primitive divisors at every n > 1, rank capacities, divisor matching, τ(n)−1 ≤ card Q, n ≤ (P+1)/2 under external smoothness, parity and character tests. Of 598 parameters missing ≤3 **odd** primes at 41, 61 excluded at all indices, 325 including those 61 at index one. | [PellPrimeCoverage](https://github.com/kenatiod/PellPrimeCoverage/tree/689d6c60e30a03d1b7e85387571289ed8b888492), [project verification](https://github.com/kenatiod/PellPrimeCoverage/actions/runs/50809792709), K3. Registration is separate. | II |
| A6–A7 | Exact support forces the external ranks together with 1 to equal the divisors of n. Transfer under powers, arbitrary-witness deficit floor, cubic descent, eligibility and third-capacity bound. | [PellSupport](https://github.com/kenatiod/PrimeCompleteLean/tree/43d3796876c8eb11e9a32dfde4fc67a241c571d9/research/independent), 21 statements, K3 | II |
| A8 | At every index the 698 specified cubic parameters admit no 41-smooth pair. | [Cubic698](https://github.com/kenatiod/PrimeCompleteLean/tree/e6bf8ff3a3e83518ff6598ee1129c4fc9e8a3987/research/cubic698), K3 | II |
| A9 | 24 ≤ s ≤ 43, squarefree D supported on the first s primes with ≤6 omissions including 2 if absent, odd a > 2 and b > 0 with a²−Db²=4. No positive pair m(m+1)=Dz² supported there, at any height. | [sixCertified](https://github.com/kenatiod/PrimeCompleteLean/tree/21f46c0599ff230fe7907c846efd84cb61cc1d26/research/inner-assembly), [Zenodo](https://zenodo.org/records/25466951), K. Replay and Comparator pending. [General squeeze](https://github.com/kenatiod/PrimeCompleteLean/tree/1e2b77bcd18eb8b4f605fcb260c103da0152c1dd/research/squeeze) | II |
| A10 | Support maps for triples, quadruples and (n−1)(n+1). | [Support](../../PrimeComplete/Track0/Support.lean) | I |
| A11 | Forced-extension dichotomy, equivalence of universal crossing and A403173 ≤ 4. The one-step version fails at 1330. | [ForcedExtension](../../PrimeComplete/Track0/ForcedExtension.lean), [A403173](../../PrimeComplete/Track0/A403173.lean) | I |
| A12 | Factorial FEF property, composite-interval restrictions, factorial-block reduction. | [Structural](../../PrimeComplete/Track0/Structural.lean), [Factorials](../../PrimeComplete/Track0/Factorials.lean), [attribution](../../SYLVESTER_SCHUR.md) | I |
| A13 | Finite short-block audits for single factorials and sorted multisets. | [Audit manifest](Audit.lean), [Multisets](../../PrimeComplete/Track0/Multisets.lean) | I |
| B1 | No prime-complete pairs of orders 14–25. Any further start has P ≥ 101. | [External upper bound and CRT](Orders.md), CA, erratum text check pending | I |
| B2 | No prime-complete pair with P ≥ 43 has squarefree part D dividing 43#. | P2 + CA. [Four supporting Lean lemmas](https://github.com/kenatiod/PrimeCompleteLean/tree/699ad63d15a1ff862d6aeb7370ca98b2388cb70f/research/propagation) do not certify the enumeration or analytic tail. | II |
| B3 | For a prescribed prefix supporting D, take the least odd-coordinate base and L = lcm of missing odd primes' ranks (empty lcm 1). The branch has exact support iff the power at L is smooth. Coverage forces L to divide every candidate index and the ordinate at L divides each later candidate ordinate. | Paper corollary of A6, with D > 1 squarefree | II |
| B4 | For every fixed ε > 0 sufficiently large prime-complete pairs have D > P^(2−ε). | P2, squarefree growth argument | II |
| B7 | With a prime-power endpoint and Δ ≤ 10 the maximum start is 4879680, attained beside 47⁴. | CA, 88 starts independently reproduced. General argument to be reviewed separately. | II |
| B11–B13 | At most six omissions. Cubic branches excluded for P ≥ 10³⁰ or s ≥ 1.4 × 10²⁸. Ordinary indices ≥3 excluded for P ≥ 10³⁵. Square predecessor excluded for P ≥ 43. For fixed δ in (0,1), the analytic cubic and higher-index arguments allow j ≤ (1−δ) log P/log log P eventually. | P2, 20 December narrow-branch propositions. Matveev is a paper dependency. The finite cubic result leaves a gap above 43. | II |

## Conditional consequences

| ID | Explicit input | Consequence and evidence | Paper |
|---|---|---|---|
| C1–C2 | xyz finiteness half or its x1z specialization with κ > 1 | [Eventual Wall](../../PrimeComplete/Track1/EventualWall.lean) and finiteness. No numerical onset follows. [Track 1](../../PrimeComplete/Track1/X1Z.lean), Lean | I |
| C3 | A118478(r) > A002072(r) for every r > 13 | Catalogue equality, cardinality 28 and greatest start 633555, A1–A2 kernel assembly | I |
| C4 | For **every** m > 0 with P > 41, log m ≤ (67/20)P^(2/3) − 27/2 | Same three conclusions. [R13](../../PrimeComplete/OEIS/R13Closure.lean), KR. B1 and the envelope check use different computations. After the external check only P ≥ 101 remains for the inequality. | I |
| C5–C6 | Finiteness of A141399, or respectively the terminal bound 633555 | Finitely many Brocard indices, or respectively exactly 4,5,7. [Separate Lean implications](https://github.com/kenatiod/PrimeCompletePalomar). See also the [external classification](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b). | I |
| C7 | Terminal bound | [Primorial pair](../../PrimeComplete/PrimorialPairs.lean) starts 1,2,5,14,714. | I |
| C8 | Terminal bound and proved finite catalogue | 13 triple starts through 440, seven quadruple starts through 63, symmetric centers 2m+1 through 1267111. [Catalogue](../../PrimeComplete/Track0/Catalogue.lean) | I |
| C9–C10 | Terminal bound, proved finite catalogue **and** forced exclusion of prime-complete all-composite blocks of length ≥5 | Surányi under 2 ≤ a ≤ b and b+2 ≤ c gives (6,7,10). Hickerson gives four representations under the sorted multiset hypotheses. The source also isolates weaker specialized exclusions. R13 alone does not supply the long-block premise. [Factorials](../../PrimeComplete/Track0/Factorials.lean), [Multisets](../../PrimeComplete/Track0/Multisets.lean) | I |
| C12 | GRH for the relevant Kummer-field Dedekind zeta functions | Each neighbor eventually has more than P^(1/2−ε) distinct prime divisors for fixed ε > 0. P2 | II |
| C13 | GRH for the splitting estimates in the narrow-branch argument | Ordinary index 2 excluded at P ≥ 10³⁵ with ≤6 omissions. P2 | II |

## Review queue and limits

- **P1** B5–6, B8–10, B14–15. Sixth-power sieve, low-height index restriction, five-block identity, exceptional-character density, signed-part reentry, fixed-support height bounds, CRT-class exclusions and local lifting. Check full hypotheses against the individual drafts before quoting. Do the same for C11 (character GRH) and C14 (abc and normalized indices dividing 12). C15–16 (geometric criterion and smooth cubes) await the side papers.
- **Spectral note.** The proposed consecutive height inequality and 465/196 limitation are paper calculations. The inactive-prime proof has no compiled project certificate. They are outside the Lean inventory.
- **Archive evidence.** The 272,702 rows are height-capped. The ten-hole and one-fifth results require archive completeness in addition to the covering calculation. They give no universal law for dip depths.
- **Corrections.** Both 633555 and 633556 are composite. 194480 cannot be the greatest such start. The 598 and 698 parameter families overlap and must not be added. Within the narrow tail the primitive non-cubic index-one case remains open, as does unconditional index two. Global finiteness, the terminal value, the Wall, R13 and the universal long-block exclusion remain open in this program.

