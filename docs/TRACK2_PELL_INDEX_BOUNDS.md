# Track 2 — Pell index bounds and finite matching

Companion to Section 7 of revision 4 of the combined character matrix
addendum (18 December 2026). This development is isolated from the
production catalogue theorems.

## Formal interface

`OddExternalSmooth D Y Q` says every odd prime dividing the integer
`Y` but not `D` belongs to the finite set `Q`. If `D` is a squarefree
divisor of a primorial and `Q` consists of its odd complement primes,
smoothness of the corresponding pair supplies this condition. The theorem
`oddExternalSmooth_of_prime_support` constructs precisely this filtered
set from a finite prime support of `Y`. Full support is NOT assumed by the
upper bounds. The lower bound, by contrast, comes from the presence of a
specified odd complement prime q₀. The corrected branch exclusions combine
`(q₀ : ℤ) ∣ (f^n).y` with `OddExternalSmooth`. A prime-complete candidate
must satisfy both when q₀ lies in the odd complement of D. Smooth pairs
that omit q₀ are not excluded by these theorems.

The elementary part uses actual Mathlib Pell solutions and their powers.
If the positive solution has odd first coordinate, every positive power
has odd first coordinate. If 2^s divides n, write n = 2^s k and start with
a = f^k. The doubling recurrence produces s factors of y_n. Every factor
is odd, exceeds one, and is coprime to D; any prime dividing a factor
cannot divide a later one (the next x is -1 modulo that prime, and all
later x are 1). Choosing one prime per factor thus defines an injection
from Fin s into Q, not just an informal counting argument.

## Status by result

| Addendum | Lean declaration in PellIndexBounds.lean | Inputs beyond the stated Pell/support hypotheses |
|---|---|---|
| Corollary 13 | `two_power_index_bound` | None |
| Theorem 15, count squeeze | `no_prime_complete_of_forced_two_power` | Required prime q₀: its presence forces 2^s to divide the index |
| Theorem 15, capacity squeeze | `no_prime_complete_of_no_doubling_matching` | Required prime q₀: its presence forces 2^s to divide the index, plus local doubling capacity implication |
| Two-adic local order argument | `forced_two_power_of_nonsquare` | Abstract group generator power, nonsquare and group-order hypotheses; not yet the finite-field realization |
| Theorem 12 | `divisor_count_of_primitive` | Unramified primitive witnesses at each nontrivial divisor |
| Proposition 14 | `divisor_capacity_matching` | Same primitive witnesses and rank-divides-capacity implication |
| Finite matching exclusion | `no_smooth_of_no_divisor_matching` | Same inputs, plus absence of an injective assignment |

The primitive witnesses must be odd, outside D, divide the actual Pell y
at the given index and divide no earlier positive Pell y. An unramified
primitive divisor of the normalized Lucas sequence y_d/y_1 at d > 1
provides exactly such a witness. Different indices cannot choose the same
prime. The divisibility `y_d | y_n` for `d | n` is proved using the
Pell multiplication law.

The abstract capacity function in the doubling theorem counts permissible
doubling layers. To instantiate it, let
N_q = q - (D/q), and M_q = N_q/2. A prime q dividing x_(2^j k) has
the corresponding norm-one element raised to index 2^j k of order four.
Thus 2^(j+2) divides N_q, so j+1 <= v_2(M_q). The matching interface is
parameterized by that implication, rather than postulating it as a Lean
axiom. The general divisor matching uses d | M_q instead.

## Review correction

Claude identified a mismatch between the former branch hypotheses and the
character argument: smoothness alone does not require the presence of the
particular obstructing prime. For example, D = 255255 at order 9 has odd
complement {19, 23}; x₁ = 1267111, y₁ = 2508 gives m = 633555, a smooth
candidate that omits 23. The corrected theorems explicitly assume q₀ divides
the candidate y-coordinate before applying the lower-index constraint.
The proof scripts use that hypothesis, not the smoothness hypothesis, to
obtain 2^s dividing n. This is a correction to the intended interface,
not a claim that the former conditional Lean implications were logically
invalid.

The same branch gives an example with a genuinely failing character row:
raise the order to 15 (p_r = 47). For q₀ = 47, D ≡ 45, b₁ = 1309 ≡ 40
modulo 47, so (-D/47) = +1 and (b₁/47) = -1. The norm-one group order is
48; Proposition 8 forces 8 dividing n whenever this q₀ is present.
Direct modular recurrence from (x₁,y₁) ≡ (38,17) gives the first eight
y-coordinates modulo 47 as 17, 23, 39, 27, 39, 23, 17, 0. The smooth
index-one candidate still exists and omits 47. This illustrates why the
required-prime hypothesis cannot be replaced by smoothness even when the
actual character obstruction applies.

## Lower-index bridge: witness extraction

The new declarations in `CombinedCharacterMatrix.lean` separate the
character argument from coverage and smoothness:

* `internalEntry_sum_eq_zero`: the internal rows vanish on any genuine
  squarefree split, without requiring any complement primes.
* `exists_obstructing_prime_of_trivial_kernel`: a genuine split with
  b ≠ 1 and trivial combined-matrix kernel supplies an odd prime q₀ in
  Q, outside D, with (-D/q₀) = +1, (b/q₀) = (-a/q₀) = -1.
* `exists_obstructing_prime_of_fundamental_split`: for positive u,v with
  a u² + 1 = b v² and fundamental y₁ = 2uv, the existing square-successor
  lemma rules out b = 1 at index one. Applying the preceding theorem to
  the filtered complement supplies the same witness with
  2^(s+1) | q₀ - (D/q₀). Here s = t+1 in H^(t).
  Existence of the positive split for odd x₁ is still supplied as an
  explicit input to this declaration.

Neither witness theorem assumes the fundamental solution is smooth or
has full support. Coverage of the witness prime will be used only in
the candidate to which the lower-index bound is applied.

### Alternative finite-field proof (on paper, not yet formalized)

Cyclicity of the norm-one group is not needed. Let q be an odd prime
outside D = ab, with (b/q) = -1, and let R = F_q[T]/(T²-D).
Write χ = (D/q), N = q-χ and w = v+(u/b)T. The split identity gives
w times its conjugate = 1/b, so w is a unit. The reduced Pell unit
η = x₁ + y₁T = b w² (where x₁ = 2bv²-1 and y₁ = 2uv).

Frobenius and Euler's criterion give T^q = χT. Thus if χ = +1,
w^(q-1) = 1; if χ = -1, w^(q+1) = 1/b. In both cases

    η^(N/2) = b^((q-1)/2) = -1.

In particular η^N = 1 but η^(N/2) ≠ 1, so the order of η has the full
2-part of N. If q divides y_n then η^n is scalar of norm one,
hence η^(2n) = 1. Therefore 2^(s+1) | N implies 2^s | n whenever
the witness q divides y_n. The identity works in the split algebra
as well as the nonsplit field. A separate exhaustive residue-class check
for odd primes through 47 tested 93,568 nonsplit and 88,656 split
admissible tuples with no failures. This is a sanity check, not a proof.
The argument should simplify the remaining
finite-field Lean development; it does not eliminate the need to
formalize the quadratic algebra, Frobenius, or the norm/power map.

For capacity, the same Frobenius calculation for any norm-one unit
gives η^N = 1 without the nonsquare assumption: η^q = η in the
split case and η^q = η⁻¹ in the nonsplit case.

## Remaining work

* Formalize the existence of the positive fundamental split for odd x₁.
* Realize the Pell unit in the quadratic algebra modulo the extracted
  q₀. Prove the half-order identity above (or use the previous abstract
  nonsquare group theorem) to discharge the required-prime lower-index
  input to Theorem 15.
* Prove the local order/capacity implications for the actual Pell unit
  over finite fields.
* Formalize Lemma 11 (Carmichael and the exceptional/ramified cases) to
  discharge the primitive-witness input to Theorem 12 and Proposition 14.
* Certify the computed rank/matching exclusions if integrating the filter
  into LC_Solver.

The new module contains no user-defined axioms. No proof of eventual closure
is claimed: index one has no nontrivial divisors and requires no doubling
layers. For Q empty the elementary bound excludes even positive indices
but cannot resolve smoothness of the fundamental solution.

## Reproduce the focused check

From the project checkout on the review branch:

```sh
lake env lean PrimeComplete/Track2/CombinedCharacterMatrix.lean
lake env lean PrimeComplete/Track2/PellIndexBounds.lean
```

The source prints the transitive axiom dependencies of the main theorems.
This focused build does not build the large production certificate tree.

## Verification record

Focused [GitHub Actions run 50350525134](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50350525134) passed on 18 December 2026 at source commit `916e4d41f3e928f6bb3cd5a7fe90d1dd7c9824f6`. The existing character-matrix theorem and all eight audited index-bound theorems report exactly `propext`, `Classical.choice`, `Quot.sound`; none report `sorryAx`. This was the pre-correction source. The subsequent correction replaces the two branch-wide theorems to distinguish required-prime coverage from smoothness. The elementary upper bound, group argument and general divisor matching are unchanged.

Corrected [focused run 50352574519](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50352574519) passed at source commit `7e009fba2a5be28881ca2088d81d04e38485cff1`. The corrected count and capacity exclusions and the six other audited index-bound declarations report exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. This is the focused check, not an entire production certificate-tree replay.


[Focused run 50366100879](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50366100879) passed at source commit `73ba11f548132b905e7c3efbda5a201b8bd8f222`. Both new witness-extraction declarations, the original combined matrix theorem, and all eight audited index-bound declarations report exactly `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`. The preceding run at `8b5cfe2b08dc0c9e2a6e04b8c3d3bd529e6deed0` failed because the two nonzero cases of `jacobiSym.trichotomy` were handled in reverse order; the corrected proof changes no theorem statement. The half-order proof and capacity realization described above remain on-paper targets, not certified declarations.
