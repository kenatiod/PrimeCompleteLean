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
upper bounds.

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
| Theorem 15, count squeeze | `no_smooth_branch_of_forced_two_power` | Forced divisibility 2^s of every smooth candidate index |
| Theorem 15, capacity squeeze | `no_smooth_branch_of_no_doubling_matching` | Forced divisibility and local doubling capacity implication |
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

## Remaining work

* Connect the fundamental split and filtered character matrix H^(t) to the
  forced index divisibility via the finite-field norm-one group; this is
  the remaining arithmetic bridge for the full statement of Theorem 15.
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

Focused [GitHub Actions run 50350525134](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50350525134) passed on 18 December 2026 at source commit `916e4d41f3e928f6bb3cd5a7fe90d1dd7c9824f6`. The existing character-matrix theorem and all eight audited index-bound theorems report exactly `propext`, `Classical.choice`, `Quot.sound`; none report `sorryAx`. Subsequent documentation-only commits do not change the Lean source.
