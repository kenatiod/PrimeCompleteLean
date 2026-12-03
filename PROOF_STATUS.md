# Proof status

Updated December 3, 2026.

| Claim | Current status |
| --- | --- |
| Finite consecutive smooth-pair set for any finite prime support | Proved in attributed source from external Størmer PR #42040; vendored with attribution; project CI passed (December 3, 2026) |
| Finiteness of prime-complete pairs at fixed order | Lean-checked subset corollary in `PrimeComplete/StormerBridge.lean`; project CI passed |
| Prime-complete code count ≤ 2^r − 1 | Open formalization task; expected from PR's code injection |
| OEIS A118478 and A002072 existence/specification lemmas | Definitions drafted; API and indexing verification pending |
| A118478(r) > A002072(r) for r > 13 | **Open mathematical conjecture** |
| No prime-complete consecutive pairs of order > 8 | **Open mathematical conjecture** |
| Terminal bound: no prime-complete pair starts above 633555 | **Open mathematical conjecture**; expressed explicitly as `Brocard.TerminalPairBound` |
| If the terminal bound holds, Brocard solutions have pair start at most 633555 | **Lean-checked conditional theorem** `Brocard.brocard_pair_bounded` |
| If the terminal bound holds, Brocard factorial indices are at most 15 | **Lean-checked conditional theorem** `Brocard.brocard_factorial_index_le_fifteen` |
| Exact Brocard check for indices 0 to 15 | **Lean-checked finite arithmetic** `Brocard.brocard_finite_audit` |
| Erdős Problem #398, conditional on the terminal pair bound | **Lean-checked conditional theorem** `Brocard.erdos_398_of_terminal`; CI passed December 3, 2026 |
| Lagarias–Soundararajan XYZ with some `κ>1` implies its X1Z specialization | **Lean-checked conditional theorem** `Track1.x1z_of_xyz` in independently pinned `Track1XYZ/` |
| X1Z (`κ>1`, finitely many exceptions) implies A141399 is finite | **Lean-checked conditional theorem** `Track1.finite_of_x1z`; non-effective |
| XYZ implies A141399 is finite | **Lean-checked conditional theorem** `Track1.finite_of_xyz`; independent CI passed Dec 3, 2026; **does not prove terminal value** |
| Formal equivalence of `Brocard.PairPrimeComplete` with the existing indexed `primeComplete` predicate | **Future interoperability lemma**; both are intended to capture prime-complete products but the equivalence has not yet been mechanized |

**No claim of a completed proof of the wall or of termination is made.**
The Brocard result is a genuine proved **implication**: the terminal bound remains
an explicit hypothesis and is not supplied by an axiom or proved here.

The Brocard source uses a prime-divisor characterization of prime-completeness:
`PairPrimeComplete k` means that for some integer bound `b ≥ 2`, a prime
divides `k(k+1)` if and only if it does not exceed `b`. Its exact bridge
to the earlier `primeComplete r k` definition remains a distinct Lean task.

[Successful Brocard CI build (December 3, 2026)](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47120633355).

A passing build only verifies declarations without `sorry`/external axioms
under the pinned dependency. Reviewers should check all dependencies and
run `#print axioms` on theorems of interest.

## External foundation

[Burns and Bajaj, Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
closed unmerged. We vendor its Størmer file from commit
`4fa662b836fcb34933306d69b4842b6a7673542f`, pin Mathlib to the reachable
master merge-base `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`,
and use Lean `v4.33.0-rc1`.

The file `PrimeComplete/External/Stormer.lean` is reproduced from the upstream
PR with original copyright and author notices intact. Definitions, wrappers,
and targets elsewhere in this repository are our project code.

## Track 1 conditional finiteness (xyz)

[Track 1 CI pass, December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613) compiles
[`Track1XYZ/PrimeCompleteX1Z.lean`](https://github.com/kenatiod/PrimeCompleteLean/blob/58edab44c0c16e53bfa3145c456ba6c61da02396/Track1XYZ/PrimeCompleteX1Z.lean)
using Lean `v4.36.0-rc2` and Mathlib commit `a151a9c`, in its
own pinned Lake package. The original Størmer/Brocard package remains
on Lean `v4.33.0-rc1`.

The original source, from Ken's November 2026 Track 1 work, uses no
`sorry` for its proof theorems; `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound`.

The statement accepts `Track1.XYZ` explicitly, an **unproved**
finiteness-half conjecture with a smoothness exponent strictly
greater than one. The conclusion is *finiteness* of prime-complete
consecutive pairs, with no explicit bound on their terminal value.
A direct formal equivalence with the order-indexed predicate
`PrimeComplete.primeComplete` remains to be added.
