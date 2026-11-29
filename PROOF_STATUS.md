# Proof status

Updated November 29, 2026.

| Claim | Current status |
| --- | --- |
| Finite consecutive smooth-pair set for any finite prime support | Proved in external proposed Størmer PR #42040; local wrapper drafted, CI verification pending |
| Finiteness of prime-complete pairs at fixed order | Simple subset corollary drafted, CI verification pending |
| Prime-complete code count ≤ 2^r − 1 | Open formalization task; expected from PR's code injection |
| OEIS A118478 and A002072 existence/specification lemmas | Definitions drafted; API and indexing verification pending |
| A118478(r) > A002072(r) for r > 13 | **Open mathematical conjecture** |
| No prime-complete consecutive pairs of order > 8 | **Open mathematical conjecture** |

**No claim of a completed proof of the wall or of termination is made.**

A passing build only verifies declarations without `sorry`/external axioms
under the pinned dependency. Reviewers should check all dependencies and
run `#print axioms` on theorems of interest.

## External foundation

[Burns and Bajaj, Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
closed unmerged. We pin
`4fa662b836fcb34933306d69b4842b6a7673542f`
and Lean `v4.33.0-rc1`.

The definitions, wrappers, and targets in this repository are separate from
the original upstream source.
