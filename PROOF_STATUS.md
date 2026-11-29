# Proof status

Updated November 29, 2026.

| Claim | Current status |
| --- | --- |
| Finite consecutive smooth-pair set for any finite prime support | Proved in source from external proposed Størmer PR #42040; vendored with attribution; CI verification pending |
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
closed unmerged. We vendor its Størmer file from commit
`4fa662b836fcb34933306d69b4842b6a7673542f`, pin Mathlib to the reachable
master merge-base `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`,
and use Lean `v4.33.0-rc1`.

The file `PrimeComplete/External/Stormer.lean` is reproduced from the upstream
PR with original copyright and author notices intact. Definitions, wrappers,
and targets elsewhere in this repository are our project code.
