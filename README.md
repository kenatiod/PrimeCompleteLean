# PrimeCompleteLean

Lean 4 formalization of prime-complete products of consecutive positive integers,
building on the proposed formalization of **Størmer's theorem**.

## Main mathematical target

For the first `r` primes `p₁,…,pᵣ`, let `Pᵣ = p₁⋯pᵣ`.

- **A118478(r)** is the least positive integer `m` for which `Pᵣ ∣ m(m+1)`.
- **A002072(r)** is the greatest positive integer `m` for which both
  `m` and `m+1` have no prime factor larger than `pᵣ`.

The central **open conjecture** is

```
∀ r : ℕ, 13 < r → A002072 r < A118478 r
```

The conjecture is stronger than the assertion that there are no prime-complete
consecutive products of order greater than 8.

## Foundation

We plan to build from [Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
an **unmerged** 2026 Størmer formalization by Alexander Benjamin Worth Burns
and Ravi Bajaj (Apache-2.0 license). It contains finiteness of consecutive
smooth pairs, Pell-equation lemmas, and exponent-code machinery.

The project will initially **pin its Mathlib dependency to the PR's exact
commit**, not claim that its Størmer module is available in released Mathlib.

## Proof status

**The wall conjecture is not proved.** A compiling declaration or a numerical
check is not a proof of the infinite tail. See `PROOF_STATUS.md` once the
Lean project bootstrap is added.

Research is human-directed and includes substantial AI assistance.
We welcome independent review of all definitions, proofs, imports, and
dependency assumptions.

## Related sequences

- [OEIS A118478](https://oeis.org/A118478) — primorial divisibility threshold
- [OEIS A002072](https://oeis.org/A002072) — largest consecutive smooth pair
- [OEIS A002071](https://oeis.org/A002071) — number of consecutive smooth pairs
- [OEIS A141399](https://oeis.org/A141399) — prime-complete consecutive pairs

## License

Project-authored code will be released under Apache-2.0. Imported source
retains its original notices and attribution.
