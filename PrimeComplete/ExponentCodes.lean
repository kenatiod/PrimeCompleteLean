import PrimeComplete.StormerBridge

/-!
# Størmer exponent codes for prime-complete pairs

The imported Størmer proof supplies a three-valued code and an injectivity
theorem for consecutive smooth pairs. In a prime-complete product, no prime
factor in the first `r` primes is absent, so its code uses only `1` and
`2`. The code must contain at least one `1`.

This motivates the sharper **OPEN proof obligation**:
  `#(prime-complete consecutive pairs of order r) ≤ 2^r - 1`.

We deliberately record the target as a `Prop` (not a proved `theorem`).
No `sorry` or axiom is used to pretend the specialization is established.
-/

namespace PrimeComplete

/-- Counting statement to prove using the imported injective exponent code. -/
def fullSupportCodeBound : Prop :=
  ∀ r : ℕ, Set.ncard {m : ℕ | primeComplete r m} ≤ 2 ^ r - 1

end PrimeComplete
