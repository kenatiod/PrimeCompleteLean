import PrimeComplete.External.Stormer
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# Prime-complete consecutive products

This project uses OEIS indexing beginning at 1. The prime support for order
`r` consists of all primes *below* the 0-indexed `Nat.nth Nat.Prime r`,
i.e. exactly the first `r` primes.

The attributed Størmer source is vendored under PrimeComplete/External. Mathlib is pinned to the PR's common ancestor.
-/

open scoped BigOperators

namespace PrimeComplete

/-- The first `r` primes, with `primeSupport 0 = ∅`. -/
noncomputable def primeSupport (r : ℕ) : Finset ℕ :=
  (Nat.nth Nat.Prime r).primesBelow

/-- `P_r`, the product of the first `r` primes. -/
noncomputable def primorial (r : ℕ) : ℕ :=
  ∏ p ∈ primeSupport r, p

/-- The positive starting values of consecutive `S_r`-smooth pairs. -/
noncomputable def smoothPairs (r : ℕ) : Set ℕ :=
  Nat.Stormer.consecutiveFactoredNumbers (primeSupport r)

/-- Positive starting values for which `P_r ∣ m(m+1)`. -/
def admissible (r m : ℕ) : Prop :=
  0 < m ∧ primorial r ∣ m * (m + 1)

/-- A pair which is both smooth and supported on every prime in `S_r`. -/
def primeComplete (r m : ℕ) : Prop :=
  m ∈ smoothPairs r ∧
  ∀ p ∈ primeSupport r, p ∣ m * (m + 1)

/-- OEIS A118478: the least positive admissible starting value. -/
noncomputable def A118478 (r : ℕ) : ℕ :=
  sInf {m : ℕ | admissible r m}

/-- OEIS A002072: the greatest `S_r`-smooth consecutive starting value.
Størmer's finiteness theorem justifies using `sSup` for this set. -/
noncomputable def A002072 (r : ℕ) : ℕ :=
  sSup (smoothPairs r)

end PrimeComplete
