import PrimeComplete.Definitions

/-!
# Reusing Størmer's theorem

The central proof below is a direct application of a theorem from
Mathlib PR #42040. It must be independently compiled and audited.
-/

namespace PrimeComplete

/-- Størmer gives finiteness of the consecutive smooth pair set for every order. -/
theorem smoothPairs_finite (r : ℕ) : (smoothPairs r).Finite := by
  exact Nat.Stormer.finite_consecutiveFactoredNumbers (primeSupport r)

/-- Prime-complete pairs form a finite subset of the smooth pairs. -/
theorem primeComplete_finite (r : ℕ) :
    {m : ℕ | primeComplete r m}.Finite := by
  apply (smoothPairs_finite r).subset
  intro m hm
  exact hm.1

end PrimeComplete
