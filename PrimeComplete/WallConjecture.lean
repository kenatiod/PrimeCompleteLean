import PrimeComplete.ExponentCodes

/-!
# The A118478–A002072 wall conjecture

The proposition below is **OPEN**. It is a defined proposition, rather than
a theorem with a `sorry`; downstream files cannot use it without providing
a proof explicitly.

Størmer finiteness alone does not establish the wall.
-/

namespace PrimeComplete

/-- The open wall conjecture for every order strictly greater than 13. -/
def wallConjecture : Prop :=
  ∀ r : ℕ, 13 < r → A002072 r < A118478 r

/-- Equivalent per-order shape of the target. -/
def wallAt (r : ℕ) : Prop :=
  A002072 r < A118478 r

end PrimeComplete
