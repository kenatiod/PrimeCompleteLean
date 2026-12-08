import PrimeComplete.Track1.X1Z
import PrimeComplete.OEIS.A141399Brocard

/-! Existing Track 0 and Track 1 predicates agree with the Mathlib-only API.
These bridges avoid changing the existing computational proofs. -/
namespace PrimeComplete

theorem isPrimeComplete_iff_track0 (n : ℕ) :
    IsPrimeComplete n ↔ Track0.PC n := Iff.rfl

theorem isPrimeComplete_iff_track1 (n : ℕ) :
    IsPrimeComplete n ↔ _root_.Track1.PrimeComplete n :=
  isPrimeComplete_iff_downward n

theorem isPrimeComplete_pair_iff (n : ℕ) :
    IsPrimeComplete (n * (n + 1)) ↔ Brocard.PairPrimeComplete n := Iff.rfl

end PrimeComplete
