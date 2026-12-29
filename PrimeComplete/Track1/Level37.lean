import Mathlib

/-!
Level 37. Numeric support is encoded by divisibility by some power of
the explicit product of the primes through 157. Neither Ross's height
estimate nor completeness of a machine sweep is asserted here.
-/
namespace PrimeComplete.Level37

def P : ℕ := 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97*101*103*107*109*113*127*131*137*139*149*151*157
def W : ℕ := 27129807647978258459761875
def Pair (m : ℕ) : Prop := 0 < m ∧ ∃ e : ℕ, m*(m+1) ∣ P^e

theorem witness : Pair W := by
  refine ⟨by decide, 4, ?_⟩
  exact Nat.dvd_of_mod_eq_zero (by decide)

theorem exact_level_factor : 157 ∣ W+1 ∧ ¬ 157^2 ∣ W+1 := by
  decide

theorem witness_pell :
    (2*W+1)^2 = 1 + 32819919280499052728394621947239 * (2*4735632150)^2 := by
  decide

theorem crossing_nonhit {m R B : ℕ} (hc : B ≤ m*(m+1)) (hn : m+1 ≤ R) :
    B < R^2 := by
  calc
    B ≤ m*(m+1) := hc
    _ < (m+1)^2 := by nlinarith
    _ ≤ R^2 := by nlinarith

theorem pell_cap {m : ℕ} (h : m < 2^690) : 2*m+1 < 2^691 := by
  rw [show (2:ℕ)^691 = 2 * 2^690 by decide]
  omega

/-- Only the open upper tail containing the new prime needs exclusion. -/
theorem maximum_of_sweep
    (height : ∀ m, Pair m → m < 2^690)
    (previous : ∀ m, Pair m → ¬157 ∣ m*(m+1) → m ≤ 124225935845233319439173)
    (sweep : ∀ m, Pair m → 157 ∣ m*(m+1) → W < m → 2*m+1 < 2^692 → False) :
    IsGreatest {m : ℕ | Pair m} W := by
  refine ⟨witness, ?_⟩
  intro m hm
  change Pair m at hm
  by_cases h : 157 ∣ m*(m+1)
  · by_contra! hlt
    exact sweep m hm h hlt (lt_trans (pell_cap (height m hm)) (by decide))
  · exact le_trans (previous m hm h) (by decide)

end PrimeComplete.Level37
