import Mathlib

/-! Arithmetic behind the 157-smooth height certificate.
The initial Lehmer inequality and the lattice exclusions are external.
No axiom or numerical sweep is imported. -/
namespace PrimeComplete.Height157

/-- Squared norm charge after keeping the two signs separate.
S is the squared exponent norm, u and v the two rounding losses. -/
theorem signed_charge (H S u v gap : ℝ)
    (hs : S ≤ 2*H^2) (hu : 0 ≤ u) (hu' : u ≤ H)
    (hv : 0 ≤ v) (hv' : v ≤ H) (hg : 0 ≤ gap) (hg' : gap ≤ 1) :
    S + (gap - u + v)^2 ≤ 2*H^2 + (H+1)^2 := by
  have h : 0 ≤ (H+1 - (gap-u+v)) * (H+1 + (gap-u+v)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

def charge (H : ℕ) := 2*H^2+(H+1)^2

theorem small_stage_margins :
    charge 4621 < 1034470473 ∧ charge 580 < 140269618 ∧
    charge 530 < 4254660 ∧ charge 440 < 584239 ∧
    charge 385 < 560437 ∧ charge 380 < 469526 := by decide

def step (m H K : ℕ) : Prop := m+1 ≤ 2^H → m < 2^K

theorem chain {m H₀ : ℕ}
    (start : m+1 ≤ 2^H₀)
    (a : step m H₀ 4621)
    (b : step m 4621 580) (c : step m 580 530)
    (d : step m 530 440) (e : step m 440 385)
    (f : step m 385 380) (g : step m 380 371) :
    m < 2^371 := by
  unfold step at *
  have h1 := Nat.succ_le_of_lt (a start)
  have h2 := Nat.succ_le_of_lt (b h1)
  have h3 := Nat.succ_le_of_lt (c h2)
  have h4 := Nat.succ_le_of_lt (d h3)
  have h5 := Nat.succ_le_of_lt (e h4)
  have h6 := Nat.succ_le_of_lt (f h5)
  exact g h6

theorem pell_cap {m : ℕ} (hm : m < 2^371) : 2*m+1 < 2^372 := by
  rw [show (2:ℕ)^372 = 2 * 2^371 by decide]
  omega

/-- If the first odd unit already reaches the old product cap, no
real part at least its cube fits below the certified Pell cutoff. -/
theorem cube_exclusion {x X : ℕ}
    (h : 2^132 ≤ x) (hc : x^3 ≤ X) (hu : X < 2^372) : False := by
  have hpow : ((2:ℕ)^132)^3 ≤ x^3 := Nat.pow_le_pow_left h 3
  exact (not_lt_of_ge (le_trans (by decide : (2:ℕ)^372 ≤ (2^132)^3)
    (le_trans hpow hc))) hu

end PrimeComplete.Height157
