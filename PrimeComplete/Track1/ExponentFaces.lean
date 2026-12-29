import Mathlib

/-!
Local conditions for the simultaneous exponent sieve.
The units may be chosen separately at each modulus. A local witness need
not use the same exponent lift as a witness at any other modulus.
-/

namespace PrimeComplete.ExponentFaces

variable {R : Type*} [CommRing R] {L : ℕ} {x y b c : R}

/-- The gap-one test on two orbits under multiplication by L-th powers. -/
def LocalGap (L : ℕ) (x y : R) : Prop :=
  ∃ u v : Rˣ, y * (v : R) ^ L = x * (u : R) ^ L + 1

theorem of_gap (h : y = x + 1) : LocalGap L x y := by
  exact ⟨1, 1, by simpa using h⟩

/-- Refinement is monotone at the same modulus and for the same products. -/
theorem descend {M : ℕ} (hd : L ∣ M) (h : LocalGap M x y) : LocalGap L x y := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u ^ k, v ^ k, ?_⟩
  rw [show (↑(v ^ k) : R) = (v : R) ^ k by simp,
      show (↑(u ^ k) : R) = (u : R) ^ k by simp, ← pow_mul, ← pow_mul, Nat.mul_comm k L]
  exact huv

/-- A new left prime that is a unit at an old test can be absorbed. -/
theorem absorb_left (hc : IsUnit c) (h : LocalGap L x y) :
    LocalGap L (x * c ^ L) y := by
  obtain ⟨w, rfl⟩ := hc
  obtain ⟨u, v, huv⟩ := h
  refine ⟨w⁻¹ * u, v, ?_⟩
  rw [huv, mul_assoc, ← mul_pow, ← Units.val_mul]
  simp

theorem absorb_right (hc : IsUnit c) (h : LocalGap L x y) :
    LocalGap L x (y * c ^ L) := by
  obtain ⟨w, rfl⟩ := hc
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, w⁻¹ * v, ?_⟩
  rw [mul_assoc, ← mul_pow, ← Units.val_mul]
  simpa using huv

/-- Exact criterion at a newly supplied prime that kills the left side. -/
theorem zero_left : LocalGap L (0 : R) y ↔ ∃ v : Rˣ, y * (v : R) ^ L = 1 := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨v, by simpa using h⟩
  · rintro ⟨v, h⟩
    exact ⟨1, v, by simpa using h⟩

theorem zero_right : LocalGap L x (0 : R) ↔ ∃ u : Rˣ, x * (u : R) ^ L + 1 = 0 := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u, by simpa using h.symm⟩
  · rintro ⟨u, h⟩
    exact ⟨u, 1, by simpa using h.symm⟩

/-- A resolved test forbids either placement of an omitted prime. -/
theorem resolved (hr : ∀ u : Rˣ, (u : R) ^ L = 1)
    (h : y = x + 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    ¬ LocalGap L 0 y ∧ ¬ LocalGap L x 0 := by
  constructor
  · intro hg
    obtain ⟨v, hv⟩ := zero_left.mp hg
    rw [hr, mul_one, h] at hv
    exact hx (add_right_cancel (hv.trans (zero_add 1).symm))
  · intro hg
    obtain ⟨u, hu⟩ := zero_right.mp hg
    rw [hr, mul_one] at hu
    exact hy (h.trans hu)

/-- When a missing prime is put on the left, an L-th power on the
right supplies a witness even at the new prime itself. -/
theorem extend_left (h : LocalGap L x (b ^ L))
    (hc : IsUnit c ∨ (c ^ L = 0 ∧ IsUnit b)) :
    LocalGap L (x * c ^ L) (b ^ L) := by
  rcases hc with hw | ⟨hz, hb⟩
  · exact absorb_left hw h
  obtain ⟨w, rfl⟩ := hb
  rw [hz, mul_zero, zero_left]
  refine ⟨w⁻¹, ?_⟩
  rw [← mul_pow, ← Units.val_mul]
  simp

/-- Induct over any finite list of added factors at one modulus.
Apply separately at each modulus. This conclusion is only local. -/
theorem extend_list (cs : List R) (h : LocalGap L x (b ^ L))
    (hc : ∀ c ∈ cs, IsUnit c ∨ (c ^ L = 0 ∧ IsUnit b)) :
    LocalGap L (x * cs.prod ^ L) (b ^ L) := by
  induction cs with
  | nil => simpa using h
  | cons c cs ih =>
    have ht := ih (fun d hd => hc d (List.mem_cons_of_mem c hd))
    have he := extend_left ht (hc c (by simp))
    rw [List.prod_cons, mul_comm c, mul_pow, ← mul_assoc]
    exact he

end PrimeComplete.ExponentFaces
