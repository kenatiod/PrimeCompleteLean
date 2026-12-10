/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements (with ChatGPT)
-/
import PrimeComplete.Core.SupportDeficit
import PrimeComplete.OEIS.A141399Finiteness

/-!
# Branch ceilings and the two exclusion routes

The exact order of a positive pair is the least order at which it is
smooth. The branch-ceiling conjecture is parameterized by its starting
order, and is not an axiom. No finite-window computation enters the
statements or proofs.
-/

namespace PrimeComplete

open scoped BigOperators

/-- A cheap upper bound for H_d; c = max 1 (C.sup id) is a valid choice. -/
theorem largestSubsetProduct_le_pow {C : Finset ℕ} {c d : ℕ}
    (hc : 1 ≤ c) (hC : ∀ p ∈ C, p ≤ c) :
    largestSubsetProduct C d ≤ c^d := by
  unfold largestSubsetProduct
  apply Finset.sup_le_iff.mpr
  intro T hT
  obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hT
  have ht := Finset.mem_powerset.mp hsub
  exact (Finset.prod_le_pow_card T id c (fun p hp => hC p (ht hp))).trans
    (pow_le_pow_right₀ hc hcard)

/-- Power version of SDL, avoiding subset enumeration. -/
theorem supportDeficit_ge_succ_of_pow_lt
    {S : Finset ℕ} {D z c d : ℕ} (hz : 0 < z)
    (hc : 1 ≤ c) (hC : ∀ p ∈ complementaryPrimes S D, p ≤ c)
    (h : z*c^d < complementaryProduct S D) :
    d+1 ≤ supportDeficit S D z := by
  apply supportDeficit_ge_succ_of_mul_lt hz
  exact lt_of_le_of_lt (Nat.mul_le_mul_left z (largestSubsetProduct_le_pow hc hC)) h

/-- The squarefree core of a smooth product is supported on S_r. -/
theorem core_support_subset {r D z : ℕ} (hD : D ≠ 0) (hz : z ≠ 0)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r) :
    D.primeFactors ⊆ primeSupport r := by
  intro p hp
  exact hs (Nat.primeFactors_mono (dvd_mul_right D (z^2))
    (mul_ne_zero hD (pow_ne_zero 2 hz)) hp)

/-- Exact relation D E = P_r. -/
theorem core_mul_complementaryProduct {r D : ℕ}
    (hD : Squarefree D) (hs : D.primeFactors ⊆ primeSupport r) :
    D * complementaryProduct (primeSupport r) D = primorial r := by
  have h := Finset.prod_sdiff (f := fun p : ℕ => p) hs
  rw [Nat.prod_primeFactors_of_squarefree hD] at h
  change complementaryProduct (primeSupport r) D * D = primorial r at h
  simpa [mul_comm] using h

/-- Integer form of the branch-quality upper and lower bounds. -/
theorem branchQuality_bounds {r D z : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r) :
    D*z^2 ≤ (D*z)^2 ∧
      (D*z)^2 = D*(D*z^2) ∧
      D*(D*z^2) ≤ min (primorial r*(D*z^2)) ((D*z^2)^2) := by
  have hd : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  have he := core_mul_complementaryProduct hD (core_support_subset hD.ne_zero hz.ne' hs)
  have hdP : D ≤ primorial r := Nat.le_of_dvd (primorial_order_pos r) ⟨_, he.symm⟩
  have hdM : D ≤ D*z^2 := Nat.le_of_dvd (by positivity) (dvd_mul_right D _)
  refine ⟨?_, by ring, le_min ?_ ?_⟩
  · rw [show (D*z)^2 = D*(D*z^2) by ring]
    exact Nat.le_mul_of_pos_left _ hd
  · exact Nat.mul_le_mul_right _ hdP
  · calc
      D*(D*z^2) ≤ (D*z^2)*(D*z^2) := Nat.mul_le_mul_right _ hdM
      _ = (D*z^2)^2 := by ring

/-- The complementary product divides z exactly when all required primes
are supplied. The support hypothesis supplies the reverse containment. -/
theorem fullSupport_iff_complementaryProduct_dvd {r D z : ℕ}
    (hD : D ≠ 0) (hz : z ≠ 0)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r) :
    (D*z^2).primeFactors = primeSupport r ↔
      complementaryProduct (primeSupport r) D ∣ z := by
  constructor
  · intro hf
    unfold complementaryProduct
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_primeSupport.mp (Finset.mem_sdiff.mp hp).1).2.prime
    · intro p hp
      have hpC := Finset.mem_sdiff.mp hp
      have hpM : p ∈ (D*z^2).primeFactors := by rw [hf]; exact hpC.1
      rw [Nat.primeFactors_mul hD (pow_ne_zero 2 hz),
        Nat.primeFactors_pow z (by decide : (2 : ℕ) ≠ 0)] at hpM
      exact Nat.dvd_of_mem_primeFactors ((Finset.mem_union.mp hpM).resolve_left hpC.2)
  · intro he
    apply Finset.Subset.antisymm hs
    intro p hp
    rw [Nat.primeFactors_mul hD (pow_ne_zero 2 hz),
      Nat.primeFactors_pow z (by decide : (2 : ℕ) ≠ 0)]
    by_cases hd : p ∈ D.primeFactors
    · exact Finset.mem_union.mpr (Or.inl hd)
    · have hpC : p ∈ complementaryPrimes (primeSupport r) D :=
        Finset.mem_sdiff.mpr ⟨hp, hd⟩
      have hpE : p ∣ complementaryProduct (primeSupport r) D := by
        unfold complementaryProduct
        exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hpC
      exact Finset.mem_union.mpr (Or.inr ((mem_primeSupport.mp hp).2.mem_primeFactors
        (hpE.trans he) hz))

/-- Full support is equivalent to M = P_r E u^2 for a positive u. -/
theorem fullSupport_iff_branch_factorization {r D z : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r) :
    (D*z^2).primeFactors = primeSupport r ↔
      ∃ u : ℕ, 0 < u ∧ D*z^2 = primorial r *
        complementaryProduct (primeSupport r) D * u^2 := by
  let E := complementaryProduct (primeSupport r) D
  have hDE : D*E = primorial r :=
    core_mul_complementaryProduct hD (core_support_subset hD.ne_zero hz.ne' hs)
  have hd := Nat.pos_of_ne_zero hD.ne_zero
  rw [fullSupport_iff_complementaryProduct_dvd hD.ne_zero hz.ne' hs]
  change E ∣ z ↔ ∃ u : ℕ, 0 < u ∧ D*z^2 = primorial r*E*u^2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · by_contra hn
      have : u = 0 := by omega
      simp [this] at hu
      omega
    · rw [hu, ← hDE]
      ring
  · rintro ⟨u, _, hu⟩
    rw [← hDE] at hu
    have hsq : z^2 = (E*u)^2 := by
      apply Nat.eq_of_mul_eq_mul_left hd
      calc
        D*z^2 = D*E*E*u^2 := hu
        _ = D*(E*u)^2 := by ring
    have heq : z = E*u := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have : z^2 < (E*u)^2 := by gcongr
        omega
      · have : (E*u)^2 < z^2 := by gcongr
        omega
    exact ⟨u, heq⟩

/-- Exact strengthened floor for any full-support smooth integer. -/
theorem fullSupport_branch_floor {r D z : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hf : (D*z^2).primeFactors = primeSupport r) :
    primorial r * (primorial r / D) ≤ D*z^2 := by
  have hs := hf.le
  obtain ⟨u, hu, he⟩ := (fullSupport_iff_branch_factorization hD hz hs).mp hf
  rw [← complementaryProduct_eq_primorial_div hD (core_support_subset hD.ne_zero hz.ne' hs), he]
  exact Nat.le_mul_of_pos_right _ (pow_pos hu _)

/-- Named branch ceiling, with the product and squarefree core explicit. -/
def branchCeiling (r M D : ℕ) : Prop := D*M < primorial r ^ 2

/-- Equivalent coefficient condition, without division rounding. -/
theorem branchCeiling_iff_coefficient_lt {r D z : ℕ}
    (hD : Squarefree D) (hs : D.primeFactors ⊆ primeSupport r) :
    branchCeiling r (D*z^2) D ↔ z < primorial r / D := by
  have hDE := core_mul_complementaryProduct hD hs
  have hd := Nat.pos_of_ne_zero hD.ne_zero
  rw [← complementaryProduct_eq_primorial_div hD hs]
  unfold branchCeiling
  rw [← hDE, show D*(D*z^2) = (D*z)^2 by ring]
  constructor
  · intro h
    by_contra! hn
    have hmul := Nat.mul_le_mul_left D hn
    have hsq : (D*complementaryProduct (primeSupport r) D)^2 ≤ (D*z)^2 := by gcongr
    omega
  · intro h
    have hmul := Nat.mul_lt_mul_of_pos_left h hd
    gcongr

/-- The strong ceiling implies the branch ceiling. -/
theorem branchCeiling_of_strongCeiling {r D z : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r)
    (h : D*z^2 < primorial r) : branchCeiling r (D*z^2) D := by
  have he := core_mul_complementaryProduct hD (core_support_subset hD.ne_zero hz.ne' hs)
  have hd : D ≤ primorial r := Nat.le_of_dvd (primorial_order_pos r) ⟨_, he.symm⟩
  unfold branchCeiling
  calc
    D*(D*z^2) ≤ primorial r*(D*z^2) := Nat.mul_le_mul_right _ hd
    _ < primorial r*primorial r := Nat.mul_lt_mul_of_pos_left h (primorial_order_pos r)
    _ = primorial r^2 := by ring

/-- The branch ceiling excludes full support. -/
theorem not_fullSupport_of_branchCeiling {r D z : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hs : (D*z^2).primeFactors ⊆ primeSupport r)
    (h : branchCeiling r (D*z^2) D) :
    (D*z^2).primeFactors ≠ primeSupport r := by
  intro hf
  have hDs := core_support_subset hD.ne_zero hz.ne' hs
  have hlt := (branchCeiling_iff_coefficient_lt hD hDs).mp h
  have hdvd := (fullSupport_iff_complementaryProduct_dvd hD.ne_zero hz.ne' hs).mp hf
  rw [← complementaryProduct_eq_primorial_div hD hDs] at hlt
  exact (not_lt_of_ge (Nat.le_of_dvd hz hdvd)) hlt

/-- The least smoothness order, not the number of distinct factors. -/
def exactSmoothOrder (r m : ℕ) : Prop :=
  m ∈ smoothPairs r ∧ ∀ s : ℕ, s < r → m ∉ smoothPairs s

theorem primeComplete_exactSmoothOrder {r m : ℕ} (h : primeComplete r m) :
    exactSmoothOrder r m := by
  refine ⟨h.1, ?_⟩
  intro s hsr hs
  have hsub : primeSupport r ⊆ primeSupport s := by
    intro p hp
    exact (smoothPairs_iff.mp hs) p (mem_primeSupport.mp hp).2 (h.2 p hp)
  have hc := Finset.card_le_card hsub
  rw [primeSupport_card, primeSupport_card] at hc
  omega

/-- Uniform strong ceiling at a fixed order controls all lower orders too. -/
def strongCeilingAt (r : ℕ) : Prop :=
  ∀ m ∈ smoothPairs r, m*(m+1) < primorial r

theorem wallAt_of_strongCeilingAt {r : ℕ} (hr : 0 < r)
    (h : strongCeilingAt r) : wallAt r := by
  have hb := A002072_is_smooth hr
  have ha := A118478_is_admissible r
  have hfloor : primorial r ≤ A118478 r*(A118478 r+1) :=
    Nat.le_of_dvd (Nat.mul_pos ha.1 (Nat.succ_pos _)) ha.2
  have hceil := h _ hb
  unfold wallAt
  by_contra! hn
  have hmono : A118478 r*(A118478 r+1) ≤ A002072 r*(A002072 r+1) := by gcongr
  exact (not_lt_of_ge (hfloor.trans hmono)) hceil

/-- Branch ceiling at exact smoothness orders from the parameter R onward. -/
def BranchCeilingFrom (R : ℕ) : Prop :=
  ∀ r m D z : ℕ, R ≤ r → exactSmoothOrder r m →
    Squarefree D → 0 < z → m*(m+1) = D*z^2 → branchCeiling r (D*z^2) D

def BranchCeilingConjecture : Prop := ∃ R : ℕ, BranchCeilingFrom R

theorem no_primeComplete_of_branchCeilingFrom {R r m : ℕ}
    (h : BranchCeilingFrom R) (hr : R ≤ r) : ¬ primeComplete r m := by
  intro hp
  have hm := smoothPairs_pos hp.1
  obtain ⟨D, z, _, hz, he, hD⟩ := Nat.sq_mul_squarefree_of_pos
    (Nat.mul_pos hm (Nat.succ_pos _))
  have hM : m*(m+1) = D*z^2 := by simpa [mul_comm] using he.symm
  have hf : (D*z^2).primeFactors = primeSupport r := by
    ext p
    constructor
    · intro hp'
      have hd := Nat.dvd_of_mem_primeFactors hp'
      rw [← hM] at hd
      exact (smoothPairs_iff.mp hp.1) p (Nat.prime_of_mem_primeFactors hp') hd
    · intro hp'
      have hd := hp.2 p hp'
      rw [hM] at hd
      exact (mem_primeSupport.mp hp').2.mem_primeFactors hd
        (mul_ne_zero hD.ne_zero (pow_ne_zero 2 hz.ne'))
  exact not_fullSupport_of_branchCeiling hD hz hf.le
    (h r m D z hr (primeComplete_exactSmoothOrder hp) hD hz hM) hf

namespace OEIS

/-- Either eventual exclusion route suffices: this theorem is the branch arm. -/
theorem A141399_finite_of_eventualBranchCeiling (h : BranchCeilingConjecture) :
    A141399.Finite := by
  obtain ⟨R, hR⟩ := h
  apply (smoothPairs_finite R).subset
  intro m hm
  obtain ⟨r, _, hp⟩ := (pairPrimeComplete_iff_exists_order m).mp hm.2
  have hr : r ≤ R := by
    by_contra! hn
    exact no_primeComplete_of_branchCeilingFrom hR (by omega : R ≤ r) hp
  exact smoothPairs_mono_order hr hp.1

end OEIS
end PrimeComplete
