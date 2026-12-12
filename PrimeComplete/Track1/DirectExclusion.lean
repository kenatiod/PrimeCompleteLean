import PrimeComplete.Track1.MonotoneTail

/-! Direct exclusion is weaker than the Wall and suffices for catalogue closure.
A tail envelope is applied only to prime-complete pairs above the prefix;
we do not assert the Wall from a tail envelope on arbitrary smooth pairs. -/

namespace PrimeComplete

def OrderExcluded (r : ℕ) : Prop := ∀ m : ℕ, ¬ primeComplete r m

theorem orderExcluded_of_wall {r : ℕ} (h : wallAt r) : OrderExcluded r :=
  fun _ => wallAt_excludes_primeComplete h

theorem primeComplete_gpf_eq_orderPrime {r m : ℕ} (h : primeComplete r m) :
    _root_.Track1.greatestPrimeFactor (m*(m+1)) = orderPrime r := by
  have hr := primeComplete_order_pos h
  have hp : (orderPrime r).Prime := Nat.prime_nth_prime _
  have hs : orderPrime r ∈ primeSupport r := by
    apply mem_primeSupport.mpr
    exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show r-1 < r by omega), hp⟩
  have hd := (primeComplete_iff_support.mp h _ hp).mpr hs
  have hm := smoothPairs_pos h.1
  have hn : m*(m+1) ≠ 0 := by positivity
  apply le_antisymm (smooth_gpf_le_orderPrime h.1)
  exact _root_.Track1.le_greatestPrimeFactor hn hp hd

/-- The hypothesis is global over positive starts above the GPF cutoff,
not merely over prime-complete starts. -/
def TailEffectiveX1Z (R : ℕ) (κ C B : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    orderPrime R < _root_.Track1.greatestPrimeFactor (m*(m+1)) →
    Real.log (m : ℝ) ≤
      C * (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ) ^ (1 / κ) + B

theorem tailEffectiveX1Z_of_global {R : ℕ} {κ C B : ℝ}
    (h : EffectiveX1Z κ C B) : TailEffectiveX1Z R κ C B :=
  fun m hm _ => h m hm

theorem orderExcluded_of_tail_separation {R r : ℕ} {κ C B : ℝ}
    (hX : TailEffectiveX1Z R κ C B) (hR : 0 < R) (hr : R < r)
    (hbox : C * (orderPrime r : ℝ) ^ (1 / κ) + B <
      Real.log (A118478 r : ℝ)) : OrderExcluded r := by
  intro m hm
  have hg := primeComplete_gpf_eq_orderPrime hm
  have hlt : orderPrime R < orderPrime r := by
    unfold orderPrime
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  have hu := hX m (smoothPairs_pos hm.1) (by rw [hg]; exact hlt)
  rw [hg] at hu
  have ha := (A118478_is_admissible r).1
  have hl := Real.log_le_log (show 0 < (A118478 r : ℝ) by exact_mod_cast ha)
    (show (A118478 r : ℝ) ≤ (m : ℝ) by exact_mod_cast (primeComplete_squeeze hm).1)
  linarith

theorem effectiveX1Z_necessary_parameter_bound {κ C B : ℝ}
    (hX : EffectiveX1Z κ C B) {m : ℕ} (hm : 0 < m) :
    Real.log (m : ℝ) -
      C * (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ) ^ (1 / κ) ≤ B := by
  have h := hX m hm
  dsimp at h
  linarith

theorem not_effectiveX1Z_of_counterexample {κ C B : ℝ}
    {m : ℕ} (hm : 0 < m)
    (hbad : C * (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ) ^ (1 / κ) + B <
      Real.log (m : ℝ)) : ¬ EffectiveX1Z κ C B := by
  intro hX
  have h := effectiveX1Z_necessary_parameter_bound hX hm
  linarith

/-- Tail consistency screening uses only pairs above the cutoff. -/
theorem tailEffectiveX1Z_necessary_parameter_bound {R : ℕ} {κ C B : ℝ}
    (hX : TailEffectiveX1Z R κ C B) {m : ℕ} (hm : 0 < m)
    (hg : orderPrime R < _root_.Track1.greatestPrimeFactor (m*(m+1))) :
    Real.log (m : ℝ) -
      C * (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ) ^ (1 / κ) ≤ B := by
  have h := hX m hm hg
  linarith

theorem not_tailEffectiveX1Z_of_counterexample {R : ℕ} {κ C B : ℝ}
    {m : ℕ} (hm : 0 < m)
    (hg : orderPrime R < _root_.Track1.greatestPrimeFactor (m*(m+1)))
    (hbad : C * (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ) ^ (1 / κ) + B <
      Real.log (m : ℝ)) : ¬ TailEffectiveX1Z R κ C B := by
  intro hX
  have h := tailEffectiveX1Z_necessary_parameter_bound hX hm hg
  linarith

namespace OEIS
open Track0.KernelSieve

theorem A141399_eq_catalogue_of_exclusion
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556)
    (hex : ∀ r : ℕ, 13 < r → OrderExcluded r) :
    A141399 = (knownStarts.toFinset : Set ℕ) := by
  rw [← order_le_13_eq_catalogue_of_certificates small catalogue]
  ext m
  change (0 < m ∧ Brocard.PairPrimeComplete m) ↔
    ∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m
  constructor
  · rintro ⟨_,hp⟩
    obtain ⟨r,hr,h⟩ := (pairPrimeComplete_iff_exists_order m).mp hp
    have h13 : r ≤ 13 := by
      by_contra hn
      exact hex r (by omega) m h
    exact ⟨r,hr,h13,h⟩
  · rintro ⟨r,hr,_,h⟩
    exact ⟨smoothPairs_pos h.1,
      (pairPrimeComplete_iff_exists_order m).mpr ⟨r,hr,h⟩⟩

/-- Mixed prefix and analytic tail, with no Wall premise in the finite prefix. -/
theorem A141399_eq_catalogue_of_effectiveX1Z_exclusion_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    (R S T : ℕ) (L : ℕ → ℕ) (hT : 0 < T)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → OrderExcluded r)
    (hlower : ∀ r : ℕ, R < r → r ≤ S →
      0 < L r ∧ L r ≤ A118478 r ∧
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L r : ℝ))
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) := by
  apply A141399_eq_catalogue_of_exclusion small catalogue
  intro r hr
  by_cases hR : r ≤ R
  · exact hprefix r hr hR
  apply orderExcluded_of_wall
  by_cases hS : r ≤ S
  · obtain ⟨hpos,hbound,hbox⟩ := hlower r (by omega) hS
    exact wallAt_of_A118478_lower_bound hκ hC hX (by omega) hpos hbound hbox
  by_cases ht : r < T
  · apply wallAt_of_effectiveX1Z_theta (by linarith : 0 < κ) hC hX (by omega)
    exact (hexact r (by omega) ht).trans_le
      (Chebyshev.theta_mono (by exact_mod_cast orderPrime_le_orderCeiling (r := r) (by omega)))
  · have hle : orderPrime T ≤ orderPrime r := orderPrime_mono (by omega)
    exact wall_tail_of_mathlibTheta hκ hC hX hq htest (by omega)
      (hqT.trans (by exact_mod_cast hle))

theorem A141399_eq_catalogue_of_tail_separation {κ C B : ℝ}
    (R : ℕ) (hR : 0 < R) (hX : TailEffectiveX1Z R κ C B)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → OrderExcluded r)
    (hsep : ∀ r : ℕ, R < r →
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ))
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) := by
  apply A141399_eq_catalogue_of_exclusion small catalogue
  intro r hr
  by_cases h : r ≤ R
  · exact hprefix r hr h
  · exact orderExcluded_of_tail_separation hX hR (by omega) (hsep r (by omega))

/-- Tail-only hypothesis with finite lower-bound and theta regions and
a single Mathlib tail test. No global x1z or Wall premise is required. -/
theorem A141399_eq_catalogue_of_tail_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (R S T : ℕ) (L : ℕ → ℕ) (hR : 0 < R)
    (hX : TailEffectiveX1Z R κ C B)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → OrderExcluded r)
    (hlower : ∀ r : ℕ, R < r → r ≤ S →
      0 < L r ∧ L r ≤ A118478 r ∧
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L r : ℝ))
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_tail_separation R hR hX hprefix
    (separation_of_regions hκ hC R S T L hlower hexact hq hqT htest) small catalogue

end OEIS
end PrimeComplete
