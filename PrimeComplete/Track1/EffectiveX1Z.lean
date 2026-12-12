import PrimeComplete.Track1.EventualWall
import PrimeComplete.OEIS.A141399Assembly

/-!
# Effective x1z and a finite-order closure criterion

The constants are explicit hypotheses, not established estimates.
The envelope applies to all positive starts, not only prime-complete ones.
This proves the Wall on orders where the envelope separates the extrema.
-/

namespace PrimeComplete

/-- Largest prime in the order-r support, for positive r.
Mathlib's prime indexing begins at zero. -/
noncomputable def orderPrime (r : ℕ) : ℕ := Nat.nth Nat.Prime (r - 1)

/-- The GPF of any positive smooth pair is at most the actual r-th prime,
rather than the weaker integer cutoff below the next prime. -/
theorem smooth_gpf_le_orderPrime {r m : ℕ} (hm : m ∈ smoothPairs r) :
    _root_.Track1.greatestPrimeFactor (m*(m+1)) ≤ orderPrime r := by
  have hmpos := smoothPairs_pos hm
  have hprod : 1 < m*(m+1) := by nlinarith
  let p := _root_.Track1.greatestPrimeFactor (m*(m+1))
  have hp : p.Prime := _root_.Track1.greatestPrimeFactor_prime hprod
  have hs := (smoothPairs_iff.mp hm) p hp
    (_root_.Track1.greatestPrimeFactor_dvd (n := m*(m+1)))
  have hlt : p < Nat.nth Nat.Prime r := (mem_primeSupport.mp hs).1
  have he : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime p < r := by
    by_contra hn
    have hh : Nat.nth Nat.Prime r ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
      hmono.monotone (show r ≤ Nat.count Nat.Prime p by omega)
    exact (not_le_of_gt hlt) (hh.trans (le_of_eq he))
  unfold orderPrime
  change p ≤ Nat.nth Nat.Prime (r - 1)
  calc
    p = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := he.symm
    _ ≤ Nat.nth Nat.Prime (r - 1) := hmono.monotone (by omega)

/-- Effective upper envelope for log of every positive consecutive start. -/
def EffectiveEnvelope (F : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    Real.log (m : ℝ) ≤ F (_root_.Track1.greatestPrimeFactor (m*(m+1)) : ℝ)

/-- Explicit x1z constants. Positivity of kappa and nonnegativity of C
are hypotheses of the results using monotonicity, not hidden axioms. -/
def EffectiveX1Z (κ C B : ℝ) : Prop :=
  EffectiveEnvelope (fun p => C * p ^ (1 / κ) + B)

theorem log_A002072_le_envelope {F : ℝ → ℝ} (hF : EffectiveEnvelope F)
    (hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → F x ≤ F y)
    {r : ℕ} (hr : 0 < r) :
    Real.log (A002072 r : ℝ) ≤ F (orderPrime r : ℝ) := by
  have hs := A002072_is_smooth hr
  have hg := smooth_gpf_le_orderPrime hs
  exact (hF _ (smoothPairs_pos hs)).trans
    (hmono _ _ (by positivity) (by exact_mod_cast hg))

theorem wallAt_of_effectiveEnvelope {F : ℝ → ℝ} (hF : EffectiveEnvelope F)
    (hmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → F x ≤ F y)
    {r : ℕ} (hr : 0 < r)
    (hbox : F (orderPrime r : ℝ) < Real.log (A118478 r : ℝ)) :
    wallAt r := by
  have hu := log_A002072_le_envelope hF hmono hr
  unfold wallAt
  by_contra hn
  have ha : 0 < A118478 r := (A118478_is_admissible r).1
  have hl := Real.log_le_log
    (show 0 < (A118478 r : ℝ) by exact_mod_cast ha)
    (show (A118478 r : ℝ) ≤ (A002072 r : ℝ) by exact_mod_cast (show A118478 r ≤ A002072 r by omega))
  linarith

theorem effectiveX1Z_envelope_mono {κ C B : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    C * x ^ (1 / κ) + B ≤ C * y ^ (1 / κ) + B := by
  have hexp : 0 ≤ (1 / κ : ℝ) := by positivity
  have hp : x ^ (1 / κ) ≤ y ^ (1 / κ) := Real.rpow_le_rpow hx hxy hexp
  have hm := mul_le_mul_of_nonneg_left hp hC
  linarith

theorem wallAt_of_effectiveX1Z {κ C B : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hX : EffectiveX1Z κ C B) {r : ℕ} (hr : 0 < r)
    (hbox : C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ)) :
    wallAt r :=
  wallAt_of_effectiveEnvelope hX (effectiveX1Z_envelope_mono hκ hC) hr hbox

/-- A sufficient tail test using only the primorial lower bound.
The log 2 correction accounts for log(m+1) in the existing Chebyshev lemma. -/
theorem separation_of_theta {κ C B : ℝ} {r : ℕ}
    (htail : 2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
      Chebyshev.theta (orderCeiling r : ℝ)) :
    C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  have ha := (A118478_is_admissible r).1
  have ha1 : 1 ≤ (A118478 r : ℝ) := by exact_mod_cast (show 1 ≤ A118478 r by omega)
  have hap : 0 < (A118478 r : ℝ) := by positivity
  have hl : Real.log ((A118478 r : ℝ)+1) ≤ Real.log 2 + Real.log (A118478 r : ℝ) := by
    calc
      Real.log ((A118478 r : ℝ)+1) ≤ Real.log (2*(A118478 r : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) hap.ne'
  have ht := theta_orderCeiling_le_log_A118478 r
  linarith

theorem wallAt_of_effectiveX1Z_theta {κ C B : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hX : EffectiveX1Z κ C B) {r : ℕ} (hr : 0 < r)
    (htail : 2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
      Chebyshev.theta (orderCeiling r : ℝ)) :
    wallAt r := by
  exact wallAt_of_effectiveX1Z hκ hC hX hr (separation_of_theta htail)

/-- Split the global Wall obligation into a finite verified prefix and
a quantitative tail. No numerical data are asserted by this theorem. -/
theorem wall_of_effectiveX1Z {κ C B : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hX : EffectiveX1Z κ C B) (R : ℕ)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → wallAt r)
    (hbox : ∀ r : ℕ, R < r →
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ)) :
    wallConjecture := by
  intro r hr
  by_cases h : r ≤ R
  · exact hprefix r hr h
  · exact wallAt_of_effectiveX1Z hκ hC hX (by omega) (hbox r (by omega))

namespace OEIS
open Track0.KernelSieve

/-- Conditional exact closure, using the already verified certificate interface.
The finite certificate inputs are explicit here so the module is symbolic. -/
theorem A141399_eq_catalogue_of_effectiveX1Z {κ C B : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B) (R : ℕ)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → wallAt r)
    (hbox : ∀ r : ℕ, R < r →
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ))
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_certificates small catalogue
    (wall_of_effectiveX1Z hκ hC hX R hprefix hbox)

end OEIS
end PrimeComplete
