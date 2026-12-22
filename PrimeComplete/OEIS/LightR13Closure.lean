import PrimeComplete.OEIS.A141399Kernel
import PrimeComplete.Mitm.LightAbove13
import PrimeComplete.Track0.R13FactorialConsequences

/-! Conditional catalogue and Surányi via the nine lightweight bounds.
The original proof names remain available in the separate legacy assembly. -/
namespace PrimeComplete.OEIS.Light
open Track0.KernelSieve

/-- The cutoff-41 conditional catalogue theorem. All finite arithmetic
and analytic separation obligations are supplied by proved declarations. -/
theorem A141399_kernel_closure_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_exclusion
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange
    (PrimeComplete.Mitm.Light.above13 hX)

theorem A141399_kernel_card_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    A141399.ncard = 28 := by
  rw [A141399_kernel_closure_of_R13 hX]
  exact knownStarts_ncard

theorem A141399_kernel_greatest_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    IsGreatest A141399 633555 := by
  rw [A141399_kernel_closure_of_R13 hX]
  refine ⟨?_,?_⟩
  · change 633555 ∈ knownStarts.toFinset
    decide +kernel
  · intro m hm
    change m ∈ knownStarts.toFinset at hm
    exact (knownStarts_valid m (List.mem_toFinset.mp hm)).2


theorem suranyi_kernel_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c) :
    a.factorial * b.factorial = c.factorial ↔ a = 6 ∧ b = 7 ∧ c = 10 :=
  Track0.suranyi_of_R13_and_kernel_catalogue_iff hX
    (A141399_kernel_closure_of_R13 hX) ha hab hbc

end PrimeComplete.OEIS.Light
