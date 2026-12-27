import PrimeComplete.OEIS.A141399Kernel
import PrimeComplete.Track1.R13ClosureCore
import PrimeComplete.A118478Certificate.Block35Assembly
import PrimeComplete.A118478Certificate.Block39Assembly
import PrimeComplete.A118478Certificate.Block45Assembly
import PrimeComplete.A118478Certificate.Block51Assembly

/-! Complete conditional closure. This module is intentionally outside
the ordinary root import: it requires the generated small-order
certificates and all four distributed CRT assemblies.

The only mathematical hypothesis is the explicit effective x1z envelope
for positive starts whose greatest prime factor exceeds the 13th prime. -/
namespace PrimeComplete.OEIS
open Track0.KernelSieve
open A118478Certificate.ThresholdTree

/-- The cutoff-41 conditional catalogue theorem. All finite arithmetic
and analytic separation obligations are supplied by proved declarations. -/
theorem A141399_kernel_closure_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_exclusion
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange
    (R13.exclude_above13 hX block35_indexed block39_indexed
      block45_indexed block51_indexed)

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

end PrimeComplete.OEIS
