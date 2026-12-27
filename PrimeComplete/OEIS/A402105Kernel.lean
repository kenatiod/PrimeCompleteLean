import PrimeComplete.OEIS.A141399Kernel
import PrimeComplete.OEIS.A402105

/-!
# Kernel corollary: the A402105 conjecture implies that 633555 is the last term

This file plugs the kernel-checked certificates for orders 1–13 into
`A141399_eq_catalogue_of_A402105`. The two remaining premises are explicit:
the conjecture `A402105 n > n` for `n ≥ 30`, and the finite `NoLowPrimeComplete`.
-/

namespace PrimeComplete.OEIS
open Track0.KernelSieve

theorem A141399_greatest_of_A402105
    (hA : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (hlow : NoLowPrimeComplete) :
    IsGreatest A141399 633555 := by
  rw [A141399_eq_catalogue_of_A402105
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange hA hlow]
  refine ⟨?_, ?_⟩
  · change 633555 ∈ knownStarts.toFinset
    decide +kernel
  · intro m hm
    change m ∈ knownStarts.toFinset at hm
    exact (knownStarts_valid m (List.mem_toFinset.mp hm)).2

theorem A141399_card_of_A402105
    (hA : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (hlow : NoLowPrimeComplete) :
    A141399.ncard = 28 := by
  rw [A141399_eq_catalogue_of_A402105
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange hA hlow]
  exact knownStarts_ncard

end PrimeComplete.OEIS
