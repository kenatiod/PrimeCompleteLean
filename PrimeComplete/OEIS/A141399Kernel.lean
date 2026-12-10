import PrimeComplete.OEIS.A141399Assembly
import PrimeComplete.Certificates.Generated.Through13.All
import PrimeComplete.Track0.SieveGenerated.All

/-! Kernel-only conclusions. Regenerate both certificate families first.
The Wall remains an explicit hypothesis only in conditional theorems. -/

namespace PrimeComplete.OEIS
open Track0.KernelSieve

theorem A141399_indexed_order_le_13_eq_catalogue :
    {m : ℕ | ∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m} =
      (knownStarts.toFinset : Set ℕ) :=
  order_le_13_eq_catalogue_of_certificates
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange

theorem A141399_order_le_13_eq_catalogue :
    {m : ℕ | m ∈ A141399 ∧ (m*(m+1)).primeFactors.card ≤ 13} =
      (knownStarts.toFinset : Set ℕ) :=
  A141399_order_le_13_of_certificates
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange

theorem A141399_order_le_13_card :
    {m : ℕ | m ∈ A141399 ∧ (m*(m+1)).primeFactors.card ≤ 13}.ncard = 28 := by
  rw [A141399_order_le_13_eq_catalogue]
  simpa using knownStarts_card

theorem A141399_wall_excludes_order {r m : ℕ}
    (wall : A002072 r < A118478 r) : ¬ primeComplete r m :=
  wallAt_excludes_primeComplete wall

theorem A141399_kernel_terminal_bound (wall : wallConjecture) :
    Brocard.TerminalPairBound :=
  terminalPairBound_of_wall wall
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved

theorem A141399_kernel_closure_of_wall
    (wall : ∀ r : ℕ, 13 < r → A002072 r < A118478 r) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_certificates
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved
    Track0.KernelSieve.Generated.fullRange wall

theorem A141399_kernel_card_of_wall
    (wall : ∀ r : ℕ, 13 < r → A002072 r < A118478 r) :
    A141399.ncard = 28 := by
  rw [A141399_kernel_closure_of_wall wall]
  simpa using knownStarts_card

theorem A141399_kernel_greatest_of_wall
    (wall : ∀ r : ℕ, 13 < r → A002072 r < A118478 r) :
    IsGreatest A141399 633555 := by
  rw [A141399_kernel_closure_of_wall wall]
  refine ⟨?_,?_⟩
  · change 633555 ∈ knownStarts.toFinset
    decide +kernel
  · intro m hm
    change m ∈ knownStarts.toFinset at hm
    exact (knownStarts_valid m (List.mem_toFinset.mp hm)).2
end PrimeComplete.OEIS
