import PrimeComplete.Certificates.Generated.Through13.All
import PrimeComplete.Track0.Catalogue
import PrimeComplete.OEIS.A141399Basic

/-!
# OEIS A141399: conditional completeness under the Wall

The sole mathematical hypothesis is A118478(r) > A002072(r) for all
r > 13. The finite-order certificate is regenerated from the pinned
production LC Solver v7 archive and checked by Lean, not assumed.
See PER_ORDER_CERTIFICATES.md for reproducibility and computational trust.
-/

namespace PrimeComplete.OEIS

/-- The production certificate discharges the entire finite-order obligation. -/
theorem A141399_terminal_bound (wall : wallConjecture) :
    Brocard.TerminalPairBound :=
  terminalPairBound_of_wall wall
    PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved

theorem A141399_classification (wall : wallConjecture) {m : ℕ}
    (hm : 0 < m) :
    Brocard.PairPrimeComplete m ↔ m ∈ Track0.pairStarts :=
  Track0.pair_classification (A141399_terminal_bound wall)
    Track0.finite_pair_catalogue hm

/-- Historical computational closure under the Wall. This route uses native
computation (including the finite catalogue). For kernel-only production
classification and conditional closure see A141399_order_le_13_eq_catalogue
and A141399_kernel_closure_of_wall in PrimeComplete.OEIS.A141399Kernel. -/
theorem A141399_eq_catalogue (wall : wallConjecture) :
    A141399 = (Track0.pairStarts : Set ℕ) := by
  ext m
  change (0 < m ∧ Brocard.PairPrimeComplete m) ↔ m ∈ Track0.pairStarts
  constructor
  · rintro ⟨hm, hp⟩
    exact (A141399_classification wall hm).mp hp
  · intro hm
    have hp : 0 < m :=
      (show ∀ k ∈ Track0.pairStarts, 0 < k by decide) m hm
    exact ⟨hp, (A141399_classification wall hp).mpr hm⟩

/-- Cardinality of the entire solution set, conditional on the Wall. -/
theorem A141399_card (wall : wallConjecture) : A141399.ncard = 28 := by
  rw [A141399_eq_catalogue wall]
  have hc : Track0.pairStarts.card = 28 := by decide
  simpa using hc

/-- The greatest term, conditional on the Wall. -/
theorem A141399_greatest (wall : wallConjecture) :
    IsGreatest A141399 633555 := by
  rw [A141399_eq_catalogue wall]
  refine ⟨?_, ?_⟩
  · change 633555 ∈ Track0.pairStarts
    decide
  · intro m hm
    change m ∈ Track0.pairStarts at hm
    exact (show ∀ k ∈ Track0.pairStarts, k ≤ 633555 by decide) m hm

/-- Headline theorem with the OEIS inequality written explicitly. -/
theorem A141399_closure_of_wall
    (wall : ∀ r : ℕ, 13 < r → A002072 r < A118478 r) :
    A141399 = (Track0.pairStarts : Set ℕ) ∧
    A141399.ncard = 28 ∧ IsGreatest A141399 633555 :=
  ⟨A141399_eq_catalogue wall, A141399_card wall, A141399_greatest wall⟩

end PrimeComplete.OEIS
