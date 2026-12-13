import PrimeComplete.Track1.DirectExclusion

/-! Monotonicity of the CRT floor permits one certified lower bound
to cover a whole interval of orders. No effective hypothesis is used
in the separation lemmas. -/

namespace PrimeComplete

theorem primeSupport_subset_of_le {s r : ℕ} (h : s ≤ r) :
    primeSupport s ⊆ primeSupport r := by
  intro p hp
  rw [mem_primeSupport] at hp ⊢
  exact ⟨hp.1.trans_le
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h), hp.2⟩

theorem A118478_mono : Monotone A118478 := by
  intro s r hsr
  apply A118478_le_of_admissible
  have ha := A118478_is_admissible r
  refine ⟨ha.1, ?_⟩
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (mem_primeSupport.mp hp).2.prime
  · intro p hp
    have hpr := primeSupport_subset_of_le hsr hp
    have hd : p ∣ primorial r := by
      unfold primorial
      exact Finset.dvd_prod_of_mem _ hpr
    exact hd.trans ha.2

/-- A lower bound at the left endpoint and an envelope test at
the right endpoint certify every order in the closed interval. -/
theorem separation_of_A118478_block {κ C B : ℝ} {s r e L : ℕ}
    (hκ : 0 < κ) (hC : 0 ≤ C)
    (hsr : s ≤ r) (hre : r ≤ e)
    (hL : 0 < L) (hbound : L ≤ A118478 s)
    (hbox : C * (orderPrime e : ℝ) ^ (1 / κ) + B < Real.log (L : ℝ)) :
    C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  have hu := effectiveX1Z_envelope_mono (B := B) hκ hC
    (orderPrime r : ℝ) (orderPrime e : ℝ) (by positivity)
    (by exact_mod_cast orderPrime_mono hre)
  exact separation_of_A118478_lower_bound hL
    (hbound.trans (A118478_mono hsr)) (hu.trans_lt hbox)

/-- The block-cover premise can be supplied by a finite list of
certified intervals, with its coverage proved separately. -/
theorem separation_of_block_cover {κ C B : ℝ} {R S : ℕ}
    (hκ : 0 < κ) (hC : 0 ≤ C)
    (blocks : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ b ∈ blocks, 0 < b.2.2 ∧ b.2.2 ≤ A118478 b.1 ∧
      C * (orderPrime b.2.1 : ℝ) ^ (1 / κ) + B < Real.log (b.2.2 : ℝ))
    (hcover : ∀ r : ℕ, R < r → r ≤ S →
      ∃ b ∈ blocks, b.1 ≤ r ∧ r ≤ b.2.1) :
    ∀ r : ℕ, R < r → r ≤ S →
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  intro r hr hS
  obtain ⟨b,hb,hs,he⟩ := hcover r hr hS
  obtain ⟨hpos,hbound,hbox⟩ := hvalid b hb
  exact separation_of_A118478_block hκ hC hs he hpos hbound hbox

namespace OEIS
open Track0.KernelSieve

/-- Replace the per-order lower-bound premises by a finite block cover.
All numerical and direct-exclusion premises remain explicit. -/
theorem A141399_eq_catalogue_of_tail_block_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (R S T : ℕ) (hR : 0 < R)
    (hX : TailEffectiveX1Z R κ C B)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → OrderExcluded r)
    (blocks : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ b ∈ blocks, 0 < b.2.2 ∧ b.2.2 ≤ A118478 b.1 ∧
      C * (orderPrime b.2.1 : ℝ) ^ (1 / κ) + B < Real.log (b.2.2 : ℝ))
    (hcover : ∀ r : ℕ, R < r → r ≤ S →
      ∃ b ∈ blocks, b.1 ≤ r ∧ r ≤ b.2.1)
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) := by
  apply A141399_eq_catalogue_of_tail_regions hκ hC R S T A118478 hR hX hprefix
  · intro r hr hs
    exact ⟨(A118478_is_admissible r).1, le_rfl,
      separation_of_block_cover (by linarith : 0 < κ) hC blocks hvalid hcover r hr hs⟩
  · exact hexact
  · exact hq
  · exact hqT
  · exact htest
  · exact small
  · exact catalogue

end OEIS
end PrimeComplete
