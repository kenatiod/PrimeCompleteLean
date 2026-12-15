import PrimeComplete.A118478Certificate.ThresholdWitness
import PrimeComplete.Track1.ExactThreshold

/-! R=17 production route. The existing block closure still uses 19 as
its internal boundary. Orders 18 and 19 are discharged under the explicit
R=17 hypothesis, which is then restricted to the smaller tail domain. -/
namespace PrimeComplete

theorem TailEffectiveX1Z.mono_cutoff {R S : ℕ} {κ C B : ℝ}
    (hRS : R ≤ S) (hX : TailEffectiveX1Z R κ C B) :
    TailEffectiveX1Z S κ C B := by
  intro m hm hg
  exact hX m hm ((orderPrime_mono hRS).trans_lt hg)

theorem orderExcluded_of_tail_bounded {R r K : ℕ} {κ C B : ℝ}
    (hX : TailEffectiveX1Z R κ C B) (hR : 0 < R) (hr : R < r)
    (hK : 0 < K)
    (hbound : ∀ m : ℕ, primeComplete r m → K < m)
    (hbox : C * (orderPrime r : ℝ) ^ (1 / κ) + B <
      Real.log (K : ℝ)) : OrderExcluded r := by
  intro m hm
  have hg := primeComplete_gpf_eq_orderPrime hm
  have hlt : orderPrime R < orderPrime r := by
    unfold orderPrime
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  have hu := hX m (smoothPairs_pos hm.1) (by rw [hg]; exact hlt)
  rw [hg] at hu
  have hl := Real.log_le_log (show 0 < (K : ℝ) by exact_mod_cast hK)
    (show (K : ℝ) ≤ (m : ℝ) by exact_mod_cast (hbound m hm).le)
  linarith

namespace R17
open ExactThreshold
open A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order18_threshold :
    (67 : ℝ) / 20 * (orderPrime 18 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 57 : ℕ) : ℝ) := by
  have hp : orderPrime 18 = 61 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 61 57 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order19_threshold :
    (67 : ℝ) / 20 * (orderPrime 19 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 61 : ℕ) : ℝ) := by
  have hp : orderPrime 19 = 67 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 67 61 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

theorem exclude18 (hX : TailEffectiveX1Z 17 (3/2) (67/20) (-27/2)) :
    OrderExcluded 18 := by
  apply orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^57) (by positivity)
  · intro m hm
    exact order18_exclusion.trans_le (primeComplete_squeeze hm).1
  · exact order18_threshold

theorem exclude19 (hX : TailEffectiveX1Z 17 (3/2) (67/20) (-27/2)) :
    OrderExcluded 19 := by
  exact orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^61) (by positivity) order19_witness_exclusion order19_threshold

end R17

namespace OEIS
open Track0.KernelSieve

/-- Conditional closure interface for the R=17 production route.
The Pell prefix, later blocks and analytic numerical premises remain
explicit; this theorem does not assert that they have been certified. -/
theorem A141399_eq_catalogue_of_R17_block_regions {q : ℝ}
    (S T : ℕ)
    (hX : TailEffectiveX1Z 17 (3/2) (67/20) (-27/2))
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ 17 → OrderExcluded r)
    (blocks : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ b ∈ blocks, 0 < b.2.2 ∧ b.2.2 ≤ A118478 b.1 ∧
      (67/20 : ℝ) * (orderPrime b.2.1 : ℝ) ^ (1 / (3/2 : ℝ)) +
        (-27/2 : ℝ) < Real.log (b.2.2 : ℝ))
    (hcover : ∀ r : ℕ, 19 < r → r ≤ S →
      ∃ b ∈ blocks, b.1 ≤ r ∧ r ≤ b.2.1)
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
        (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail (3/2) (67/20) (-27/2) q <
      (Real.log 2 - mathlibThetaError q) / 2)
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) := by
  have hprefix19 : ∀ r : ℕ, 13 < r → r ≤ 19 → OrderExcluded r := by
    intro r hr h19
    by_cases h17 : r ≤ 17
    · exact hprefix r hr h17
    · have h : r = 18 ∨ r = 19 := by omega
      rcases h with rfl | rfl
      · exact R17.exclude18 hX
      · exact R17.exclude19 hX
  exact A141399_eq_catalogue_of_tail_block_regions
    (κ := 3/2) (C := 67/20) (B := -27/2) (q := q)
    (by norm_num) (by norm_num) 19 S T (by decide)
    (TailEffectiveX1Z.mono_cutoff (by decide : 17 ≤ 19) hX)
    hprefix19 blocks hvalid hcover hexact hq hqT htest small catalogue

end OEIS
end PrimeComplete
