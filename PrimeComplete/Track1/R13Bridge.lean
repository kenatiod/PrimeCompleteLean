import PrimeComplete.A118478Certificate.R13Order14
import PrimeComplete.A118478Certificate.R13Order15
import PrimeComplete.A118478Certificate.R13Order16
import PrimeComplete.A118478Certificate.R13Order17
import PrimeComplete.Track1.R17Bridge

/-! Exact thresholds and the conditional exclusions for the four orders
between the unconditional prefix and the existing R17 route. -/
namespace PrimeComplete.R13
open ExactThreshold
open A118478Certificate.ThresholdTree

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem order14_threshold :
    (67/20 : ℝ) * (orderPrime 14 : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (((2 : ℕ)^40 : ℕ) : ℝ) := by
  have hp : orderPrime 14 = 43 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)
  have h : CubeTest 67 (-135) 43 40 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

theorem exclude14 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    OrderExcluded 14 := by
  exact orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^40) (by positivity) r13Order14_exclusion order14_threshold

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem order15_threshold :
    (67/20 : ℝ) * (orderPrime 15 : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (((2 : ℕ)^44 : ℕ) : ℝ) := by
  have hp : orderPrime 15 = 47 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)
  have h : CubeTest 67 (-135) 47 44 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

theorem exclude15 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    OrderExcluded 15 := by
  exact orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^44) (by positivity) r13Order15_exclusion order15_threshold

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem order16_threshold :
    (67/20 : ℝ) * (orderPrime 16 : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (((2 : ℕ)^49 : ℕ) : ℝ) := by
  have hp : orderPrime 16 = 53 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)
  have h : CubeTest 67 (-135) 53 49 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

theorem exclude16 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    OrderExcluded 16 := by
  exact orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^49) (by positivity) r13Order16_exclusion order16_threshold

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem order17_threshold :
    (67/20 : ℝ) * (orderPrime 17 : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (((2 : ℕ)^54 : ℕ) : ℝ) := by
  have hp : orderPrime 17 = 59 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)
  have h : CubeTest 67 (-135) 59 54 := by norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

theorem exclude17 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    OrderExcluded 17 := by
  exact orderExcluded_of_tail_bounded hX (by decide) (by decide)
    (K := 2^54) (by positivity) r13Order17_exclusion order17_threshold

/-- The four low-order exclusions, conditional only on the stated R13 envelope. -/
theorem exclude14_17 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    ∀ r : ℕ, 13 < r → r ≤ 17 → OrderExcluded r := by
  intro r hr h17
  have h : r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact exclude14 hX
  · exact exclude15 hX
  · exact exclude16 hX
  · exact exclude17 hX

end PrimeComplete.R13
