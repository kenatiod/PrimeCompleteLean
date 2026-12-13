import PrimeComplete.Track1.BlockCover
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Exact binary threshold arithmetic for κ = 3/2.
C = a/20, B = b/10, with a natural and b a signed integer.
The only numerical premises are integer comparisons. -/

namespace PrimeComplete
namespace ExactThreshold

theorem log_two_lower : (6931 : ℝ) / 10000 < Real.log 2 :=
  (by norm_num : (6931 : ℝ) / 10000 < 0.6931471803).trans Real.log_two_gt_d9

def delta (b : ℤ) (n : ℕ) : ℤ := 6931 * (n : ℤ) - 1000 * b

/-- Nonnegative left side is checked explicitly; cubing eliminates
the fractional exponent without floating-point evaluation. -/
def CubeTest (a : ℕ) (b : ℤ) (p n : ℕ) : Prop :=
  0 < n ∧ 0 ≤ delta b n ∧
    (500 * (a : ℤ)) ^ 3 * (p : ℤ) ^ 2 ≤ (delta b n) ^ 3

theorem cubeTest_sound {a p n : ℕ} {b : ℤ} (h : CubeTest a b p n) :
    (a : ℝ) / 20 * (p : ℝ) ^ (1 / (3 / 2 : ℝ)) + (b : ℝ) / 10 <
      Real.log ((2 : ℝ) ^ n) := by
  obtain ⟨hn,hd,hcube⟩ := h
  let x : ℝ := 500 * (a : ℝ) * (p : ℝ) ^ (1 / (3 / 2 : ℝ))
  let y : ℝ := (delta b n : ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; exact_mod_cast hd
  have hp : 0 ≤ (p : ℝ) := by positivity
  have hp3 : ((p : ℝ) ^ (1 / (3 / 2 : ℝ))) ^ (3 : ℕ) = (p : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hp]
    norm_num [Real.rpow_natCast]
  have hxy3 : x ^ (3 : ℕ) ≤ y ^ (3 : ℕ) := by
    dsimp [x,y]
    rw [mul_pow, hp3]
    exact_mod_cast hcube
  have hxy : x ≤ y := by
    apply (Real.rpow_le_rpow_iff hx hy (show (0 : ℝ) < 3 by norm_num)).mp
    simpa only [Real.rpow_ofNat] using hxy3
  have hy' : y = 6931 * (n : ℝ) - 1000 * (b : ℝ) := by
    simp [y, delta]
  have hlog := mul_lt_mul_of_pos_left log_two_lower
    (show 0 < (n : ℝ) by exact_mod_cast hn)
  rw [Real.log_pow]
  dsimp [x] at hxy
  rw [hy'] at hxy
  linarith

theorem orderPrime_eq_of_count {r p : ℕ} (hr : 0 < r)
    (hp : p.Prime) (hc : Nat.count Nat.Prime p = r - 1) :
    orderPrime r = p := by
  unfold orderPrime
  rw [← hc]
  exact Nat.nth_count hp

theorem cubeTest_order_sound {a e p n : ℕ} {b : ℤ}
    (hp : orderPrime e = p) (h : CubeTest a b p n) :
    (a : ℝ) / 20 * (orderPrime e : ℝ) ^ (1 / (3 / 2 : ℝ)) + (b : ℝ) / 10 <
      Real.log (((2 : ℕ) ^ n : ℕ) : ℝ) := by
  rw [hp]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using cubeTest_sound h

/-- Connect exact threshold arithmetic to the block interface.
The exclusion premise remains an explicit obligation. -/
theorem block_of_cubeTest {a s e p n : ℕ} {b : ℤ}
    (hp : orderPrime e = p) (h : CubeTest a b p n)
    (hex : (2 : ℕ) ^ n < A118478 s) :
    0 < (2 : ℕ) ^ n ∧ (2 : ℕ) ^ n ≤ A118478 s ∧
      (a : ℝ) / 20 * (orderPrime e : ℝ) ^ (1 / (3 / 2 : ℝ)) + (b : ℝ) / 10 <
        Real.log (((2 : ℕ) ^ n : ℕ) : ℝ) :=
  ⟨by positivity, hex.le, cubeTest_order_sound hp h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_20_21_threshold :
    (67 : ℝ) / 20 * (orderPrime 21 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 65 : ℕ) : ℝ) := by
  have hp : orderPrime 21 = 73 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 73 65 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_22_23_threshold :
    (67 : ℝ) / 20 * (orderPrime 23 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 73 : ℕ) : ℝ) := by
  have hp : orderPrime 23 = 83 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 83 73 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_24_26_threshold :
    (67 : ℝ) / 20 * (orderPrime 26 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 86 : ℕ) : ℝ) := by
  have hp : orderPrime 26 = 101 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 101 86 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_27_29_threshold :
    (67 : ℝ) / 20 * (orderPrime 29 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 91 : ℕ) : ℝ) := by
  have hp : orderPrime 29 = 109 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 109 91 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_30_34_threshold :
    (67 : ℝ) / 20 * (orderPrime 34 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 111 : ℕ) : ℝ) := by
  have hp : orderPrime 34 = 139 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 139 111 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_35_38_threshold :
    (67 : ℝ) / 20 * (orderPrime 38 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 125 : ℕ) : ℝ) := by
  have hp : orderPrime 38 = 163 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 163 125 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_39_44_threshold :
    (67 : ℝ) / 20 * (orderPrime 44 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 142 : ℕ) : ℝ) := by
  have hp : orderPrime 44 = 193 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 193 142 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_45_50_threshold :
    (67 : ℝ) / 20 * (orderPrime 50 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 162 : ℕ) : ℝ) := by
  have hp : orderPrime 50 = 229 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 229 162 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primary_51_58_threshold :
    (67 : ℝ) / 20 * (orderPrime 58 : ℝ) ^ (1 / (3 / 2 : ℝ)) + (-27 / 2 : ℝ) <
      Real.log (((2 : ℕ) ^ 183 : ℕ) : ℝ) := by
  have hp : orderPrime 58 = 271 :=
    orderPrime_eq_of_count (by decide) (by norm_num) (by decide)
  have h : CubeTest 67 (-135) 271 183 := by
    norm_num [CubeTest, delta]
  convert cubeTest_order_sound hp h using 1 <;> norm_num

end ExactThreshold
end PrimeComplete
