import PrimeComplete.Track1.ExactThreshold

/-! Exact numerical tail test for the fixed R17 parameters.
The rational comparisons deliberately preserve the small margin at 3907.
No effective x1z hypothesis is used in this analytic certificate. -/
namespace PrimeComplete.R17
open ExactThreshold

theorem tail_log_3907_le :
    Real.log (3907 : ℝ) ≤ (330864943659 : ℝ) / 40000000000 := by
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (3907 : ℝ) / 4096 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num,
    Real.log_pow] at h
  linarith [Real.log_two_lt_d9]

theorem tail_sqrt_3907_ge : (125/2 : ℝ) ≤ Real.sqrt 3907 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)

theorem tail_cuberoot_3907_ge :
    (63/4 : ℝ) ≤ (3907 : ℝ) ^ (1/3 : ℝ) := by
  calc
    (63/4 : ℝ) = ((63/4 : ℝ) ^ (3 : ℝ)) ^ (1/3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (63/4 : ℝ))]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (by rw [Real.rpow_ofNat]; norm_num) (by norm_num)

theorem tail_normalized_3907_le :
    normalizedTail (3/2) (67/20) (-27/2) 3907 ≤ (67/315 : ℝ) := by
  have hmax : max ((-27/2 : ℝ) + Real.log 2) 0 = 0 :=
    max_eq_right (by linarith [Real.log_two_lt_d9])
  unfold normalizedTail
  rw [show (1 / (3/2 : ℝ) - 1) = -(1/3 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num : 0 ≤ (3907 : ℝ)), hmax]
  simp only [zero_div, add_zero, ← div_eq_mul_inv]
  calc
    (67/20 : ℝ) / (3907 : ℝ) ^ (1/3 : ℝ) ≤
        (67/20 : ℝ) / (63/4 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) tail_cuberoot_3907_ge
    _ = _ := by norm_num

theorem tail_error_3907_le :
    mathlibThetaError 3907 ≤ (5215581193364227 : ℝ) / 19535000000000000 := by
  have h1 := div_le_div_of_nonneg_right tail_log_3907_le
    (show 0 ≤ (3907 : ℝ) by norm_num)
  have h2 := div_le_div_of_nonneg_right Real.log_two_lt_d9.le
    (show 0 ≤ (3907 : ℝ) by norm_num)
  have h3 : Real.log (3907 : ℝ) / Real.sqrt 3907 ≤
      ((330864943659 : ℝ) / 40000000000) / (125/2 : ℝ) :=
    (div_le_div_of_nonneg_right tail_log_3907_le (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) tail_sqrt_3907_ge)
  unfold mathlibThetaError
  linarith

theorem tail_test_3907 :
    normalizedTail (3/2) (67/20) (-27/2) 3907 <
      (Real.log 2 - mathlibThetaError 3907) / 2 := by
  linarith [tail_normalized_3907_le, tail_error_3907_le, Real.log_two_gt_d9]

theorem tail_exp_two_le : Real.exp 2 ≤ (3907 : ℝ) := by
  rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
  calc
    Real.exp 1 * Real.exp 1 ≤ (3 : ℝ) * 3 :=
      mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
        (Real.exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
theorem prime_540 : orderPrime 540 = 3907 :=
  orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)

theorem tail_q_le_orderPrime : (3907 : ℝ) ≤ (orderPrime 540 : ℝ) := by
  rw [prime_540]

/-- Unconditional separation throughout the infinite analytic region. -/
theorem separation_from_540 {r : ℕ} (hr : 540 ≤ r) :
    (67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) < Real.log (A118478 r : ℝ) := by
  apply separation_tail_of_mathlibTheta
    (κ := (3/2 : ℝ)) (C := (67/20 : ℝ)) (B := (-27/2 : ℝ))
    (q := (3907 : ℝ)) (by norm_num) (by norm_num)
    tail_exp_two_le tail_test_3907 (by omega)
  exact tail_q_le_orderPrime.trans (by exact_mod_cast orderPrime_mono hr)

end PrimeComplete.R17
