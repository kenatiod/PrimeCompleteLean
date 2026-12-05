import PrimeComplete.Track1.LatticeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Dimensional decay of the full-support target-width budget

Ken Clements and ChatGPT, December 2026.

This is a deterministic statement about the sum of target half-widths,
not an expected count or a bound on the number of actual unit gaps.
The absence of hits requires a separate arithmetic distribution theorem.
-/

namespace PrimeComplete.Track1.LatticeCounting

open scoped BigOperators Topology
open Filter

noncomputable def primePartition (r : ℕ) (s : ℝ) : ℝ :=
  partition (primeWeight (r := r)) s

noncomputable def targetBudget (r : ℕ) : ℝ :=
  primePartition r (1/2)

noncomputable def multiplier (r : ℕ) (s : ℝ) : ℝ :=
  2/((Nat.nth Nat.Prime r : ℝ)^s-1)

theorem nth_prime_real_gt_one (r : ℕ) : 1 < (Nat.nth Nat.Prime r : ℝ) := by
  exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).one_lt

theorem multiplier_pos (r : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < multiplier r s := by
  unfold multiplier
  have h := nth_prime_real_gt_one r
  have he : 1 < (Nat.nth Nat.Prime r : ℝ)^s := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < (Nat.nth Nat.Prime r : ℝ))]
    exact Real.one_lt_exp_iff.mpr (mul_pos (Real.log_pos h) hs)
  positivity

theorem primePartition_product (r : ℕ) {s : ℝ} (hs : 0 < s) :
    primePartition r s = ∏ i : Fin r, multiplier i s :=
  prime_generating_function r hs

theorem primePartition_pos (r : ℕ) {s : ℝ} (hs : 0 < s) :
    0 < primePartition r s := by
  rw [primePartition_product r hs]
  exact Finset.prod_pos (fun i _ => multiplier_pos i hs)

theorem primePartition_zero {s : ℝ} (hs : 0 < s) :
    primePartition 0 s = 1 := by
  rw [primePartition_product 0 hs]
  simp

/-- Mathlib prime index r is the (r+1)-st prime in OEIS notation. -/
theorem dimensional_recurrence (r : ℕ) {s : ℝ} (hs : 0 < s) :
    primePartition (r+1) s = primePartition r s * multiplier r s := by
  rw [primePartition_product (r+1) hs, primePartition_product r hs,
    Fin.prod_univ_castSucc]
  rfl

theorem targetBudget_pos (r : ℕ) : 0 < targetBudget r :=
  primePartition_pos r (by norm_num)

theorem targetBudget_recurrence (r : ℕ) :
    targetBudget (r+1) = targetBudget r *
      (2/(Real.sqrt (Nat.nth Nat.Prime r : ℝ)-1)) := by
  unfold targetBudget
  rw [dimensional_recurrence r (by norm_num : (0:ℝ)<1/2)]
  unfold multiplier
  rw [← Real.sqrt_eq_rpow]

theorem targetBudget_ratio_lt_one {r : ℕ}
    (hp : 9 < Nat.nth Nat.Prime r) :
    targetBudget (r+1) < targetBudget r := by
  have hp' : (9:ℝ) < (Nat.nth Nat.Prime r : ℝ) := by exact_mod_cast hp
  have hs : 3 < Real.sqrt (Nat.nth Nat.Prime r : ℝ) := by
    have hsq := Real.sq_sqrt (show 0 ≤ (Nat.nth Nat.Prime r : ℝ) by positivity)
    have h0 := Real.sqrt_nonneg (Nat.nth Nat.Prime r : ℝ)
    by_contra hn
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ 3+Real.sqrt (Nat.nth Nat.Prime r : ℝ) by positivity)
    nlinarith
  rw [targetBudget_recurrence]
  have h : 2/(Real.sqrt (Nat.nth Nat.Prime r : ℝ)-1) < 1 :=
    (div_lt_iff₀ (by linarith)).2 (by linarith)
  simpa using mul_lt_mul_of_pos_left h (targetBudget_pos r)

theorem targetBudget_strict_decrease {r : ℕ} (hr : 4 ≤ r) :
    targetBudget (r+1) < targetBudget r := by
  apply targetBudget_ratio_lt_one
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hr
  change Nat.nth Nat.Prime 4 ≤ Nat.nth Nat.Prime r at h
  rw [Nat.nth_prime_four_eq_eleven] at h
  omega

/-- For every positive rate c, all sufficiently late dimension factors
are at most c. No prime number theorem is needed. -/
theorem eventually_ratio_le {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop,
      2/(Real.sqrt (Nat.nth Nat.Prime r : ℝ)-1) ≤ c := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+2/c)^2)
  apply eventually_atTop.mpr
  refine ⟨N, ?_⟩
  intro r hr
  have hp : (N : ℝ) ≤ (Nat.nth Nat.Prime r : ℝ) := by
    exact_mod_cast (show N ≤ Nat.nth Nat.Prime r from
      le_trans hr (by have := Nat.add_two_le_nth_prime r; omega))
  have hsq := Real.sq_sqrt (show 0 ≤ (Nat.nth Nat.Prime r : ℝ) by positivity)
  have h0 := Real.sqrt_nonneg (Nat.nth Nat.Prime r : ℝ)
  have htarget : 0 < 1+2/c := by positivity
  have hs : 1+2/c < Real.sqrt (Nat.nth Nat.Prime r : ℝ) := by
    by_contra hn
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ 1+2/c+Real.sqrt (Nat.nth Nat.Prime r : ℝ) by positivity)
    nlinarith
  have hpos : 0 < 2/c := by positivity
  apply (div_le_iff₀ (by linarith)).2
  have h := (div_lt_iff₀ hc).1 (show 2/c < Real.sqrt (Nat.nth Nat.Prime r : ℝ)-1 by linarith)
  linarith

/-- Uniform geometric tail bound with any prescribed positive ratio. -/
theorem targetBudget_tail_bound {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, targetBudget (N+n) ≤ targetBudget N * c^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_ratio_le hc)
  refine ⟨N, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, targetBudget_recurrence, pow_succ, ← mul_assoc]
    have h := hN (N+n) (by omega)
    calc
      _ ≤ targetBudget (N+n)*c :=
        mul_le_mul_of_nonneg_left h (targetBudget_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hc.le

/-- The aggregate budget decays faster than every fixed exponential.
This is a genuine unconditional no-catch-up statement about widths,
not a no-reentry theorem for the actual lattice points. -/
theorem targetBudget_superexponential {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r : ℕ => targetBudget r * b^r) atTop (𝓝 0) := by
  let c : ℝ := 1/(2*b)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N,hN⟩ := targetBudget_tail_bound hc
  have hcb : c*b = 1/2 := by dsimp [c]; field_simp
  have hgeom : Tendsto (fun n : ℕ => (targetBudget N*b^N)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)) :
      Tendsto (fun n : ℕ => (targetBudget N*b^N)*(1/2:ℝ)^n) atTop
        (𝓝 ((targetBudget N*b^N)*0)))
  apply (tendsto_add_atTop_iff_nat N).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : ℕ => (0:ℝ)) tendsto_const_nhds hgeom
  · intro n
    exact mul_nonneg (targetBudget_pos _).le (by positivity)
  · intro n
    have h := mul_le_mul_of_nonneg_right (hN n) (show 0 ≤ b^(N+n) by positivity)
    rw [pow_add] at h
    have he : targetBudget N*c^n*(b^N*b^n) =
        (targetBudget N*b^N)*(1/2:ℝ)^n := by
      rw [← hcb, mul_pow]
      ring
    rw [he] at h
    simpa [Nat.add_comm, pow_add] using h

/-- Logarithmic primorial mass. -/
noncomputable def primorialLog (r : ℕ) : ℝ :=
  ∑ i : Fin r, Real.log (Nat.nth Nat.Prime i : ℝ)

/-- Exact factorization of the logarithm, up to a bounded per-axis
correction. For p ≥ 2, sqrt p ≥ 4/3, so the correction is ≤ log 8. -/
theorem log_multiplier_bounds (r : ℕ) :
    -Real.log (Nat.nth Nat.Prime r : ℝ)/2 ≤
      Real.log (multiplier r (1/2)) ∧
    Real.log (multiplier r (1/2)) ≤
      -Real.log (Nat.nth Nat.Prime r : ℝ)/2+Real.log 8 := by
  let p : ℝ := Nat.nth Nat.Prime r
  let t := Real.sqrt p
  have hp : 2 ≤ p := by
    dsimp [p]
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).two_le
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htq : t^2 = p := Real.sq_sqrt (by linarith)
  have ht : (4/3:ℝ) ≤ t := by
    by_contra hn
    have hm := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hn)))
      (show 0 ≤ (4/3:ℝ)+t by linarith)
    nlinarith
  have htp : 0 < t := by linarith
  have htm : 0 < t-1 := by linarith
  have hlow : 1 ≤ 2*t/(t-1) := (le_div_iff₀ htm).2 (by linarith)
  have hupp : 2*t/(t-1) ≤ 8 := (div_le_iff₀ htm).2 (by linarith)
  have hloglow := Real.log_nonneg hlow
  have hlogupp := Real.log_le_log (by positivity : 0 < 2*t/(t-1)) hupp
  have he : 2*t/(t-1) = (2/(t-1))*t := by ring
  rw [he, Real.log_mul (by positivity : (2/(t-1)) ≠ 0) htp.ne'] at hloglow hlogupp
  have hlogt : Real.log t = Real.log p/2 := Real.log_sqrt (by linarith)
  rw [hlogt] at hloglow hlogupp
  change -Real.log p/2 ≤ Real.log (2/(p^(1/2:ℝ)-1)) ∧
    Real.log (2/(p^(1/2:ℝ)-1)) ≤ -Real.log p/2+Real.log 8
  rw [← Real.sqrt_eq_rpow]
  change -Real.log p/2 ≤ Real.log (2/(t-1)) ∧
    Real.log (2/(t-1)) ≤ -Real.log p/2+Real.log 8
  constructor <;> linarith

theorem log_targetBudget_bounds (r : ℕ) :
    -primorialLog r/2 ≤ Real.log (targetBudget r) ∧
    Real.log (targetBudget r) ≤ -primorialLog r/2 + r*Real.log 8 := by
  unfold targetBudget
  rw [primePartition_product r (by norm_num : (0:ℝ)<1/2),
    Real.log_prod (fun (i : Fin r) _ => (multiplier_pos i (by norm_num : (0:ℝ)<1/2)).ne')]
  unfold primorialLog
  constructor
  · calc
      _ = ∑ i : Fin r, -Real.log (Nat.nth Nat.Prime i : ℝ)/2 := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (log_multiplier_bounds i).1)
  · calc
      _ ≤ ∑ i : Fin r, (-Real.log (Nat.nth Nat.Prime i : ℝ)/2+Real.log 8) :=
        Finset.sum_le_sum (fun i _ => (log_multiplier_bounds i).2)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib]; simp

#print axioms dimensional_recurrence
#print axioms targetBudget_strict_decrease
#print axioms targetBudget_superexponential
#print axioms log_targetBudget_bounds

end PrimeComplete.Track1.LatticeCounting
