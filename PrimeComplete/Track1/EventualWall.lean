import PrimeComplete.Track1.X1Z

/-!
# Eventual separation of the OEIS extrema under x1z

The eventual Wall is stronger than conditional finiteness of A141399.
It is not the assertion that the Wall starts at order 14.

We use the weaker logarithmic separation hypothesis already implied by
X1Z, and the same Chebyshev estimate as Track1.maxPrimeFac_le_log.
No Pell certificates, prime number theorem, or Wall assumption are needed.
-/

namespace PrimeComplete

open Filter

/-- The integer cutoff immediately below the next prime.
Using this cutoff avoids a predecessor-index convention. -/
noncomputable def orderCeiling (r : ℕ) : ℕ := Nat.nth Nat.Prime r - 1

theorem order_le_orderCeiling (r : ℕ) : r ≤ orderCeiling r := by
  have h := Nat.add_two_le_nth_prime r
  unfold orderCeiling
  omega

/-- The indexed primorial equals Mathlib's cutoff primorial. -/
theorem orderPrimorial_eq (r : ℕ) :
    primorial r = _root_.primorial (orderCeiling r) := by
  unfold primorial
  rw [primorial_eq_prod_primesLE]
  congr 1
  ext p
  rw [mem_primeSupport, Nat.mem_primesLE]
  have h := Nat.add_two_le_nth_prime r
  unfold orderCeiling
  constructor
  · rintro ⟨hp, hprime⟩
    exact ⟨by omega, hprime⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨by omega, hprime⟩

/-- Smooth pairs have greatest prime factor at most the order cutoff. -/
theorem smooth_gpf_le_orderCeiling {r m : ℕ} (hm : m ∈ smoothPairs r) :
    _root_.Track1.greatestPrimeFactor (m * (m+1)) ≤ orderCeiling r := by
  have hmpos := smoothPairs_pos hm
  have hprod : 1 < m * (m+1) := by nlinarith
  have hp := _root_.Track1.greatestPrimeFactor_prime hprod
  have hs := (smoothPairs_iff.mp hm) _ hp
    (_root_.Track1.greatestPrimeFactor_dvd (n := m * (m+1)))
  have hlt := (mem_primeSupport.mp hs).1
  unfold orderCeiling
  omega

/-- The least admissible start is bounded below on the logarithmic scale
by half the Chebyshev mass of the order cutoff. -/
theorem theta_orderCeiling_le_log_A118478 (r : ℕ) :
    Chebyshev.theta (orderCeiling r : ℝ) ≤
      2 * Real.log ((A118478 r : ℝ) + 1) := by
  have ha := A118478_is_admissible r
  have hp : 0 < A118478 r * (A118478 r + 1) :=
    Nat.mul_pos ha.1 (Nat.succ_pos _)
  have hd : primorial r ≤ A118478 r * (A118478 r + 1) :=
    Nat.le_of_dvd hp ha.2
  have hl : Real.log (primorial r : ℝ) ≤
      Real.log ((A118478 r * (A118478 r + 1) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast primorial_order_pos r) (by exact_mod_cast hd)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, ← orderPrimorial_eq r]
  exact hl.trans (_root_.Track1.log_mul_succ_le _)

/-- A strict eventual logarithmic lower bound for the GPF of arbitrary
consecutive products suffices for eventual separation of the OEIS extrema. -/
theorem eventualWall_of_logSeparation (h : _root_.Track1.LogSeparation) :
    ∃ R : ℕ, ∀ r : ℕ, R < r → wallAt r := by
  obtain ⟨C, hC, hsep⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 hsep
  obtain ⟨N, hN⟩ := _root_.Track1.exists_theta_ge_nat
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 4 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (K * Real.log ((M : ℝ)+1))
  refine ⟨max 1 (max N T), ?_⟩
  intro r hr
  have hr0 : 0 < r := by omega
  have hq := order_le_orderCeiling r
  have hNr : N ≤ orderCeiling r := by omega
  have hTr : T ≤ orderCeiling r := by omega
  let a := A118478 r
  let b := A002072 r
  have hb := A002072_is_smooth hr0
  have hbpos : 0 < b := smoothPairs_pos hb
  by_contra hwall
  have hab : a ≤ b := by
    unfold wallAt at hwall
    exact le_of_not_gt hwall
  have hlogs : Real.log ((a : ℝ)+1) ≤ Real.log ((b : ℝ)+1) := by
    apply Real.log_le_log (by positivity)
    have hreal : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    linarith
  have htheta := theta_orderCeiling_le_log_A118478 r
  change Chebyshev.theta (orderCeiling r : ℝ) ≤ 2 * Real.log ((a : ℝ)+1) at htheta
  have hmass : Real.log 2 / 2 * (orderCeiling r : ℝ) ≤
      2 * Real.log ((b : ℝ)+1) :=
    (hN _ hNr).trans (htheta.trans (by linarith))
  have hupper : (orderCeiling r : ℝ) ≤ K * Real.log ((b : ℝ)+1) := by
    dsimp [K]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    linarith
  have hMb : M ≤ b := by
    by_contra! hsmall
    have hsmall' : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsmall.le
    have hlogsmall := Real.log_le_log (show 0 < (b : ℝ)+1 by positivity)
      (show (b : ℝ)+1 ≤ (M : ℝ)+1 by linarith)
    have hbound := hupper.trans (mul_le_mul_of_nonneg_left hlogsmall hK.le)
    have hTq : (T : ℝ) ≤ (orderCeiling r : ℝ) := by exact_mod_cast hTr
    linarith
  have hlow := hM b hMb
  have hgpf : (_root_.Track1.greatestPrimeFactor (b*(b+1)) : ℝ) ≤
      (orderCeiling r : ℝ) := by
    exact_mod_cast smooth_gpf_le_orderCeiling hb
  have hlogpos : 0 < Real.log ((b : ℝ)+1) := by
    apply Real.log_pos
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
    linarith
  have hstrict : K * Real.log ((b : ℝ)+1) <
      C * Real.log ((b : ℝ)+1) :=
    mul_lt_mul_of_pos_right hC hlogpos
  linarith

/-- X1Z implies a permanent Wall from some unspecified order onward. -/
theorem eventualWall_of_x1z (h : _root_.Track1.X1Z) :
    ∃ R : ℕ, ∀ r : ℕ, R < r → A002072 r < A118478 r :=
  eventualWall_of_logSeparation (_root_.Track1.logSeparation_of_x1z h)

/-- The finiteness part of xyz with exponent greater than one implies
the eventual Wall, but does not specify the order at which it starts. -/
theorem eventualWall_of_xyz (h : _root_.Track1.XYZ) :
    ∃ R : ℕ, ∀ r : ℕ, R < r → A002072 r < A118478 r :=
  eventualWall_of_x1z (_root_.Track1.x1z_of_xyz h)

end PrimeComplete
