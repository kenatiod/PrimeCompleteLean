import PrimeComplete.Track1.EffectiveX1Z
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Monotone normalized tail for effective x1z

The general lower bound is parameterized by a constant c and an
antitone error function. A concrete specialization uses only Mathlib's
proved Chebyshev inequality. All numeric cutoff and finite-order
certification obligations remain explicit.
-/

namespace PrimeComplete

theorem orderPrime_mono : Monotone orderPrime := by
  intro r s hrs
  unfold orderPrime
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

theorem orderPrime_le_orderCeiling {r : ℕ} (hr : 0 < r) :
    orderPrime r ≤ orderCeiling r := by
  have h : Nat.nth Nat.Prime (r-1) < Nat.nth Nat.Prime r :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  unfold orderPrime orderCeiling
  omega

/-- The normalized upper envelope. Clamping the intercept at zero
only makes the sufficient separation test stronger. -/
noncomputable def normalizedTail (κ C B p : ℝ) : ℝ :=
  C * p ^ (1 / κ - 1) + max (B + Real.log 2) 0 / p

theorem normalizedTail_antitone {κ C B : ℝ} (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    normalizedTail κ C B y ≤ normalizedTail κ C B x := by
  have hk : 0 < κ := by linarith
  have he : 1 / κ - 1 ≤ 0 := by
    have hh : (1 : ℝ) / κ ≤ 1 := (div_le_iff₀ hk).2 (by linarith)
    linarith
  have hp : y ^ (1 / κ - 1) ≤ x ^ (1 / κ - 1) :=
    Real.rpow_le_rpow_of_nonpos hx hxy he
  have hm := mul_le_mul_of_nonneg_left hp hC
  have hd : max (B + Real.log 2) 0 / y ≤ max (B + Real.log 2) 0 / x :=
    div_le_div_of_nonneg_left (le_max_right _ _) hx hxy
  unfold normalizedTail
  linarith

theorem normalizedTail_bounds {κ C B p : ℝ} (hp : 0 < p) :
    (C * p ^ (1 / κ) + B + Real.log 2) / p ≤ normalizedTail κ C B p := by
  have hd : (B + Real.log 2) / p ≤ max (B + Real.log 2) 0 / p :=
    div_le_div_of_nonneg_right (le_max_left _ _) hp.le
  calc
    (C * p ^ (1 / κ) + B + Real.log 2) / p =
        C * (p ^ (1 / κ) / p) + (B + Real.log 2) / p := by ring
    _ ≤ normalizedTail κ C B p := by
      unfold normalizedTail
      rw [Real.rpow_sub_one hp.ne']
      linarith

/-- A single test at q suffices for every p >= q when the error
is antitone there. No particular form of the Chebyshev bound is required. -/
theorem normalizedTail_separation {κ C B c q : ℝ} {ε : ℝ → ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hq : 0 < q)
    (herr : AntitoneOn ε (Set.Ici q))
    (htest : normalizedTail κ C B q < (c - ε q) / 2)
    {p : ℝ} (hp : q ≤ p) :
    normalizedTail κ C B p < (c - ε p) / 2 := by
  have hu := normalizedTail_antitone (B := B) hκ hC hq hp
  have he : ε p ≤ ε q := herr (show q ∈ Set.Ici q from Set.mem_Ici.mpr (le_refl q))
    (show p ∈ Set.Ici q from hp) hp
  linarith

/-- Convert normalized separation at the actual r-th prime to the
existing primorial Wall test. No equality of theta at the two cutoffs
is needed: theta is monotone and orderPrime <= orderCeiling. -/
theorem wallAt_of_normalizedTail {κ C B : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    {r : ℕ} (hr : 0 < r)
    (hp : 0 < (orderPrime r : ℝ))
    (htest : normalizedTail κ C B (orderPrime r : ℝ) <
      Chebyshev.theta (orderPrime r : ℝ) / (orderPrime r : ℝ) / 2) :
    wallAt r := by
  have hb := normalizedTail_bounds (κ := κ) (C := C) (B := B) hp
  have hh : (2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2)) /
      (orderPrime r : ℝ) <
      Chebyshev.theta (orderPrime r : ℝ) / (orderPrime r : ℝ) := by
    rw [mul_div_assoc]
    linarith
  have hstrict := (div_lt_div_iff_of_pos_right hp).mp hh
  have hθ := Chebyshev.theta_mono
    (show (orderPrime r : ℝ) ≤ (orderCeiling r : ℝ) by
      exact_mod_cast orderPrime_le_orderCeiling hr)
  apply wallAt_of_effectiveX1Z_theta (by linarith : 0 < κ) hC hX hr
  linarith

/-- Analytic tail with an arbitrary normalized Chebyshev lower bound
on natural-number inputs. -/
theorem wall_tail_of_normalized_error {κ C B c q : ℝ} {ε : ℝ → ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    (hq : 0 < q) (herr : AntitoneOn ε (Set.Ici q))
    (hθ : ∀ n : ℕ, q ≤ (n : ℝ) →
      c - ε (n : ℝ) ≤ Chebyshev.theta (n : ℝ) / (n : ℝ))
    (htest : normalizedTail κ C B q < (c - ε q) / 2)
    {r : ℕ} (hr : 0 < r) (hqr : q ≤ (orderPrime r : ℝ)) :
    wallAt r := by
  apply wallAt_of_normalizedTail hκ hC hX hr (hq.trans_le hqr)
  have hh := normalizedTail_separation hκ hC hq herr htest hqr
  have hl := hθ (orderPrime r) hqr
  linarith

/-- Explicit Mathlib Chebyshev error. Replacing log(p+1) by
log p + log 2 costs little and makes monotonicity immediate from
the library's log/x and log/sqrt(x) lemmas. -/
noncomputable def mathlibThetaError (p : ℝ) : ℝ :=
  Real.log p / p + Real.log 2 / p + 2 * (Real.log p / Real.sqrt p)

theorem mathlibThetaError_antitone :
    AntitoneOn mathlibThetaError (Set.Ici (Real.exp 2)) := by
  intro x hx y hy hxy
  have hx2 : Real.exp 2 ≤ x := hx
  have hy2 : Real.exp 2 ≤ y := hy
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx2
  have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h1 : Real.log y / y ≤ Real.log x / x :=
    Real.log_div_self_antitoneOn
      (show x ∈ Set.Ici (Real.exp 1) from he.trans hx2)
      (show y ∈ Set.Ici (Real.exp 1) from he.trans hy2) hxy
  have h2 : Real.log 2 / y ≤ Real.log 2 / x :=
    div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hxpos hxy
  have h3 : Real.log y / Real.sqrt y ≤ Real.log x / Real.sqrt x :=
    Real.log_div_sqrt_antitoneOn hx hy hxy
  unfold mathlibThetaError
  linarith

theorem mathlibThetaError_lower_bound {n : ℕ} (hn : 0 < n) :
    Real.log 2 - mathlibThetaError (n : ℝ) ≤
      Chebyshev.theta (n : ℝ) / (n : ℝ) := by
  let p : ℝ := n
  have hp : 0 < p := by
    dsimp [p]
    exact_mod_cast hn
  have hp1 : 1 ≤ p := by
    dsimp [p]
    exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hlog : Real.log (p+1) ≤ Real.log 2 + Real.log p := by
    calc
      Real.log (p+1) ≤ Real.log (2*p) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) hp.ne'
  have hbase : p * Real.log 2 - Real.log (p+1) -
      2 * Real.sqrt p * Real.log p ≤ Chebyshev.theta p := by
    simpa only [p] using Chebyshev.theta_ge n
  have hdiv := div_le_div_of_nonneg_right hbase hp.le
  have hroot : (2 * Real.sqrt p * Real.log p) / p =
      2 * (Real.log p / Real.sqrt p) := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hp.ne' hs.ne').2
    calc
      (2 * Real.sqrt p * Real.log p) * Real.sqrt p =
          (Real.sqrt p * Real.sqrt p) * (2 * Real.log p) := by ring
      _ = p * (2 * Real.log p) := by rw [Real.mul_self_sqrt hp.le]
      _ = (2 * Real.log p) * p := by ring
  have hmass : p * Real.log 2 / p = Real.log 2 := by
    field_simp [hp.ne']
  have hlogdiv := div_le_div_of_nonneg_right hlog hp.le
  rw [sub_div, sub_div, hmass, hroot] at hdiv
  rw [add_div] at hlogdiv
  change Real.log 2 - mathlibThetaError p ≤ Chebyshev.theta p / p
  unfold mathlibThetaError
  linarith

/-- The entire infinite tail uses a proved Mathlib inequality:
no external analytic hypothesis is needed besides effective x1z. -/
theorem wall_tail_of_mathlibTheta {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    (hq : Real.exp 2 ≤ q)
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    {r : ℕ} (hr : 0 < r) (hqr : q ≤ (orderPrime r : ℝ)) :
    wallAt r := by
  have hqpos : 0 < q := (Real.exp_pos _).trans_le hq
  apply wall_tail_of_normalized_error hκ hC hX hqpos _ _ htest hr hqr
  · intro x hx y hy hxy
    exact mathlibThetaError_antitone
      (show x ∈ Set.Ici (Real.exp 2) from hq.trans hx)
      (show y ∈ Set.Ici (Real.exp 2) from hq.trans hy) hxy
  · intro n hn
    exact mathlibThetaError_lower_bound (by exact_mod_cast hqpos.trans_le hn)

/-- A certified lower bound suffices; the exact A118478 minimum
is not needed if the lower bound already clears the envelope. -/
theorem wallAt_of_A118478_lower_bound {κ C B : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    {r L : ℕ} (hr : 0 < r) (hL : 0 < L) (hbound : L ≤ A118478 r)
    (hbox : C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L : ℝ)) :
    wallAt r := by
  apply wallAt_of_effectiveX1Z (by linarith : 0 < κ) hC hX hr
  exact hbox.trans_le (Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast hbound))

/-- Four regions: finite Wall, certified A118478 lower bounds,
finite exact theta tests, and a single analytic tail test.
The ordering R <= S < T is not needed for soundness: the cases
partition all positive orders beyond 13 even if a region is empty. -/
theorem wall_of_effectiveX1Z_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    (R S T : ℕ) (L : ℕ → ℕ) (hT : 0 < T)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → wallAt r)
    (hlower : ∀ r : ℕ, R < r → r ≤ S →
      0 < L r ∧ L r ≤ A118478 r ∧
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L r : ℝ))
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2) :
    wallConjecture := by
  intro r hr
  by_cases hR : r ≤ R
  · exact hprefix r hr hR
  by_cases hS : r ≤ S
  · obtain ⟨hpos,hbound,hbox⟩ := hlower r (by omega) hS
    exact wallAt_of_A118478_lower_bound hκ hC hX (by omega) hpos hbound hbox
  by_cases ht : r < T
  · apply wallAt_of_effectiveX1Z_theta (by linarith : 0 < κ) hC hX (by omega)
    exact (hexact r (by omega) ht).trans_le
      (Chebyshev.theta_mono (by exact_mod_cast orderPrime_le_orderCeiling (r := r) (by omega)))
  · have hle : orderPrime T ≤ orderPrime r := orderPrime_mono (by omega)
    exact wall_tail_of_mathlibTheta hκ hC hX hq htest (by omega)
      (hqT.trans (by exact_mod_cast hle))

/-- Lower-bound separation is independent of the x1z hypothesis. -/
theorem separation_of_A118478_lower_bound {κ C B : ℝ} {r L : ℕ}
    (hL : 0 < L) (hbound : L ≤ A118478 r)
    (hbox : C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L : ℝ)) :
    C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) :=
  hbox.trans_le (Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast hbound))

theorem separation_of_normalizedTail {κ C B : ℝ}
    {r : ℕ} (hr : 0 < r) (hp : 0 < (orderPrime r : ℝ))
    (htest : normalizedTail κ C B (orderPrime r : ℝ) <
      Chebyshev.theta (orderPrime r : ℝ) / (orderPrime r : ℝ) / 2) :
    C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  have hb := normalizedTail_bounds (κ := κ) (C := C) (B := B) hp
  have hh : (2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2)) /
      (orderPrime r : ℝ) <
      Chebyshev.theta (orderPrime r : ℝ) / (orderPrime r : ℝ) := by
    rw [mul_div_assoc]
    linarith
  have hstrict := (div_lt_div_iff_of_pos_right hp).mp hh
  have hθ := Chebyshev.theta_mono
    (show (orderPrime r : ℝ) ≤ (orderCeiling r : ℝ) by
      exact_mod_cast orderPrime_le_orderCeiling hr)
  apply separation_of_theta
  linarith

theorem separation_tail_of_mathlibTheta {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (hq : Real.exp 2 ≤ q)
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    {r : ℕ} (hr : 0 < r) (hqr : q ≤ (orderPrime r : ℝ)) :
    C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  have hqpos : 0 < q := (Real.exp_pos _).trans_le hq
  have hp := hqpos.trans_le hqr
  apply separation_of_normalizedTail hr hp
  have herr : AntitoneOn mathlibThetaError (Set.Ici q) := by
    intro x hx y hy hxy
    exact mathlibThetaError_antitone
      (show x ∈ Set.Ici (Real.exp 2) from hq.trans hx)
      (show y ∈ Set.Ici (Real.exp 2) from hq.trans hy) hxy
  have hh := normalizedTail_separation hκ hC hqpos herr htest hqr
  have hl := mathlibThetaError_lower_bound (n := orderPrime r) (by exact_mod_cast hp)
  linarith

/-- Three tail regions establish separation without any x1z premise. -/
theorem separation_of_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C)
    (R S T : ℕ) (L : ℕ → ℕ)
    (hlower : ∀ r : ℕ, R < r → r ≤ S →
      0 < L r ∧ L r ≤ A118478 r ∧
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L r : ℝ))
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2) :
    ∀ r : ℕ, R < r →
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (A118478 r : ℝ) := by
  intro r hr
  by_cases hS : r ≤ S
  · obtain ⟨hpos,hbound,hbox⟩ := hlower r hr hS
    exact separation_of_A118478_lower_bound hpos hbound hbox
  by_cases ht : r < T
  · apply separation_of_theta
    exact (hexact r (by omega) ht).trans_le
      (Chebyshev.theta_mono (by exact_mod_cast orderPrime_le_orderCeiling (r := r) (by omega)))
  · have hle : orderPrime T ≤ orderPrime r := orderPrime_mono (by omega)
    exact separation_tail_of_mathlibTheta hκ hC hq htest (by omega)
      (hqT.trans (by exact_mod_cast hle))

namespace OEIS
open Track0.KernelSieve

/-- Conditional catalogue closure with the entire analytic tail discharged
by a single numerical test of the proved Mathlib lower envelope. -/
theorem A141399_eq_catalogue_of_effectiveX1Z_regions {κ C B q : ℝ}
    (hκ : 1 ≤ κ) (hC : 0 ≤ C) (hX : EffectiveX1Z κ C B)
    (R S T : ℕ) (L : ℕ → ℕ) (hT : 0 < T)
    (hprefix : ∀ r : ℕ, 13 < r → r ≤ R → wallAt r)
    (hlower : ∀ r : ℕ, R < r → r ≤ S →
      0 < L r ∧ L r ≤ A118478 r ∧
      C * (orderPrime r : ℝ) ^ (1 / κ) + B < Real.log (L r : ℝ))
    (hexact : ∀ r : ℕ, S < r → r < T →
      2 * (C * (orderPrime r : ℝ) ^ (1 / κ) + B + Real.log 2) <
        Chebyshev.theta (orderPrime r : ℝ))
    (hq : Real.exp 2 ≤ q) (hqT : q ≤ (orderPrime T : ℝ))
    (htest : normalizedTail κ C B q < (Real.log 2 - mathlibThetaError q) / 2)
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_certificates small catalogue
    (wall_of_effectiveX1Z_regions hκ hC hX R S T L hT hprefix hlower hexact hq hqT htest)

end OEIS
end PrimeComplete
