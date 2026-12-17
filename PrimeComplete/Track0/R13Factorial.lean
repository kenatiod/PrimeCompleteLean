import PrimeComplete.Track0.Factorials
import PrimeComplete.Track0.R13VariableLength

/-!
# Track 0: factorial-specific R13 exclusion

Legendre's formula and the binomial carry bound constrain the length
much more strongly than prime completeness alone.
-/
namespace PrimeComplete.Track0

open scoped BigOperators

private theorem sum_le_length_of_binary (l : List ℕ)
    (h : ∀ d ∈ l, d ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun e he => h e (by simp [he]))
    simp only [List.sum_cons, List.length_cons]
    omega

theorem factorial_v2_lower (a : ℕ) (ha : 0 < a) :
    a ≤ a.factorial.factorization 2 + (Nat.log 2 a + 1) := by
  have h := Nat.sub_one_mul_factorization_factorial (n := a) Nat.prime_two
  norm_num at h
  have hs := sum_le_length_of_binary (Nat.digits 2 a)
    (fun d hd => by have := Nat.digits_lt_base (by decide : 1 < 2) hd; omega)
  rw [Nat.length_digits 2 a (by decide) ha.ne'] at hs
  have hd := Nat.digit_sum_le 2 a
  omega

theorem through_v2_upper {n x : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) :
    (through n x).factorization 2 ≤ (x+1-n) + Nat.log 2 x := by
  let k := x+1-n
  have hk : k ≤ x := by dsimp [k]; omega
  have he : n+k-1 = x := by dsimp [k]; omega
  change (block n k).factorization 2 ≤ k + Nat.log 2 x
  rw [block_eq_factorial_mul_choose, he,
    Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.choose_pos hk).ne']
  simp only [Finsupp.add_apply]
  have hf := Nat.factorization_factorial_le_div_pred Nat.prime_two k
  norm_num at hf
  exact Nat.add_le_add hf Nat.factorization_choose_le_log

theorem factorial_length_valuation {n x a : ℕ}
    (hn : 1 ≤ n) (hx : n ≤ x) (ha : 0 < a)
    (he : through n x = a.factorial) :
    a ≤ (x+1-n) + Nat.log 2 x + Nat.log 2 a + 1 := by
  have hf := factorial_v2_lower a ha
  have hb := through_v2_upper hn hx
  rw [he] at hb
  omega

theorem nat_log_two_mul_le_log {a : ℕ} (ha : 0 < a) :
    (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
  have h := Nat.pow_log_le_self 2 ha.ne'
  have hr : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^Nat.log 2 a) hr
  rwa [Real.log_pow] at hl

theorem log_factorial_upper (a : ℕ) (ha : 0 < a) :
    Real.log (a.factorial : ℝ) ≤ ((a : ℝ)+1)*Real.log (a : ℝ) - a + 1 := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : a = 0
    · subst a; norm_num
    have hap : 0 < a := Nat.pos_of_ne_zero h
    have hreal : 0 < (a : ℝ) := by exact_mod_cast hap
    have hs : 0 < (a : ℝ)+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hreal hs)
    rw [Real.log_div hreal.ne' hs.ne'] at hl
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ (a : ℝ)+1 by positivity)
    have hd : ((a : ℝ)/((a : ℝ)+1)-1)*((a : ℝ)+1) = -1 := by
      field_simp
      <;> ring
    rw [hd] at hm
    have hi := ih hap
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul hs.ne' (by exact_mod_cast Nat.factorial_ne_zero a)]
    push_cast
    linarith only [hm, hi]

theorem start_pow_le_through {n x : ℕ} :
    n^(x+1-n) ≤ through n x := by
  unfold through block
  calc
    n^(x+1-n) = ∏ _i ∈ Finset.range (x+1-n), n := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro i hi
      omega

theorem factorial_length_lt_arg {n x a : ℕ} (ha : 2 ≤ a) (han : a < n)
    (he : through n x = a.factorial) :
    x+1-n < a := by
  by_contra! hk
  have h₁ : a^a < n^a := by gcongr
  have h₂ : n^a ≤ n^(x+1-n) := by gcongr; omega
  have h₃ := start_pow_le_through (n := n) (x := x)
  rw [he] at h₃
  exact (not_lt_of_ge (Nat.factorial_le_pow a)) (h₁.trans_le (h₂.trans h₃))

theorem factorial_endpoint_log_bound_of_R13 {n x a : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (ha : 43 ≤ a) (han : a < n) (he : through n x = a.factorial) :
    Real.log (x : ℝ) < (67/40 : ℝ)*(a : ℝ)^(2/3 : ℝ) := by
  have hn : 1 ≤ n := by omega
  have h43 : 43 ∣ through n x := by rw [he]; exact (show Nat.Prime 43 by decide).dvd_factorial.mpr ha
  have hG : 43 ≤ G n x := le_G_of_dvd hn (by decide : Nat.Prime 43) h43
  have hg := G_prime_dvd hn (by omega : n+1 ≤ x)
  have hGa : G n x ≤ a := hg.1.dvd_factorial.mp (he ▸ hg.2)
  have hq := log_start_twice_le_of_R13 hX hn (by omega : n+3 ≤ x) (by omega : 41 < G n x)
  have h2 := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) : 0 < (x : ℝ))
    (by exact_mod_cast (show x ≤ 2*n by omega) : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))] at hl
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (G n x : ℝ))
    (by exact_mod_cast hGa : (G n x : ℝ) ≤ (a : ℝ)) (by norm_num : 0 ≤ (2/3 : ℝ))
  unfold r13BlockEnvelope at hq
  rw [show (1 / (3/2 : ℝ)) = 2/3 by norm_num] at hq
  linarith [Real.log_two_lt_d9]

/-- The logarithmic estimate used in the tail argument is elementary:
for t ≥ 25, log t ≤ log 25 + t/25 - 1. -/
theorem tail_log_cube_root_bound {a : ℕ} (ha : 16384 ≤ a) :
    let t := (a : ℝ)^(1/3 : ℝ)
    25 ≤ t ∧ t^3 = (a : ℝ) ∧
      Real.log (a : ℝ) ≤ (14/25 : ℝ)*Real.log 2*t := by
  dsimp only
  let t := (a : ℝ)^(1/3 : ℝ)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ht : 0 < t := Real.rpow_pos_of_pos hap _
  have ht3 : t^3 = (a : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hap.le] <;> norm_num
  have h25 : (25 : ℝ) ≤ t := by
    by_contra! h
    have hh : t^3 < (25 : ℝ)^3 := by gcongr
    rw [ht3] at hh
    have ha' : (16384 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    norm_num at hh
    linarith
  have hlog25 : 3*Real.log 25 ≤ 14*Real.log 2 := by
    have h := Real.log_le_log (by positivity : 0 < (25 : ℝ)^3)
      (by norm_num : (25 : ℝ)^3 ≤ (2 : ℝ)^14)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have hl := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : 0 < (25 : ℝ)))
  rw [Real.log_div ht.ne' (by norm_num : (25 : ℝ) ≠ 0)] at hl
  have hlog : Real.log (a : ℝ) = 3*Real.log t := by
    rw [← ht3, Real.log_pow]; norm_num
  have hcoef : (3 : ℝ) ≤ 14*Real.log 2 := by linarith [ExactThreshold.log_two_lower]
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ t/25-1 by linarith)
  exact ⟨h25, ht3, by nlinarith only [hl, hlog25, hlog, hm]⟩

/-- No factorial argument at or beyond 2^14 can occur in a block
of at least five composites starting strictly above that argument. -/
theorem single_factorial_arg_lt_16384_of_R13 {n x a : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (ha : 2 ≤ a) (han : a < n) (he : through n x = a.factorial) :
    a < 16384 := by
  by_contra! hbig
  let k := x+1-n
  let t := (a : ℝ)^(1/3 : ℝ)
  let L := Real.log (a : ℝ)
  let B := (Nat.log 2 x : ℝ)
  let D := (Nat.log 2 a : ℝ)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ⟨ht, ht3, hLt⟩ := tail_log_cube_root_bound hbig
  change 25 ≤ t at ht
  change t^3 = (a : ℝ) at ht3
  change L ≤ (14/25 : ℝ)*Real.log 2*t at hLt
  have ht2 : t^2 = (a : ℝ)^(2/3 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hap.le] <;> norm_num
  have hsmall : L ≤ (2/5 : ℝ)*t := by
    have hh := mul_le_mul_of_nonneg_right
      (show (14/25 : ℝ)*Real.log 2 ≤ 2/5 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ t by linarith)
    exact hLt.trans hh
  have hv := factorial_length_valuation (by omega : 1 ≤ n) (by omega : n ≤ x)
    (by omega : 0 < a) he
  have hvr : (a : ℝ) ≤ (k : ℝ)+B+D+1 := by dsimp [k, B, D]; exact_mod_cast hv
  have hval := mul_le_mul_of_nonneg_right hvr hL
  have hlogD := nat_log_two_mul_le_log (show 0 < a by omega)
  change D * Real.log 2 ≤ L at hlogD
  have hDt : D ≤ (14/25 : ℝ)*t := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hlogD, hLt]
  have hlogB := nat_log_two_mul_le_log (show 0 < x by omega)
  change B * Real.log 2 ≤ Real.log (x : ℝ) at hlogB
  have hxlog := factorial_endpoint_log_bound_of_R13 hX hx hc (by omega) han he
  rw [← ht2] at hxlog
  have hBL : B*L ≤ (469/500 : ℝ)*t^3 := by
    have q₁ := mul_le_mul_of_nonneg_left hLt hB
    have q₂ := mul_le_mul_of_nonneg_right (hlogB.trans hxlog.le)
      (show 0 ≤ (14/25 : ℝ)*t by linarith)
    nlinarith only [q₁, q₂]
  have hDL : D*L ≤ (28/125 : ℝ)*t^2 := by
    calc
      D*L ≤ ((14/25 : ℝ)*t)*((2/5 : ℝ)*t) :=
        mul_le_mul hDt hsmall hL (by linarith)
      _ = _ := by ring
  have hpow := start_pow_le_through (n := n) (x := x)
  rw [he] at hpow
  have hp : (n : ℝ)^k ≤ (a.factorial : ℝ) := by exact_mod_cast hpow
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogpow := Real.log_le_log (pow_pos hn k) hp
  rw [Real.log_pow] at hlogpow
  have hla := Real.log_le_log hap (by exact_mod_cast han.le : (a : ℝ) ≤ (n : ℝ))
  have hmass := (mul_le_mul_of_nonneg_left hla (show 0 ≤ (k : ℝ) by positivity)).trans hlogpow
  change (k : ℝ)*L ≤ Real.log (a.factorial : ℝ) at hmass
  have hf := log_factorial_upper a (by omega)
  change Real.log (a.factorial : ℝ) ≤ ((a : ℝ)+1)*L - a + 1 at hf
  have hfin : (31/500 : ℝ)*t^3 ≤ 1+2*L+(28/125 : ℝ)*t^2 := by
    rw [← ht3] at hval hf
    nlinarith only [hval, hmass, hf, hBL, hDL]
  have hh : 25*t^2 ≤ t^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have hh' : 25*t ≤ t^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
  nlinarith only [hfin, hsmall, hh, hh', ht]

end PrimeComplete.Track0
