import PrimeComplete.Track0.R13Factorial

/-!
# Finite single-factorial exclusion

Reapply the valuation bound after deriving that the length is at least
half the factorial argument. This lowers the analytic threshold to 216.
-/
namespace PrimeComplete.Track0

open scoped BigOperators

theorem factorial_tail_log_bound {a : ℕ} (ha : 216 ≤ a) :
    let t := (a : ℝ)^(1/3 : ℝ)
    6 ≤ t ∧ t^3 = (a : ℝ) ∧
      Real.log (a : ℝ) ≤ (4/3 : ℝ)*Real.log 2*t := by
  dsimp only
  let t := (a : ℝ)^(1/3 : ℝ)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have ht : 0 < t := Real.rpow_pos_of_pos hap _
  have ht3 : t^3 = (a : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hap.le] <;> norm_num
  have h6 : (6 : ℝ) ≤ t := by
    by_contra! h
    have hh : t^3 < (6 : ℝ)^3 := by gcongr
    rw [ht3] at hh
    have ha' : (216 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    norm_num at hh
    linarith
  have hlog6 : 3*Real.log 6 ≤ 8*Real.log 2 := by
    have h := Real.log_le_log (by positivity : 0 < (6 : ℝ)^3)
      (by norm_num : (6 : ℝ)^3 ≤ (2 : ℝ)^8)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  have hl := Real.log_le_sub_one_of_pos (div_pos ht (by norm_num : 0 < (6 : ℝ)))
  rw [Real.log_div ht.ne' (by norm_num : (6 : ℝ) ≠ 0)] at hl
  have hlog : Real.log (a : ℝ) = 3*Real.log t := by
    rw [← ht3, Real.log_pow]; norm_num
  have hcoef : (3 : ℝ) ≤ 8*Real.log 2 := by linarith [ExactThreshold.log_two_lower]
  have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ t/6-1 by linarith)
  exact ⟨h6, ht3, by nlinarith only [hl, hlog6, hlog, hm]⟩

theorem single_factorial_arg_lt_216_of_R13 {n x a : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (han : a < n) (he : through n x = a.factorial) :
    a < 216 := by
  by_contra! hbig
  let k := x+1-n
  let t := (a : ℝ)^(1/3 : ℝ)
  let L := Real.log (a : ℝ)
  let B := (Nat.log 2 x : ℝ)
  let D := (Nat.log 2 a : ℝ)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have hnlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ⟨ht, ht3, hLt⟩ := factorial_tail_log_bound hbig
  change 6 ≤ t at ht
  change t^3 = (a : ℝ) at ht3
  change L ≤ (4/3 : ℝ)*Real.log 2*t at hLt
  have ht2 : t^2 = (a : ℝ)^(2/3 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hap.le] <;> norm_num
  have hsmall : L ≤ t := by
    have hh := mul_le_mul_of_nonneg_right
      (show (4/3 : ℝ)*Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ t by linarith)
    linarith only [hLt, hh]
  have hv := factorial_length_valuation (by omega : 1 ≤ n) (by omega : n ≤ x)
    (by omega : 0 < a) he
  have hvr : (a : ℝ) ≤ (k : ℝ)+B+D+1 := by dsimp [k, B, D]; exact_mod_cast hv
  have hlogD := nat_log_two_mul_le_log (show 0 < a by omega)
  change D*Real.log 2 ≤ L at hlogD
  have hDt : D ≤ (4/3 : ℝ)*t := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hlogD, hLt]
  have hlogB := nat_log_two_mul_le_log (show 0 < x by omega)
  change B*Real.log 2 ≤ Real.log (x : ℝ) at hlogB
  have hxlog := factorial_endpoint_log_bound_of_R13 hX hx hc (by omega) han he
  rw [← ht2] at hxlog
  have hBt : B ≤ (5/2 : ℝ)*t^2 := by
    have hcoef : (67/100 : ℝ) ≤ Real.log 2 := by linarith [ExactThreshold.log_two_lower]
    have hm := mul_le_mul_of_nonneg_left hcoef hB
    linarith only [hm, hlogB, hxlog]
  have htth : 6*t^2 ≤ t^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have htsq : 6*t ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
  have hkhalf : (a : ℝ)/2 ≤ (k : ℝ) := by
    rw [← ht3] at hvr ⊢
    nlinarith only [hvr, hDt, hBt, htth, htsq, ht]
  have hpow := start_pow_le_through (n := n) (x := x)
  rw [he] at hpow
  have hp : (n : ℝ)^k ≤ (a.factorial : ℝ) := by exact_mod_cast hpow
  have hlogpow := Real.log_le_log (pow_pos hn k) hp
  rw [Real.log_pow] at hlogpow
  have hf := log_factorial_upper a (by omega)
  change Real.log (a.factorial : ℝ) ≤ ((a : ℝ)+1)*L-a+1 at hf
  have hLupper : L ≤ (a : ℝ)-1 := Real.log_le_sub_one_of_pos hap
  have hf' : Real.log (a.factorial : ℝ) ≤ (a : ℝ)*L := by linarith only [hf, hLupper]
  have hnlogUpper : Real.log (n : ℝ) ≤ 2*L := by
    apply le_of_mul_le_mul_left _ (show 0 < (a : ℝ)/2 by positivity)
    have hm := mul_le_mul_of_nonneg_right hkhalf hnlog
    nlinarith only [hm, hlogpow, hf']
  have h2x := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hlogx := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) : 0 < (x : ℝ))
    (by exact_mod_cast (show x ≤ 2*n by omega) : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) hn.ne'] at hlogx
  have hBnew : B ≤ 1+(8/3 : ℝ)*t := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hlogB, hlogx, hnlogUpper, hLt]
  have hvr' : (a : ℝ) ≤ (k : ℝ)+2+4*t := by linarith only [hvr, hBnew, hDt]
  have hval := mul_le_mul_of_nonneg_right hvr' hL
  have hla := Real.log_le_log hap (by exact_mod_cast han.le : (a : ℝ) ≤ (n : ℝ))
  have hmass := (mul_le_mul_of_nonneg_left hla (show 0 ≤ (k : ℝ) by positivity)).trans hlogpow
  change (k : ℝ)*L ≤ Real.log (a.factorial : ℝ) at hmass
  have hfin : (a : ℝ) ≤ 1+(3+4*t)*L := by nlinarith only [hval, hmass, hf]
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 3+4*t by linarith)
  rw [← ht3] at hfin
  nlinarith only [hfin, hmul, htth, htsq, ht]

/-- A computable expression for the exponent of two in a factorial. -/
def factorialV2 (a : ℕ) : ℕ := a-(Nat.digits 2 a).sum

theorem factorialV2_eq (a : ℕ) : factorialV2 a = a.factorial.factorization 2 := by
  have h := Nat.sub_one_mul_factorization_factorial (n := a) Nat.prime_two
  norm_num at h
  exact h.symm

theorem factorial_quadratic_bit_constraint {n x a : ℕ} (hn : 1 ≤ n) (hx : n ≤ x)
    (hc : CompositeInterval n x) (he : through n x = a.factorial) :
    let k := x+1-n
    k*factorialV2 a ≤ k*(k+1)+Nat.log 2 a.factorial := by
  dsimp only
  let k := x+1-n
  have h2 := composite_interval_endpoint_lt_double hx hc
  have hl := Nat.log_mono_right (b := 2) (show x ≤ n*2 by omega)
  rw [Nat.log_mul_base (by decide : 1 < 2) (by omega : n ≠ 0)] at hl
  have hv := through_v2_upper hn hx
  rw [he, ← factorialV2_eq] at hv
  have hval : factorialV2 a ≤ k+1+Nat.log 2 n := by dsimp [k]; omega
  have hp : (2^Nat.log 2 n)^k ≤ n^k := by
    gcongr
    exact Nat.pow_log_le_self 2 (by omega)
  rw [← pow_mul] at hp
  have hp' := start_pow_le_through (n := n) (x := x)
  rw [he] at hp'
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (hp.trans hp')
  have hm := Nat.mul_le_mul_left k hval
  calc
    k*factorialV2 a ≤ k*(k+1+Nat.log 2 n) := hm
    _ = k*(k+1)+Nat.log 2 n*k := by ring
    _ ≤ k*(k+1)+Nat.log 2 a.factorial := Nat.add_le_add_left hlog _

theorem factorial_R13_bit_constraints {n x a q : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (ha : 43 ≤ a) (han : a < n) (he : through n x = a.factorial)
    (hq : a^2 ≤ q^3) :
    let k := x+1-n
    factorialV2 a ≤ k+5*q/2 ∧ Nat.log 2 a.factorial < k*(5*q/2+1) := by
  dsimp only
  let k := x+1-n
  let B := 5*q/2
  have ha0 : 0 ≤ (a : ℝ) := by positivity
  have hp : ((a : ℝ)^(2/3 : ℝ))^3 = (a : ℝ)^2 := by
    rw [← Real.rpow_mul_natCast ha0] <;> norm_num
  have hr : (a : ℝ)^(2/3 : ℝ) ≤ (q : ℝ) := by
    by_contra! h
    have hh : (q : ℝ)^3 < ((a : ℝ)^(2/3 : ℝ))^3 := by gcongr
    rw [hp] at hh
    exact (not_lt_of_ge (by exact_mod_cast hq : (a : ℝ)^2 ≤ (q : ℝ)^3)) hh
  have hxlog := factorial_endpoint_log_bound_of_R13 hX hx hc ha han he
  have hb := nat_log_two_mul_le_log (show 0 < x by omega)
  have hcoef : (67/100 : ℝ) ≤ Real.log 2 := by linarith [ExactThreshold.log_two_lower]
  have hm := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ (Nat.log 2 x : ℝ) by positivity)
  have hbit : (2 : ℝ)*(Nat.log 2 x : ℝ) ≤ 5*(q : ℝ) := by linarith only [hr,hxlog,hb,hm]
  have hbitNat : 2*Nat.log 2 x ≤ 5*q := by exact_mod_cast hbit
  have hB : Nat.log 2 x ≤ B := by dsimp [B]; omega
  have hv := through_v2_upper (by omega : 1 ≤ n) (by omega : n ≤ x)
  rw [he, ← factorialV2_eq] at hv
  constructor
  · exact hv.trans (Nat.add_le_add_left hB _)
  have hxb : x < 2^(B+1) := Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega)
  have hk : 0 < k := by dsimp [k]; omega
  have hp' : x^k < (2^(B+1))^k := by gcongr
  rw [← pow_mul] at hp'
  have hmass := through_le_endpoint_pow (show n ≤ x by omega)
  rw [he] at hmass
  have h := Nat.log_lt_of_lt_pow (Nat.factorial_ne_zero a) (hmass.trans_lt hp')
  simpa [k, B, Nat.mul_comm] using h

theorem block_mono_start_for_factorial {u v k : ℕ} (h : u ≤ v) :
    block u k ≤ block v k := by
  unfold block
  apply Finset.prod_le_prod'
  intro i hi
  omega


/-- Witnesses bracketing the factorial at the only surviving (a,k) pairs.
Values outside this table are immaterial: another rejection must pass. -/
def factorialRootWitness : ℕ → ℕ → ℕ
  | 9, 5 => 11
  | 10, 5 => 18
  | 11, 5 => 31
  | 11, 6 => 16
  | 12, 5 => 52
  | 12, 6 => 25
  | 12, 7 => 14
  | 13, 5 => 88
  | 13, 6 => 40
  | 13, 7 => 22
  | 14, 5 => 152
  | 14, 6 => 64
  | 14, 7 => 33
  | 14, 8 => 19
  | 15, 5 => 263
  | 15, 6 => 102
  | 15, 7 => 50
  | 15, 8 => 29
  | 15, 9 => 18
  | 16, 10 => 17
  | 17, 5 => 811
  | 17, 6 => 263
  | 17, 8 => 62
  | 17, 9 => 37
  | 17, 10 => 24
  | 18, 5 => 1447
  | 18, 10 => 33
  | 18, 11 => 22
  | 19, 5 => 2610
  | 19, 6 => 701
  | 19, 7 => 272
  | 19, 8 => 133
  | 19, 9 => 75
  | 19, 10 => 46
  | 19, 11 => 30
  | 19, 12 => 21
  | 20, 5 => 4753
  | 20, 12 => 28
  | 21, 5 => 8741
  | 21, 12 => 38
  | 21, 13 => 27
  | 22, 5 => 16221
  | 22, 13 => 35
  | 22, 14 => 25
  | 23, 5 => 30371
  | 23, 6 => 5435
  | 23, 12 => 68
  | 23, 13 => 47
  | 23, 14 => 33
  | 23, 15 => 24
  | 25, 5 => 109174
  | 25, 16 => 30
  | 26, 5 => 209468
  | 26, 17 => 29
  | 27, 5 => 404943
  | 27, 17 => 36
  | 28, 5 => 788546
  | 29, 5 => 1546347
  | 29, 19 => 33
  | 30, 5 => 3053034
  | 30, 20 => 32
  | 31, 5 => 6067422
  | 31, 20 => 40
  | 35, 5 => 100657588
  | 37, 5 => 424372636
  | 38, 5 => 878423797
  | 39, 5 => 1827750935
  | 41, 5 => 8033148305
  | 42, 5 => 16964288242
  | _, _ => 0

def FactorialRowReject (a q v f F k : ℕ) : Prop :=
  (43 ≤ a ∧ (k+5*q/2 < v ∨ k*(5*q/2+1) ≤ f)) ∨
  k*(k+1)+f < k*v ∨
  F < block (a+1) k ∨
  (block (factorialRootWitness a k) k < F ∧
    F < block (factorialRootWitness a k + 1) k)

instance (a q v f F k : ℕ) : Decidable (FactorialRowReject a q v f F k) := by
  unfold FactorialRowReject
  infer_instance

def FactorialFiniteRow (a q v f F : ℕ) : Prop :=
  a^2 ≤ q^3 ∧ v = factorialV2 a ∧ F = a.factorial ∧ f = Nat.log 2 F ∧
    ∀ k : Fin a, 5 ≤ k.val → FactorialRowReject a q v f F k.val

instance (a q v f F : ℕ) : Decidable (FactorialFiniteRow a q v f F) := by
  unfold FactorialFiniteRow
  infer_instance

theorem factorial_row_excludes {n x a q v f F : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (ha : 2 ≤ a) (han : a < n) (he : through n x = a.factorial)
    (hrow : FactorialFiniteRow a q v f F) : False := by
  let k := x+1-n
  have hk : k < a := factorial_length_lt_arg ha han he
  have h5 : 5 ≤ k := by dsimp [k]; omega
  obtain ⟨hq, hv, hF, hf, hr⟩ := hrow
  have hreject := hr ⟨k,hk⟩ h5
  change FactorialRowReject a q v f F k at hreject
  change block n k = a.factorial at he
  have heF : block n k = F := he.trans hF.symm
  rcases hreject with h | h | h | h
  · obtain ⟨ha43, hh⟩ := h
    have hb := factorial_R13_bit_constraints hX hx hc ha43 han he hq
    change factorialV2 a ≤ k+5*q/2 ∧ Nat.log 2 a.factorial < k*(5*q/2+1) at hb
    rw [← hv, ← hF, ← hf] at hb
    omega
  · have hqbit := factorial_quadratic_bit_constraint (by omega : 1 ≤ n)
      (by omega : n ≤ x) hc he
    change k*factorialV2 a ≤ k*(k+1)+Nat.log 2 a.factorial at hqbit
    rw [← hv, ← hF, ← hf] at hqbit
    exact (not_lt_of_ge hqbit) h
  · have hm : block (a+1) k ≤ block n k :=
      block_mono_start_for_factorial (by omega)
    rw [heF] at hm
    exact (not_lt_of_ge hm) h
  · let w := factorialRootWitness a k
    change block w k < F ∧ F < block (w+1) k at h
    by_cases hn : n ≤ w
    · have hm : block n k ≤ block w k := block_mono_start_for_factorial hn
      rw [heF] at hm
      exact (not_lt_of_ge hm) h.1
    · have hm : block (w+1) k ≤ block n k := block_mono_start_for_factorial (by omega)
      rw [heF] at hm
      exact (not_lt_of_ge hm) h.2

end PrimeComplete.Track0
