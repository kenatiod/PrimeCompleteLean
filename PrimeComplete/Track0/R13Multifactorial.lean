import PrimeComplete.Track0.R13FactorialFinite

/-!
# Factorial products: valuation, log-mass and R13 endpoint

This extends the single-factorial proof to arbitrary multiplicities.
No bound on the number of factorial factors is assumed.
-/
namespace PrimeComplete.Track0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem factorial_list_prod_pos (as : List ℕ) : 0 < (as.map Nat.factorial).prod := by
  induction as with
  | nil => simp
  | cons b bs ih =>
    simpa only [List.map_cons, List.prod_cons] using Nat.mul_pos (Nat.factorial_pos b) ih

theorem factorial_list_head_v2_le (a : ℕ) (as : List ℕ) :
    a.factorial.factorization 2 ≤ ((a::as).map Nat.factorial).prod.factorization 2 := by
  simp only [List.map_cons, List.prod_cons,
    Nat.factorization_mul (Nat.factorial_ne_zero a) (factorial_list_prod_pos as).ne',
    Finsupp.add_apply]
  omega

theorem factorial_list_length_valuation {n x a : ℕ} {as : List ℕ}
    (hn : 1 ≤ n) (hx : n ≤ x) (ha : 0 < a)
    (he : through n x = ((a::as).map Nat.factorial).prod) :
    a ≤ (x+1-n) + Nat.log 2 x + Nat.log 2 a + 1 := by
  have hf := factorial_v2_lower a ha
  have hb := through_v2_upper hn hx
  have hv := factorial_list_head_v2_le a as
  rw [he] at hb
  omega

theorem factorial_list_endpoint_bound_of_R13 {n x a : ℕ} {as : List ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (ha : 43 ≤ a) (han : a < n) (hmax : ∀ b ∈ as, b ≤ a)
    (he : through n x = ((a::as).map Nat.factorial).prod) :
    Real.log (x : ℝ) ≤ (67/40 : ℝ)*(a : ℝ)^(2/3 : ℝ) - 27/4 + (3/2)*Real.log 2 := by
  have hn : 1 ≤ n := by omega
  have h43 : 43 ∣ through n x := by
    rw [he, prime_dvd_factorial_list (by decide : Nat.Prime 43)]
    exact ⟨a, by simp, ha⟩
  have hG : 43 ≤ G n x := le_G_of_dvd hn (by decide : Nat.Prime 43) h43
  have hg := G_prime_dvd hn (by omega : n+1 ≤ x)
  have hGa : G n x ≤ a := by
    have hd := hg.2
    rw [he, prime_dvd_factorial_list hg.1] at hd
    obtain ⟨b, hb, hgb⟩ := hd
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hgb
    · exact hgb.trans (hmax b hb)
  have hq := log_start_twice_le_of_R13 hX hn (by omega : n+3 ≤ x) (by omega : 41 < G n x)
  have h2 := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) : 0 < (x : ℝ))
    (by exact_mod_cast (show x ≤ 2*n by omega) : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))] at hl
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (G n x : ℝ))
    (by exact_mod_cast hGa : (G n x : ℝ) ≤ (a : ℝ)) (by norm_num : 0 ≤ (2/3 : ℝ))
  unfold r13BlockEnvelope at hq
  rw [show (1 / (3/2 : ℝ)) = 2/3 by norm_num] at hq
  linarith only [hq, hl, hr]

/-- Exact finite ratios, not floating-point logarithm calculations. -/
theorem factorial_ratio_small_high_kernel :
    ∀ b : Fin 216, b.val.factorial^3 ≤ 2^(20*factorialV2 b.val) := by decide +kernel

theorem factorial_ratio_small_low_kernel :
    ∀ b : Fin 43, b.val.factorial^5 ≤ 2^(22*factorialV2 b.val) := by decide +kernel

theorem factorial_log_ratio_small_high {b : ℕ} (hb : b < 216) :
    3*Real.log (b.factorial : ℝ) ≤
      20*(b.factorial.factorization 2 : ℝ)*Real.log 2 := by
  have hd := factorial_ratio_small_high_kernel ⟨b,hb⟩
  change b.factorial^3 ≤ 2^(20*factorialV2 b) at hd
  rw [factorialV2_eq] at hd
  have h := Real.log_le_log (by positivity : 0 < (b.factorial : ℝ)^3)
    (by exact_mod_cast hd : (b.factorial : ℝ)^3 ≤ (2 : ℝ)^(20*b.factorial.factorization 2))
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

theorem factorial_log_ratio_small_low {b : ℕ} (hb : b < 43) :
    5*Real.log (b.factorial : ℝ) ≤
      22*(b.factorial.factorization 2 : ℝ)*Real.log 2 := by
  have hd := factorial_ratio_small_low_kernel ⟨b,hb⟩
  change b.factorial^5 ≤ 2^(22*factorialV2 b) at hd
  rw [factorialV2_eq] at hd
  have h := Real.log_le_log (by positivity : 0 < (b.factorial : ℝ)^5)
    (by exact_mod_cast hd : (b.factorial : ℝ)^5 ≤ (2 : ℝ)^(22*b.factorial.factorization 2))
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

/-- For all b <= a, log(b!) per unit of its 2-adic valuation is at most
log a - 1/2, once a >= 216. The cases 0! and 1! are included. -/
theorem factorial_uniform_log_ratio {a b : ℕ} (ha : 216 ≤ a) (hb : b ≤ a) :
    Real.log (b.factorial : ℝ) ≤
      (b.factorial.factorization 2 : ℝ)*(Real.log (a : ℝ)-1/2) := by
  let L := Real.log (a : ℝ)
  let l := Real.log (b : ℝ)
  let v := (b.factorial.factorization 2 : ℝ)
  have hapos : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have h2 : (2/3 : ℝ) ≤ Real.log 2 := by linarith [ExactThreshold.log_two_lower]
  by_cases hsmall : b < 216
  · have hb' := factorial_log_ratio_small_high hsmall
    change 3*Real.log (b.factorial : ℝ) ≤ 20*v*Real.log 2 at hb'
    have hpow : (2 : ℝ)^15 ≤ (a : ℝ)^2 := by
      calc
        (2 : ℝ)^15 ≤ (216 : ℝ)^2 := by norm_num
        _ ≤ (a : ℝ)^2 := by gcongr; exact_mod_cast ha
    have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ)^15) hpow
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    change 15*Real.log 2 ≤ 2*L at hl
    have hc : (20/3 : ℝ)*Real.log 2 ≤ L-1/2 := by linarith only [hl,h2]
    have hm := mul_le_mul_of_nonneg_left hc hv
    change Real.log (b.factorial : ℝ) ≤ v*(L-1/2)
    linarith only [hb',hm]
  · have hb216 : 216 ≤ b := by omega
    have hbpos : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hla : l ≤ L := Real.log_le_log hbpos (by exact_mod_cast hb)
    have hlpos : 0 ≤ l := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have hlhalf : 1/2 ≤ l := by
      have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ))
        (by exact_mod_cast (show 2 ≤ b by omega) : (2 : ℝ) ≤ b)
      linarith only [h,h2]
    let t := (b : ℝ)^(1/3 : ℝ)
    obtain ⟨ht,ht3,hlt⟩ := factorial_tail_log_bound hb216
    change (6 : ℝ) ≤ t at ht
    change t^3 = (b : ℝ) at ht3
    change l ≤ (4/3 : ℝ)*Real.log 2*t at hlt
    have hlt' : l ≤ t := by
      have hm := mul_le_mul_of_nonneg_right
        (show (4/3 : ℝ)*Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ t by linarith)
      linarith only [hlt,hm]
    have hl2 : l^2 ≤ t^2 := by gcongr
    have ht2 : 6*t ≤ t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
    have ht3' : 6*t^2 ≤ t^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
    have hD := nat_log_two_mul_le_log (show 0 < b by omega)
    have hDm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Nat.log 2 b : ℝ) by positivity)
    have hDl : (Nat.log 2 b : ℝ) ≤ (3/2)*l := by
      change (Nat.log 2 b : ℝ)*Real.log 2 ≤ l at hD
      linarith only [hDm,hD]
    have hvalNat := factorial_v2_lower b (by omega)
    have hval : (b : ℝ) ≤ v+(Nat.log 2 b : ℝ)+1 := by
      dsimp [v]
      exact_mod_cast hvalNat
    have hvLower : (b : ℝ)-1-(3/2)*l ≤ v := by linarith only [hval,hDl]
    have hmass : (b : ℝ)/2 ≥ 1+l+(1+(3/2)*l)*(l-1/2) := by
      rw [← ht3]
      nlinarith only [hl2,hlt',ht2,ht3',ht]
    have hF := log_factorial_upper b (by omega)
    change Real.log (b.factorial : ℝ) ≤ ((b : ℝ)+1)*l-b+1 at hF
    have hvm := mul_le_mul_of_nonneg_right hvLower (show 0 ≤ l-1/2 by linarith)
    have hbound : Real.log (b.factorial : ℝ) ≤ v*(l-1/2) := by
      nlinarith only [hF,hmass,hvm]
    exact hbound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hla _) hv)

theorem factorial_list_log_ratio {a : ℕ} (ha : 216 ≤ a) (as : List ℕ)
    (hmax : ∀ b ∈ as, b ≤ a) :
    Real.log ((as.map Nat.factorial).prod : ℝ) ≤
      ((as.map Nat.factorial).prod.factorization 2 : ℝ)*(Real.log (a : ℝ)-1/2) := by
  induction as with
  | nil => simp
  | cons b bs ih =>
    have hb := factorial_uniform_log_ratio ha (hmax b (by simp))
    have hs := ih (fun d hd => hmax d (List.mem_cons_of_mem b hd))
    simp only [List.map_cons, List.prod_cons,
      Nat.factorization_mul (Nat.factorial_ne_zero b) (factorial_list_prod_pos bs).ne',
      Finsupp.add_apply, Nat.cast_mul, Nat.cast_add]
    rw [Real.log_mul (by exact_mod_cast Nat.factorial_ne_zero b)
      (by exact_mod_cast (factorial_list_prod_pos bs).ne')]
    nlinarith only [hb,hs]

/-- The two-pass bootstrap forces the largest remaining factorial argument
below 216, regardless of the number of factorial factors. -/
theorem factorial_product_arg_lt_216_of_R13 {n x a : ℕ} {as : List ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (han : a < n) (hmax : ∀ b ∈ as, b ≤ a)
    (he : through n x = ((a::as).map Nat.factorial).prod) :
    a < 216 := by
  by_contra! hbig
  let k := x+1-n
  let t := (a : ℝ)^(1/3 : ℝ)
  let L := Real.log (a : ℝ)
  let B := (Nat.log 2 x : ℝ)
  let D := (Nat.log 2 a : ℝ)
  let v := ((through n x).factorization 2 : ℝ)
  have hap : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a by omega))
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2half : (2/3 : ℝ) ≤ Real.log 2 := by linarith [ExactThreshold.log_two_lower]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk : 0 < (k : ℝ) := by dsimp [k]; exact_mod_cast (show 0 < x+1-n by omega)
  obtain ⟨ht,ht3,hLt⟩ := factorial_tail_log_bound hbig
  change 6 ≤ t at ht
  change t^3 = (a : ℝ) at ht3
  change L ≤ (4/3 : ℝ)*Real.log 2*t at hLt
  have ht2 : t^2 = (a : ℝ)^(2/3 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hap.le] <;> norm_num
  have hsmall : L ≤ t := by
    have hm := mul_le_mul_of_nonneg_right
      (show (4/3 : ℝ)*Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ t by linarith)
    linarith only [hLt,hm]
  have hv := factorial_list_length_valuation (by omega : 1 ≤ n) (by omega : n ≤ x)
    (by omega : 0 < a) he
  have hvr : (a : ℝ) ≤ (k : ℝ)+B+D+1 := by dsimp [k,B,D]; exact_mod_cast hv
  have hlogD := nat_log_two_mul_le_log (show 0 < a by omega)
  change D*Real.log 2 ≤ L at hlogD
  have hDt : D ≤ (4/3 : ℝ)*t := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hlogD,hLt]
  have hlogB := nat_log_two_mul_le_log (show 0 < x by omega)
  change B*Real.log 2 ≤ Real.log (x : ℝ) at hlogB
  have hxlog := factorial_list_endpoint_bound_of_R13 hX hx hc (by omega) han hmax he
  rw [← ht2] at hxlog
  have hBt : B ≤ (5/2 : ℝ)*t^2 := by
    have hcoef : (67/100 : ℝ) ≤ Real.log 2 := by linarith [ExactThreshold.log_two_lower]
    have hm := mul_le_mul_of_nonneg_left hcoef hB
    linarith only [hm,hlogB,hxlog,Real.log_two_lt_d9]
  have htth : 6*t^2 ≤ t^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)]
  have htsq : 6*t ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t by linarith)]
  have hkhalf : (a : ℝ)/2 ≤ (k : ℝ) := by
    rw [← ht3] at hvr ⊢
    nlinarith only [hvr,hDt,hBt,htth,htsq,ht]
  have hpow := start_pow_le_through (n := n) (x := x)
  have hp : (n : ℝ)^k ≤ (through n x : ℝ) := by exact_mod_cast hpow
  have hlogpow := Real.log_le_log (pow_pos hn k) hp
  rw [Real.log_pow] at hlogpow
  have hmass := factorial_list_log_ratio hbig (a::as) (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    · exact hmax b hb)
  rw [← he] at hmass
  change Real.log (through n x : ℝ) ≤ v*(L-1/2) at hmass
  have hvUpperNat := through_v2_upper (by omega : 1 ≤ n) (by omega : n ≤ x)
  have hvUpper : v ≤ (k : ℝ)+B := by
    dsimp [v,k,B]
    exact_mod_cast hvUpperNat
  have hLhalf : 1/2 ≤ L := by
    have hh := Real.log_le_log (by norm_num : 0 < (2 : ℝ))
      (by exact_mod_cast (show 2 ≤ a by omega) : (2 : ℝ) ≤ a)
    change Real.log 2 ≤ L at hh
    linarith only [hh,h2half]
  have hvalMass := mul_le_mul_of_nonneg_right hvUpper (show 0 ≤ L-1/2 by linarith)
  have hkn : (k : ℝ)*Real.log (n : ℝ) ≤ ((k : ℝ)+B)*(L-1/2) := by
    linarith only [hlogpow,hmass,hvalMass]
  have hk18 : L ≤ (k : ℝ)/18 := by
    rw [← ht3] at hkhalf
    nlinarith only [hkhalf,hsmall,htth,htsq]
  have hm := mul_le_mul_of_nonneg_right hk18 hB
  have hnlogUpper : Real.log (n : ℝ) ≤ L+B/18 := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [hkn,hm,hB,hk]
  have h2x := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hlogx := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) : 0 < (x : ℝ))
    (by exact_mod_cast (show x ≤ 2*n by omega) : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) hn.ne'] at hlogx
  have hcoef : (5/6 : ℝ)*Real.log 2 ≤ Real.log 2-1/18 := by linarith only [h2half]
  have hcoefB := mul_le_mul_of_nonneg_right hcoef hB
  have hBnew : B ≤ 6/5+(8/5)*t := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hcoefB,hlogB,hlogx,hnlogUpper,hLt]
  have hanlog : L < Real.log (n : ℝ) :=
    Real.log_lt_log hap (by exact_mod_cast han)
  have hstrict := mul_lt_mul_of_pos_left hanlog hk
  have hkv : (k : ℝ)+B < 2*B*L := by
    nlinarith only [hstrict,hkn]
  have hBL : B*L ≤ (6/5+(8/5)*t)*t := by
    exact mul_le_mul hBnew hsmall hL (by linarith)
  have hfin : (a : ℝ) < (16/5 : ℝ)*t^2+(56/15 : ℝ)*t+1 := by
    nlinarith only [hvr,hkv,hBL,hDt]
  rw [← ht3] at hfin
  nlinarith only [hfin,htth,htsq,ht]

end PrimeComplete.Track0
