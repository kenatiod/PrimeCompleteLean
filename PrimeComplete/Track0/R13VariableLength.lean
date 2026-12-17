import PrimeComplete.Track0.PrimeGrowth
import PrimeComplete.Track1.MonotoneTail
import PrimeComplete.Track1.ExactThreshold

/-!
# Track 0: variable-length exclusion bounds from R13

Only the existing cutoff-41 effective x1z hypothesis is used.
A bounded range of lengths has finitely many possible starts; this
does not give a uniform exclusion of all lengths at least five.
-/
namespace PrimeComplete.Track0

open scoped BigOperators

/-- The exact R13 upper envelope, in the notation of the block GPF. -/
noncomputable def r13BlockEnvelope (p : ℕ) : ℝ :=
  (67/20 : ℝ) * (p : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem orderPrime13_eq : orderPrime 13 = 41 :=
  ExactThreshold.orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)

/-- The prime support of any adjacent pair inside a block is contained
in the support of the block. -/
theorem prime_dvd_adjacent_pair_dvd_through {n x m p : ℕ}
    (hnm : n ≤ m) (hmx : m+1 ≤ x) (hp : p.Prime)
    (hd : p ∣ m*(m+1)) : p ∣ through n x := by
  rcases hp.dvd_mul.mp hd with h | h
  · exact (prime_dvd_through_iff hp).mpr ⟨m, hnm, by omega, h⟩
  · exact (prime_dvd_through_iff hp).mpr ⟨m+1, by omega, hmx, h⟩

theorem adjacent_pair_gpf_le_G {n x m : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hmx : m+1 ≤ x) :
    _root_.Track1.greatestPrimeFactor (m*(m+1)) ≤ G n x := by
  have hprod : 1 < m*(m+1) := by
    calc
      1 < 1*2 := by decide
      _ ≤ m*(m+1) := Nat.mul_le_mul (by omega) (by omega)
  exact le_G_of_dvd hn (_root_.Track1.greatestPrimeFactor_prime hprod)
    (prime_dvd_adjacent_pair_dvd_through hnm hmx
      (_root_.Track1.greatestPrimeFactor_prime hprod)
      _root_.Track1.greatestPrimeFactor_dvd)

/-- A block GPF occurs in at least one of its adjacent pairs. -/
theorem exists_adjacent_pair_gpf_eq_G {n x : ℕ}
    (hn : 1 ≤ n) (hx : n+1 ≤ x) :
    ∃ m : ℕ, n ≤ m ∧ m+1 ≤ x ∧
      _root_.Track1.greatestPrimeFactor (m*(m+1)) = G n x := by
  obtain ⟨hp, hd⟩ := G_prime_dvd hn hx
  obtain ⟨j, hjn, hjx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
  have witness {m : ℕ} (hmn : n ≤ m) (hmx : m+1 ≤ x)
      (hdiv : G n x ∣ m*(m+1)) :
      _root_.Track1.greatestPrimeFactor (m*(m+1)) = G n x := by
    apply le_antisymm (adjacent_pair_gpf_le_G hn hmn hmx)
    have hmpos : 0 < m := by omega
    exact _root_.Track1.le_greatestPrimeFactor
      (Nat.ne_of_gt (Nat.mul_pos hmpos (Nat.succ_pos m))) hp hdiv
  by_cases hj : j+1 ≤ x
  · exact ⟨j, hjn, hj, witness hjn hj (hp.dvd_mul.mpr (Or.inl hdj))⟩
  · have hm : n ≤ j-1 := by omega
    have hmx : j-1+1 ≤ x := by omega
    refine ⟨j-1, hm, hmx, witness hm hmx ?_⟩
    apply hp.dvd_mul.mpr
    right
    rwa [show j-1+1 = j by omega]

/-- Applies even to a block that is not prime-complete or composite. -/
theorem log_start_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hn : 1 ≤ n) (hx : n+1 ≤ x) (hP : 41 < G n x) :
    Real.log (n : ℝ) ≤ r13BlockEnvelope (G n x) := by
  obtain ⟨m, hnm, _, hg⟩ := exists_adjacent_pair_gpf_eq_G hn hx
  have hu := hX m (by omega) (by rw [hg, orderPrime13_eq]; exact hP)
  rw [hg] at hu
  exact (Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    (by exact_mod_cast hnm)).trans hu

theorem log_endpoint_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+1 ≤ x) (hc : CompositeInterval n x) (hP : 41 < G n x) :
    Real.log (x : ℝ) ≤ r13BlockEnvelope (G n x) + Real.log 2 := by
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  have h2 := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hxn : x ≤ 2*n := by omega
  calc
    Real.log (x : ℝ) ≤ Real.log (2*(n : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < x by omega))
        (by exact_mod_cast hxn)
    _ = Real.log 2 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))
    _ ≤ _ := by linarith [log_start_le_of_R13 hX hn hx hP]

theorem through_pos_of_positive_start {n x : ℕ} (hn : 1 ≤ n) :
    0 < through n x := by
  unfold through block
  exact Finset.prod_pos (fun i _ => by omega)

theorem through_le_endpoint_pow {n x : ℕ} (hnx : n ≤ x) :
    through n x ≤ x^(x+1-n) := by
  unfold through block
  calc
    (∏ i ∈ Finset.range (x+1-n), (n+i)) ≤
        ∏ _i ∈ Finset.range (x+1-n), x := by
      apply Finset.prod_le_prod'
      intro i hi
      have := Finset.mem_range.mp hi
      omega
    _ = _ := by simp

theorem primorial_G_dvd_through_of_pc {n x : ℕ}
    (hn : 1 ≤ n) (hx : n+1 ≤ x) (hpc : PC (through n x)) :
    _root_.primorial (G n x) ∣ through n x := by
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primesLE.mp hp).2.prime
  · intro p hp
    exact dvd_of_prime_le_G_of_pc hn hx hpc
      (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hp).1

theorem pc_theta_mass {n x : ℕ}
    (hn : 1 ≤ n) (hx : n+1 ≤ x) (hpc : PC (through n x)) :
    Chebyshev.theta (G n x : ℝ) ≤
      ((x+1-n : ℕ) : ℝ) * Real.log (x : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hpos := through_pos_of_positive_start (x := x) hn
  calc
    Real.log (_root_.primorial (G n x) : ℝ) ≤ Real.log (through n x : ℝ) :=
      Real.log_le_log (by exact_mod_cast primorial_pos (G n x))
        (by exact_mod_cast Nat.le_of_dvd hpos (primorial_G_dvd_through_of_pc hn hx hpc))
    _ ≤ Real.log ((x : ℝ)^(x+1-n)) :=
      Real.log_le_log (by exact_mod_cast hpos)
        (by exact_mod_cast through_le_endpoint_pow (show n ≤ x by omega))
    _ = _ := by rw [Real.log_pow]

/-- The variable-length separation inequality, with exactly the R13 hypothesis. -/
theorem pc_theta_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+1 ≤ x) (hc : CompositeInterval n x)
    (hpc : PC (through n x)) (hP : 41 < G n x) :
    Chebyshev.theta (G n x : ℝ) ≤
      ((x+1-n : ℕ) : ℝ) * (r13BlockEnvelope (G n x) + Real.log 2) := by
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  exact (pc_theta_mass hn hx hpc).trans
    (mul_le_mul_of_nonneg_left (log_endpoint_le_of_R13 hX hx hc hP) (by positivity))

/-- A sharper, factorial-sensitive necessary inequality. -/
theorem pc_binomial_mass_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (hpc : PC (through n x)) (hP : 41 < G n x) :
    Chebyshev.theta (G n x : ℝ) - Chebyshev.theta ((x+1-n : ℕ) : ℝ) ≤
      ((x+1-n : ℕ) : ℝ) * (r13BlockEnvelope (G n x) + Real.log 2) -
      Real.log ((x+1-n : ℕ).factorial : ℝ) := by
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  let k := x+1-n
  have hk : 5 ≤ k := by dsimp [k]; omega
  have he : n+k-1 = x := by dsimp [k]; omega
  have hc' : CompositeInterval n (n+k-1) := by rw [he]; exact hc
  have hG := (basic_composite_restrictions_proved n k hk hc').2.1
  have hb : PC (block n k) := hpc
  have hm := pc_binomial_theta_mass hn (by omega : 2 ≤ k) hb hG.le
  rw [he] at hm
  change Chebyshev.theta (G n x : ℝ) - Chebyshev.theta (k : ℝ) ≤ _
  exact hm.trans ((log_choose_le_factorial_mass (by omega : 0 < k)
    (by dsimp [k]; omega : k ≤ x)).trans
    (sub_le_sub_right (mul_le_mul_of_nonneg_left
      (log_endpoint_le_of_R13 hX (by omega) hc hP) (by positivity)) _))

/-- An explicit analytic tail bound, using only the already established
Mathlib Chebyshev inequality and its monotone error bound. -/
theorem theta_half_ge_16384 {p : ℕ} (hp : 16384 ≤ p) :
    (p : ℝ)/2 ≤ Chebyshev.theta (p : ℝ) := by
  have hl : Real.log (16384 : ℝ) = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = (2 : ℝ)^ (14 : ℕ) by norm_num, Real.log_pow] <;> norm_num
  have hs : Real.sqrt (16384 : ℝ) = 128 := by
    rw [show (16384 : ℝ) = (128 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : (1/2 : ℝ) ≤ Real.log 2 - mathlibThetaError 16384 := by
    unfold mathlibThetaError
    rw [hl, hs]
    linarith [ExactThreshold.log_two_lower]
  have he : Real.exp 2 ≤ (16384 : ℝ) := by
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    calc
      Real.exp 1 * Real.exp 1 ≤ (3 : ℝ)*3 :=
        mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
          (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have hpr : (16384 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha := mathlibThetaError_antitone
    (show (16384 : ℝ) ∈ Set.Ici (Real.exp 2) from he)
    (show (p : ℝ) ∈ Set.Ici (Real.exp 2) from he.trans hpr) hpr
  have hratio := mathlibThetaError_lower_bound (show 0 < p by omega)
  have hh : (1/2 : ℝ) ≤ Chebyshev.theta (p : ℝ) / (p : ℝ) := by linarith
  have hh' := (le_div_iff₀ (by exact_mod_cast (show 0 < p by omega))).mp hh
  linarith

/-- The bound is strict, exact-integer form of P < (6.7 k)^3.
No additional assumption for P ≤ 41 is needed, since the small-P
case is below the cubic threshold for every k ≥ 5. -/
theorem pc_G_cube_bound_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x) (hpc : PC (through n x)) :
    1000 * G n x < 300763 * (x+1-n)^3 := by
  let k := x+1-n
  let p := G n x
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hkr : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hreal : (p : ℝ) < ((67/10 : ℝ)*(k : ℝ))^3 := by
    by_cases hp : 16384 ≤ p
    · have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hmass := pc_theta_le_of_R13 hX (by omega) hc hpc
        (show 41 < G n x by change 41 < p; omega)
      change Chebyshev.theta (p : ℝ) ≤
        (k : ℝ)*(r13BlockEnvelope p + Real.log 2) at hmass
      have hlo := theta_half_ge_16384 hp
      have hupper : r13BlockEnvelope p + Real.log 2 <
          (67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ) := by
        unfold r13BlockEnvelope
        rw [show (1 / (3/2 : ℝ)) = 2/3 by norm_num]
        linarith [Real.log_two_lt_d9]
      have hmul := mul_lt_mul_of_pos_left hupper
        (show 0 < (k : ℝ) by exact_mod_cast (show 0 < k by omega))
      have hfin : (p : ℝ)/2 < (k : ℝ)*((67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ)) :=
        lt_of_le_of_lt (hlo.trans hmass) hmul
      let t := (p : ℝ)^(1/3 : ℝ)
      have ht : 0 < t := Real.rpow_pos_of_pos hpos _
      have ht2 : t^2 = (p : ℝ)^(2/3 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      have ht3 : t^3 = (p : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      rw [← ht2, ← ht3] at hfin
      have hfin' : t*t^2 < ((67/10 : ℝ)*(k : ℝ))*t^2 := by nlinarith only [hfin]
      have htlt : t < (67/10 : ℝ)*(k : ℝ) := by
        by_contra! hnot
        have hle := mul_le_mul_of_nonneg_right hnot (sq_nonneg t)
        exact (not_lt_of_ge hle) hfin'
      calc
        (p : ℝ) = t^3 := ht3.symm
        _ < ((67/10 : ℝ)*(k : ℝ))^3 := by gcongr
    · have hsmall : (p : ℝ) < 16384 := by exact_mod_cast (show p < 16384 by omega)
      have hlarge : ((67/10 : ℝ)*5)^3 ≤ ((67/10 : ℝ)*(k : ℝ))^3 := by gcongr
      exact hsmall.trans (lt_of_lt_of_le (by norm_num) hlarge)
  have hscaled : (1000 : ℝ)*(p : ℝ) < (300763 : ℝ)*(k : ℝ)^3 := by
    calc
      (1000 : ℝ)*(p : ℝ) < (1000 : ℝ)*((67/10 : ℝ)*(k : ℝ))^3 :=
        mul_lt_mul_of_pos_left hreal (by norm_num)
      _ = _ := by ring
  change 1000*p < 300763*k^3
  exact_mod_cast hscaled

/-- Conditional finiteness for a bounded range of lengths, with no
numerical upper bound on the start assumed. Størmer covers small GPFs
including all GPFs at or below the R13 cutoff. -/
theorem bounded_length_starts_finite_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) (K : ℕ) :
    {n : ℕ | ∃ x : ℕ, n+4 ≤ x ∧ x+1-n ≤ K ∧
      CompositeInterval n x ∧ PC (through n x)}.Finite := by
  let B := 301*K^3
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B+1)
  let r := Nat.count Nat.Prime q
  have he : Nat.nth Nat.Prime r = q := Nat.nth_count hqp
  apply (smoothPairs_finite r).subset
  rintro n ⟨x, hx, hk, hc, hpc⟩
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  have hcube := pc_G_cube_bound_of_R13 hX hx hc hpc
  have hpow : (x+1-n)^3 ≤ K^3 := by gcongr
  have hscaled := hcube.trans_le (Nat.mul_le_mul_left 300763 hpow)
  have hG : G n x ≤ B := by dsimp [B]; omega
  apply smoothPairs_iff.mpr
  intro s hs hd
  apply mem_primeSupport.mpr
  refine ⟨?_, hs⟩
  rw [he]
  have hsG : s ≤ G n x := le_G_of_dvd hn hs
    (prime_dvd_adjacent_pair_dvd_through (n := n) (x := x) (m := n)
      (le_refl n) (by omega) hs hd)
  omega

/-- Whole-gap exclusion: a single initial GPF comparison can rule out
all endpoints of all lengths in the remaining prime gap. This is a
sufficient condition, not a universal claim about the comparison. -/
theorem forced_cross_of_R13_cube
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    {n q : ℕ} (he : Eligible n q)
    (hbig : 300763*(q-n)^3 ≤ 1000*G n (n+4)) :
    ∃ t ≤ q, q ≤ run n q t := by
  have hn := eligible_positive he
  apply (crossing_iff_no_candidate hn).mpr
  rintro ⟨u, hu⟩
  have hc := (compositeInterval_iff he.1 he.2.1 (by have := hu.1; omega)).mpr hu.2.1
  have hcube := pc_G_cube_bound_of_R13 hX hu.1 hc hu.2.2
  have hG := G_mono hn hu.1
  have hlen : u+1-n ≤ q-n := by have := hu.2.1; omega
  have hpows : (u+1-n)^3 ≤ (q-n)^3 := by gcongr
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 300763 hpows).trans
    (hbig.trans (Nat.mul_le_mul_left 1000 hG)))) hcube

/-! ## Quadratic amplification

Use the existing four-factor identity, without assuming that the
four-term subblock is itself prime-complete. The GPF of the entire
block is present in a four-term subblock and survives the map V.
-/

/-- A four-term subblock containing a carrier of G yields a
quadratic-sized consecutive pair with the same GPF. -/
theorem exists_four_pair_gpf_eq_G {n x : ℕ}
    (hn : 1 ≤ n) (hx : n+3 ≤ x) :
    ∃ s : ℕ, n ≤ s ∧ s+3 ≤ x ∧ 0 < V s ∧
      _root_.Track1.greatestPrimeFactor (V s*(V s+1)) = G n x := by
  obtain ⟨hp, hd⟩ := G_prime_dvd hn (by omega : n+1 ≤ x)
  obtain ⟨j, hjn, hjx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
  let s := min j (x-3)
  have hsn : n ≤ s := le_min hjn (by omega)
  have hsx : s+3 ≤ x := by
    have := min_le_right j (x-3)
    change s ≤ x-3 at this
    omega
  have hsj : s ≤ j := min_le_left _ _
  have hjs : j ≤ s+3 := by
    by_cases h : j ≤ x-3
    · simp [s, min_eq_left h]
    · rw [show s = x-3 from min_eq_right (by omega)]
      omega
  have hdiv : G n x ∣ block s 4 :=
    (prime_dvd_block_iff hp).mpr
      ⟨j-s, by omega, by rwa [show s+(j-s) = j by omega]⟩
  have hdivV : G n x ∣ V s*(V s+1) := by
    apply (four_pair_support (V s) _ hp).mp
    rwa [← m4_identity]
  have hV : 0 < V s := by
    by_contra! h
    have hmul := two_mul_V s
    have hpos : 0 < s*(s+3) := Nat.mul_pos (by omega) (by omega)
    omega
  have hprod : 1 < V s*(V s+1) := by
    calc
      1 < 1*2 := by decide
      _ ≤ V s*(V s+1) := Nat.mul_le_mul (by omega) (by omega)
  let P := _root_.Track1.greatestPrimeFactor (V s*(V s+1))
  have hP : P.Prime := _root_.Track1.greatestPrimeFactor_prime hprod
  have hdP : P ∣ block s 4 := by
    rw [m4_identity]
    exact (four_pair_support (V s) P hP).mpr _root_.Track1.greatestPrimeFactor_dvd
  obtain ⟨i, hi, hdi⟩ := (prime_dvd_block_iff hP).mp hdP
  refine ⟨s, hsn, hsx, hV, le_antisymm ?_ ?_⟩
  · exact le_G_of_dvd hn hP
      ((prime_dvd_through_iff hP).mpr ⟨s+i, by omega, by omega, hdi⟩)
  · exact _root_.Track1.le_greatestPrimeFactor
      (Nat.ne_of_gt (Nat.mul_pos hV (Nat.succ_pos _))) hp hdivV

theorem log_start_twice_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hn : 1 ≤ n) (hx : n+3 ≤ x) (hP : 41 < G n x) :
    2 * Real.log (n : ℝ) ≤ r13BlockEnvelope (G n x) + Real.log 2 := by
  obtain ⟨s, hsn, _, hV, hg⟩ := exists_four_pair_gpf_eq_G hn hx
  have hupper := hX (V s) hV (by rw [hg, orderPrime13_eq]; exact hP)
  rw [hg] at hupper
  have hupper' : Real.log (V s : ℝ) ≤ r13BlockEnvelope (G n x) := hupper
  have hmul : n*n ≤ 2*V s := by
    rw [two_mul_V]
    exact Nat.mul_le_mul hsn (by omega)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hVr : 0 < (V s : ℝ) := by exact_mod_cast hV
  have hsq : (n : ℝ)^2 ≤ 2*(V s : ℝ) := by
    rw [pow_two]
    exact_mod_cast hmul
  have hl := Real.log_le_log (pow_pos hnr 2) hsq
  rw [Real.log_pow, Real.log_mul (by norm_num) hVr.ne'] at hl
  norm_num at hl
  linarith only [hl, hupper']

theorem pc_theta_le_quadratic_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x)
    (hpc : PC (through n x)) (hP : 41 < G n x) :
    Chebyshev.theta (G n x : ℝ) ≤
      (((x+1-n : ℕ) : ℝ)/2) * (r13BlockEnvelope (G n x) + 3*Real.log 2) := by
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  have h2 := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hxn : x ≤ 2*n := by omega
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) :
      0 < (x : ℝ)) (by exact_mod_cast hxn : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))] at hl
  have hq := log_start_twice_le_of_R13 hX hn (by omega) hP
  have hlog : Real.log (x : ℝ) ≤
      (r13BlockEnvelope (G n x) + 3*Real.log 2)/2 := by linarith
  calc
    Chebyshev.theta (G n x : ℝ) ≤ ((x+1-n : ℕ) : ℝ) * Real.log (x : ℝ) :=
      pc_theta_mass hn (by omega) hpc
    _ ≤ ((x+1-n : ℕ) : ℝ) * ((r13BlockEnvelope (G n x) + 3*Real.log 2)/2) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

theorem theta_two_fifths_ge_4096 {p : ℕ} (hp : 4096 ≤ p) :
    (2/5 : ℝ)*(p : ℝ) ≤ Chebyshev.theta (p : ℝ) := by
  have hl : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = (2 : ℝ)^ (12 : ℕ) by norm_num, Real.log_pow] <;> norm_num
  have hs : Real.sqrt (4096 : ℝ) = 64 := by
    rw [show (4096 : ℝ) = (64 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb : (2/5 : ℝ) ≤ Real.log 2 - mathlibThetaError 4096 := by
    unfold mathlibThetaError
    rw [hl, hs]
    linarith [ExactThreshold.log_two_lower]
  have he : Real.exp 2 ≤ (4096 : ℝ) := by
    rw [show (2 : ℝ) = 1+1 by norm_num, Real.exp_add]
    calc
      Real.exp 1 * Real.exp 1 ≤ (3 : ℝ)*3 :=
        mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
          (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have hpr : (4096 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha := mathlibThetaError_antitone
    (show (4096 : ℝ) ∈ Set.Ici (Real.exp 2) from he)
    (show (p : ℝ) ∈ Set.Ici (Real.exp 2) from he.trans hpr) hpr
  have hratio := mathlibThetaError_lower_bound (show 0 < p by omega)
  have hh : (2/5 : ℝ) ≤ Chebyshev.theta (p : ℝ) / (p : ℝ) := by linarith
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < p by omega))).mp hh

/-- Improved exact integer cubic bound P < (67k/16)^3, with the
same R13 hypothesis as the linear-sized pair bound. -/
theorem pc_G_quadratic_cube_bound_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+4 ≤ x) (hc : CompositeInterval n x) (hpc : PC (through n x)) :
    4096*G n x < 300763*(x+1-n)^3 := by
  let k := x+1-n
  let p := G n x
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hkr : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hreal : (p : ℝ) < ((67/16 : ℝ)*(k : ℝ))^3 := by
    by_cases hp : 4096 ≤ p
    · have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hmass := pc_theta_le_quadratic_of_R13 hX hx hc hpc
        (show 41 < G n x by change 41 < p; omega)
      change Chebyshev.theta (p : ℝ) ≤
        ((k : ℝ)/2)*(r13BlockEnvelope p + 3*Real.log 2) at hmass
      have hlo := theta_two_fifths_ge_4096 hp
      have hupper : r13BlockEnvelope p + 3*Real.log 2 <
          (67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ) := by
        unfold r13BlockEnvelope
        rw [show (1 / (3/2 : ℝ)) = 2/3 by norm_num]
        linarith [Real.log_two_lt_d9]
      have hmul := mul_lt_mul_of_pos_left hupper
        (show 0 < (k : ℝ)/2 by linarith)
      have hfin : (2/5 : ℝ)*(p : ℝ) < ((k : ℝ)/2)*((67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ)) :=
        lt_of_le_of_lt (hlo.trans hmass) hmul
      let t := (p : ℝ)^(1/3 : ℝ)
      have ht : 0 < t := Real.rpow_pos_of_pos hpos _
      have ht2 : t^2 = (p : ℝ)^(2/3 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      have ht3 : t^3 = (p : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      rw [← ht2, ← ht3] at hfin
      have hfin' : t*t^2 < ((67/16 : ℝ)*(k : ℝ))*t^2 := by nlinarith only [hfin]
      have htlt : t < (67/16 : ℝ)*(k : ℝ) := by
        by_contra! hnot
        have hle := mul_le_mul_of_nonneg_right hnot (sq_nonneg t)
        exact (not_lt_of_ge hle) hfin'
      calc
        (p : ℝ) = t^3 := ht3.symm
        _ < ((67/16 : ℝ)*(k : ℝ))^3 := by gcongr
    · have hsmall : (p : ℝ) < 4096 := by exact_mod_cast (show p < 4096 by omega)
      have hlarge : ((67/16 : ℝ)*5)^3 ≤ ((67/16 : ℝ)*(k : ℝ))^3 := by gcongr
      exact hsmall.trans (lt_of_lt_of_le (by norm_num) hlarge)
  have hscaled : (4096 : ℝ)*(p : ℝ) < (300763 : ℝ)*(k : ℝ)^3 := by
    calc
      (4096 : ℝ)*(p : ℝ) < (4096 : ℝ)*((67/16 : ℝ)*(k : ℝ))^3 :=
        mul_lt_mul_of_pos_left hreal (by norm_num)
      _ = _ := by ring
  change 4096*p < 300763*k^3
  exact_mod_cast hscaled

theorem forced_cross_of_R13_quadratic_cube
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    {n q : ℕ} (he : Eligible n q)
    (hbig : 300763*(q-n)^3 ≤ 4096*G n (n+4)) :
    ∃ t ≤ q, q ≤ run n q t := by
  have hn := eligible_positive he
  apply (crossing_iff_no_candidate hn).mpr
  rintro ⟨u, hu⟩
  have hc := (compositeInterval_iff he.1 he.2.1 (by have := hu.1; omega)).mpr hu.2.1
  have hcube := pc_G_quadratic_cube_bound_of_R13 hX hu.1 hc hu.2.2
  have hG := G_mono hn hu.1
  have hlen : u+1-n ≤ q-n := by have := hu.2.1; omega
  have hpows : (u+1-n)^3 ≤ (q-n)^3 := by gcongr
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 300763 hpows).trans
    (hbig.trans (Nat.mul_le_mul_left 4096 hG)))) hcube

/-! ## Cubic amplification preserving the carrier

Claude's five-position identity can be used at step one or two.
For length at least nine we can retain the entire block GPF, so no
additional small-GPF smooth-pair bound is required.
-/

/-- Choose a cubic identity window containing a prescribed carrier. -/
theorem cubic_carrier_window {n x j : ℕ}
    (hx : n+8 ≤ x) (hjn : n ≤ j) (hjx : j ≤ x) :
    ∃ s d : ℕ, n ≤ s ∧ s+4*d ≤ x ∧
      ((d = 1 ∧ s%4 ≠ 2) ∨ (d = 2 ∧ s%4 = 2)) ∧
      (j = s ∨ j = s+d ∨ j = s+3*d ∨ j = s+4*d) := by
  by_cases hr : j%4 = 2
  · by_cases hleft : j = n
    · refine ⟨j, 2, ?_, ?_, ?_, ?_⟩ <;> omega
    · by_cases hright : j = x
      · refine ⟨j-8, 2, ?_, ?_, ?_, ?_⟩ <;> omega
      · by_cases hroom : j+3 ≤ x
        · refine ⟨j-1, 1, ?_, ?_, ?_, ?_⟩ <;> omega
        · refine ⟨j-3, 1, ?_, ?_, ?_, ?_⟩ <;> omega
  · by_cases hroom : j+4 ≤ x
    · refine ⟨j, 1, ?_, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨j-4, 1, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Both cubic polynomials divide by the same constant. -/
theorem cubic_normalization {s d : ℕ} (hs : 0 < s)
    (hcase : (d = 1 ∧ s%4 ≠ 2) ∨ (d = 2 ∧ s%4 = 2)) :
    ∃ m : ℕ, 0 < m ∧ 0 < 4*d^3 ∧ 4*d^3 ≤ 32 ∧
      4*d^3*m = s*(s+3*d)^2 ∧
      4*d^3*(m+1) = (s+d)^2*(s+4*d) := by
  have hc : 0 < 4*d^3 ∧ 4*d^3 ≤ 32 := by
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hdvd : 4*d^3 ∣ s*(s+3*d)^2 := by
    rcases hcase with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · by_cases he : s%4 = 0
      · refine ⟨(s/4)*(s+3)^2, ?_⟩
        have h : s = 4*(s/4) := by omega
        calc
          s*(s+3*1)^2 = (4*(s/4))*(s+3)^2 := by
            change s*(s+3)^2 = _
            exact congrArg (fun a : ℕ => a*(s+3)^2) h
          _ = _ := by ring
      · have h : s+3 = 2*((s+3)/2) := by omega
        refine ⟨s*((s+3)/2)^2, ?_⟩
        calc
          s*(s+3*1)^2 = s*(2*((s+3)/2))^2 := by
            change s*(s+3)^2 = _
            exact congrArg (fun a : ℕ => s*a^2) h
          _ = _ := by ring
    · have h1 : s = 2*(s/2) := by omega
      have h2 : s+6 = 4*((s+6)/4) := by omega
      refine ⟨(s/2)*((s+6)/4)^2, ?_⟩
      calc
        s*(s+3*2)^2 = (2*(s/2))*(4*((s+6)/4))^2 := by
          change s*(s+6)^2 = _
          exact congrArg₂ (fun a b : ℕ => a*b^2) h1 h2
        _ = _ := by ring
  obtain ⟨m, hm⟩ := hdvd
  have hmpos : 0 < m := by
    by_contra! h
    have he : m = 0 := by omega
    have hpos : 0 < s*(s+3*d)^2 := Nat.mul_pos hs (pow_pos (by omega) 2)
    rw [hm, he, mul_zero] at hpos
    omega
  refine ⟨m, hmpos, hc.1, hc.2, hm.symm, ?_⟩
  symm
  calc
    (s+d)^2*(s+4*d) = s*(s+3*d)^2 + 4*d^3 := by ring
    _ = _ := by rw [hm]; ring

/-- A cubically sized consecutive pair with exactly the block GPF. -/
set_option maxHeartbeats 2000000 in
theorem exists_cubic_pair_gpf_eq_G {n x : ℕ}
    (hn : 1 ≤ n) (hx : n+8 ≤ x) (hP : 41 < G n x) :
    ∃ m : ℕ, 0 < m ∧ n^3 ≤ 32*m ∧
      _root_.Track1.greatestPrimeFactor (m*(m+1)) = G n x := by
  obtain ⟨hp, hd⟩ := G_prime_dvd hn (by omega : n+1 ≤ x)
  obtain ⟨j, hjn, hjx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
  obtain ⟨s, d, hsn, hsx, hcase, hcarrier⟩ := cubic_carrier_window hx hjn hjx
  obtain ⟨m, hm, hcpos, hcl, hA, hB⟩ :=
    cubic_normalization (by omega : 0 < s) hcase
  have hnot : ¬ G n x ∣ 4*d^3 := by
    intro h
    have hl := Nat.le_of_dvd hcpos h
    omega
  have hdAB : G n x ∣ s*(s+3*d)^2 ∨ G n x ∣ (s+d)^2*(s+4*d) := by
    simp only [pow_two, hp.dvd_mul]
    rcases hcarrier with h | h | h | h <;> rw [h] at hdj <;> tauto
  have hdiv : G n x ∣ m*(m+1) := by
    apply hp.dvd_mul.mpr
    rcases hdAB with h | h
    · rw [← hA] at h
      exact Or.inl ((hp.dvd_mul.mp h).resolve_left hnot)
    · rw [← hB] at h
      exact Or.inr ((hp.dvd_mul.mp h).resolve_left hnot)
  have hprod : 1 < m*(m+1) := by
    calc
      1 < 1*2 := by decide
      _ ≤ m*(m+1) := Nat.mul_le_mul (by omega) (by omega)
  let q := _root_.Track1.greatestPrimeFactor (m*(m+1))
  have hq : q.Prime := _root_.Track1.greatestPrimeFactor_prime hprod
  have hqdiv : q ∣ m*(m+1) := _root_.Track1.greatestPrimeFactor_dvd
  have hqd : q ∣ s*(s+3*d)^2 ∨ q ∣ (s+d)^2*(s+4*d) := by
    rcases hq.dvd_mul.mp hqdiv with h | h
    · left
      rw [← hA]
      exact hq.dvd_mul.mpr (Or.inr h)
    · right
      rw [← hB]
      exact hq.dvd_mul.mpr (Or.inr h)
  have hfactor : q ∣ s ∨ q ∣ s+d ∨ q ∣ s+3*d ∨ q ∣ s+4*d := by
    rcases hqd with ha | hb
    · rcases hq.dvd_mul.mp ha with h | h
      · exact Or.inl h
      · rw [pow_two] at h
        rcases hq.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
    · rcases hq.dvd_mul.mp hb with h | h
      · rw [pow_two] at h
        rcases hq.dvd_mul.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  have hqG : q ≤ G n x := by
    apply le_G_of_dvd hn hq
    apply (prime_dvd_through_iff hq).mpr
    rcases hfactor with h | h | h | h
    · exact ⟨s, hsn, by omega, h⟩
    · exact ⟨s+d, by omega, by omega, h⟩
    · exact ⟨s+3*d, by omega, by omega, h⟩
    · exact ⟨s+4*d, by omega, hsx, h⟩
  have hmass : n^3 ≤ 32*m := by
    calc
      n^3 = n*n^2 := by ring
      _ ≤ s*(s+3*d)^2 := Nat.mul_le_mul hsn (by gcongr <;> omega)
      _ = 4*d^3*m := hA.symm
      _ ≤ 32*m := Nat.mul_le_mul_right m hcl
  exact ⟨m, hm, hmass, le_antisymm hqG
    (_root_.Track1.le_greatestPrimeFactor
      (Nat.ne_of_gt (Nat.mul_pos hm (Nat.succ_pos _))) hp hdiv)⟩

theorem log_start_thrice_le_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hn : 1 ≤ n) (hx : n+8 ≤ x) (hP : 41 < G n x) :
    3 * Real.log (n : ℝ) ≤ r13BlockEnvelope (G n x) + 5*Real.log 2 := by
  obtain ⟨m, hm, hmass, hg⟩ := exists_cubic_pair_gpf_eq_G hn hx hP
  have hupper := hX m hm (by rw [hg, orderPrime13_eq]; exact hP)
  rw [hg] at hupper
  have hu : Real.log (m : ℝ) ≤ r13BlockEnvelope (G n x) := hupper
  have hnr : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpow : (n : ℝ)^3 ≤ 32*(m : ℝ) := by exact_mod_cast hmass
  have hl := Real.log_le_log (pow_pos hnr 3) hpow
  rw [Real.log_pow, Real.log_mul (by norm_num) hmr.ne'] at hl
  have he : Real.log (32 : ℝ) = 5*Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ)^ (5 : ℕ) by norm_num, Real.log_pow] <;> norm_num
  rw [he] at hl
  norm_num at hl
  linarith only [hl, hu]

theorem pc_theta_le_cubic_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+8 ≤ x) (hc : CompositeInterval n x)
    (hpc : PC (through n x)) (hP : 41 < G n x) :
    Chebyshev.theta (G n x : ℝ) ≤
      (((x+1-n : ℕ) : ℝ)/3) * (r13BlockEnvelope (G n x) + 8*Real.log 2) := by
  have hn : 1 ≤ n := by have := (hc n le_rfl (by omega)).1; omega
  have h2 := composite_interval_endpoint_lt_double (by omega : n ≤ x) hc
  have hxn : x ≤ 2*n := by omega
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < x by omega) :
      0 < (x : ℝ)) (by exact_mod_cast hxn : (x : ℝ) ≤ 2*(n : ℝ))
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))] at hl
  have hq := log_start_thrice_le_of_R13 hX hn hx hP
  have hlog : Real.log (x : ℝ) ≤
      (r13BlockEnvelope (G n x) + 8*Real.log 2)/3 := by linarith
  calc
    Chebyshev.theta (G n x : ℝ) ≤ ((x+1-n : ℕ) : ℝ) * Real.log (x : ℝ) :=
      pc_theta_mass hn (by omega) hpc
    _ ≤ ((x+1-n : ℕ) : ℝ) * ((r13BlockEnvelope (G n x) + 8*Real.log 2)/3) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

theorem pc_G_cubic_cube_bound_of_R13 {n x : ℕ}
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (hx : n+8 ≤ x) (hc : CompositeInterval n x) (hpc : PC (through n x)) :
    13824*G n x < 300763*(x+1-n)^3 := by
  let k := x+1-n
  let p := G n x
  have hk : 9 ≤ k := by dsimp [k]; omega
  have hkr : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hreal : (p : ℝ) < ((67/24 : ℝ)*(k : ℝ))^3 := by
    by_cases hp : 4096 ≤ p
    · have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hmass := pc_theta_le_cubic_of_R13 hX hx hc hpc
        (show 41 < G n x by change 41 < p; omega)
      change Chebyshev.theta (p : ℝ) ≤
        ((k : ℝ)/3)*(r13BlockEnvelope p + 8*Real.log 2) at hmass
      have hlo := theta_two_fifths_ge_4096 hp
      have hupper : r13BlockEnvelope p + 8*Real.log 2 <
          (67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ) := by
        unfold r13BlockEnvelope
        rw [show (1 / (3/2 : ℝ)) = 2/3 by norm_num]
        linarith [Real.log_two_lt_d9]
      have hmul := mul_lt_mul_of_pos_left hupper
        (show 0 < (k : ℝ)/3 by linarith)
      have hfin : (2/5 : ℝ)*(p : ℝ) < ((k : ℝ)/3)*((67/20 : ℝ)*(p : ℝ)^(2/3 : ℝ)) :=
        lt_of_le_of_lt (hlo.trans hmass) hmul
      let t := (p : ℝ)^(1/3 : ℝ)
      have ht : 0 < t := Real.rpow_pos_of_pos hpos _
      have ht2 : t^2 = (p : ℝ)^(2/3 : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      have ht3 : t^3 = (p : ℝ) := by
        dsimp [t]
        rw [← Real.rpow_mul_natCast hpos.le] <;> norm_num
      rw [← ht2, ← ht3] at hfin
      have hfin' : t*t^2 < ((67/24 : ℝ)*(k : ℝ))*t^2 := by nlinarith only [hfin]
      have htlt : t < (67/24 : ℝ)*(k : ℝ) := by
        by_contra! hnot
        have hle := mul_le_mul_of_nonneg_right hnot (sq_nonneg t)
        exact (not_lt_of_ge hle) hfin'
      calc
        (p : ℝ) = t^3 := ht3.symm
        _ < ((67/24 : ℝ)*(k : ℝ))^3 := by gcongr
    · have hsmall : (p : ℝ) < 4096 := by exact_mod_cast (show p < 4096 by omega)
      have hlarge : ((67/24 : ℝ)*9)^3 ≤ ((67/24 : ℝ)*(k : ℝ))^3 := by gcongr
      exact hsmall.trans (lt_of_lt_of_le (by norm_num) hlarge)
  have hscaled : (13824 : ℝ)*(p : ℝ) < (300763 : ℝ)*(k : ℝ)^3 := by
    calc
      (13824 : ℝ)*(p : ℝ) < (13824 : ℝ)*((67/24 : ℝ)*(k : ℝ))^3 :=
        mul_lt_mul_of_pos_left hreal (by norm_num)
      _ = _ := by ring
  change 13824*p < 300763*k^3
  exact_mod_cast hscaled


end PrimeComplete.Track0
