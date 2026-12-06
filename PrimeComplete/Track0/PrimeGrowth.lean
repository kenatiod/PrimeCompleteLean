import PrimeComplete.Track0.SylvesterSchur
import PrimeComplete.Track1.X1Z
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Track 0: prime-factor growth and crossing certificates

Exact reductions of the two open exclusion propositions, carrier capacity,
binomial support mass, and sufficient cofactor-layer witnesses. None of
the reductions asserts the missing universal growth theorem.
-/
namespace PrimeComplete.Track0

open scoped BigOperators

section Recurrence

theorem eligible_positive {n q : ℕ} (he : Eligible n q) : 1 ≤ n := by
  have := he.1.1
  omega

theorem run_step_ge (n q t : ℕ) : run n q t ≤ run n q (t+1) :=
  advance_ge n q _

theorem advance_cross_iff_threshold {n q x : ℕ} (hn : 1 ≤ n)
    (hq : NextPrime n q) (hx : x < q) :
    q ≤ advance n q x ↔ threshold n q ≤ G n x := by
  rw [advance, if_neg (show ¬ q ≤ x by omega), ← R_ge_iff_threshold hn hq]
  omega

theorem first_cross_iff_threshold {n q : ℕ} (he : Eligible n q) :
    q ≤ run n q 1 ↔ threshold n q ≤ G n (n+4) :=
  advance_cross_iff_threshold (eligible_positive he) he.2.1 he.2.2

/-- The two-step conjecture is exactly a one-extension threshold jump,
conditional on the initial greatest prime factor missing the threshold. -/
def ThresholdJump : Prop :=
  ∀ n q, Eligible n q → G n (n+4) < threshold n q →
    threshold n q ≤ G n (run n q 1)

theorem twoStep_iff_thresholdJump : TwoStepExclusion ↔ ThresholdJump := by
  constructor
  · intro h n q he hG
    have hx : run n q 1 < q := by
      by_contra! hn
      exact (not_le_of_gt hG) ((first_cross_iff_threshold he).mp hn)
    have hc := (h n q he).resolve_left (not_le_of_gt hx)
    exact (advance_cross_iff_threshold (eligible_positive he) he.2.1 hx).mp hc
  · intro h n q he
    by_cases hG : threshold n q ≤ G n (n+4)
    · exact Or.inl ((first_cross_iff_threshold he).mpr hG)
    · have hx : run n q 1 < q := by
        by_contra! hn
        exact hG ((first_cross_iff_threshold he).mp hn)
      exact Or.inr ((advance_cross_iff_threshold (eligible_positive he) he.2.1 hx).mpr
        (h n q he (by omega)))

/-- Equal GPF on a noncrossing step makes its new endpoint complete.
The converse is not asserted: an extension can reach a complete block
while acquiring a larger prime factor. -/
theorem new_pc_of_same_G {n q x : ℕ} (hn : 1 ≤ n) (hx : n+4 ≤ x)
    (hy : advance n q x < q)
    (hG : G n (advance n q x) = G n x) :
    PC (through n (advance n q x)) := by
  have hge := advance_ge n q x
  exact (fixed_iff_pc hn (by omega) hy).mp
    (stationary_of_same_G (by omega) hy hG)

/-- Strict GPF growth at every reachable step which stays inside the gap. -/
def StrictReachableGrowth : Prop :=
  ∀ n q, Eligible n q → ∀ t : ℕ, run n q (t+1) < q →
    G n (run n q t) < G n (run n q (t+1))

theorem forced_iff_strictReachableGrowth :
    ForcedExclusion ↔ StrictReachableGrowth := by
  constructor
  · intro h n q he t hy
    have hn := eligible_positive he
    have hge := run_step_ge n q t
    have hmono := G_mono hn hge
    by_contra! hnot
    have hsame : G n (run n q (t+1)) = G n (run n q t) := by omega
    have hfix := stationary_of_same_G (show run n q t < q by omega) hy hsame
    have hs := run_ge_start n q (t+1)
    have hpc := (fixed_iff_pc hn hs hy).mp hfix
    have hnone := (crossing_iff_no_candidate hn).mp (h n q he)
    exact hnone ⟨_, hs, hy, hpc⟩
  · intro h n q he
    obtain ⟨t, ht, hc | hf⟩ := run_terminates n q
    · exact ⟨t, ht, hc⟩
    · by_cases hq : q ≤ run n q t
      · exact ⟨t,ht,hq⟩
      · have heq : run n q (t+1) = run n q t := hf
        have hg := h n q he t (by omega)
        rw [heq] at hg
        exact False.elim (lt_irrefl _ hg)

theorem reachable_G_bounds {n q t : ℕ} (he : Eligible n q)
    (hx : run n q t < q) :
    run n q t + 1 - n < G n (run n q t) ∧
      2 * G n (run n q t) ≤ q-1 := by
  have hs := run_ge_start n q t
  have hc := (compositeInterval_iff he.1 he.2.1 (by omega)).mpr hx
  let k := run n q t + 1 - n
  have hk : 5 ≤ k := by dsimp [k]; omega
  have hxk : n+k-1 = run n q t := by dsimp [k]; omega
  have hc' : CompositeInterval n (n+k-1) := by rw [hxk]; exact hc
  have hb := basic_composite_restrictions_proved n k hk hc'
  rw [hxk] at hb
  exact ⟨hb.2.1, by omega⟩

end Recurrence

section Capacity

/-- Every prime at most the actual GPF divides a prime-complete prefix. -/
theorem dvd_of_prime_le_G_of_pc {n x p : ℕ} (hn : 1 ≤ n)
    (hx : n+1 ≤ x) (hpc : PC (through n x)) (hp : p.Prime)
    (hle : p ≤ G n x) : p ∣ through n x := by
  obtain ⟨b,hb,h⟩ := hpc
  have hG := G_prime_dvd hn hx
  exact (h p hp).mpr (hle.trans ((h _ hG.1).mp hG.2))

/-- A large divisor cannot have two carriers inside a shorter interval. -/
theorem large_prime_unique_carrier {n x p i j : ℕ}
    (hp : p.Prime) (hlarge : x+1-n < p)
    (hi : n ≤ i) (hix : i ≤ x) (hj : n ≤ j) (hjx : j ≤ x)
    (hpi : p ∣ i) (hpj : p ∣ j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hjx hi hix hpj hpi (by omega)).symm
  by_contra hne
  have hd : p ∣ j-i := Nat.dvd_sub hpj hpi
  have hle := Nat.le_of_dvd (show 0 < j-i by omega) hd
  omega

/-- Distinct primes above sqrt x cannot share a positive carrier ≤ x. -/
theorem large_primes_distinct_carrier {x p s j : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hpbig : x.sqrt < p)
    (hsbig : x.sqrt < s) (hj : 0 < j) (hjx : j ≤ x)
    (hpd : p ∣ j) (hsd : s ∣ j) : p = s := by
  by_contra hne
  have hprod := ((Nat.coprime_primes hp hs).mpr hne).mul_dvd_of_dvd_of_dvd hpd hsd
  have hle := Nat.le_of_dvd hj hprod
  have hsq : x < (x.sqrt+1)*(x.sqrt+1) := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt x
  have hmul : (x.sqrt+1)*(x.sqrt+1) ≤ p*s :=
    Nat.mul_le_mul (by omega) (by omega)
  exact (not_lt_of_ge (hle.trans hjx)) (hsq.trans_le hmul)

/-- Even without prime-completeness, the acquired primes above sqrt x
inject into the block by their first landing. -/
theorem large_support_capacity {n x : ℕ} (hn : 1 ≤ n) :
    ((support n x).filter (fun p => x.sqrt < p)).card ≤ x+1-n := by
  let S := (support n x).filter (fun p => x.sqrt < p)
  let I := Finset.Icc n x
  have hmap : Set.MapsTo (landing n) (S : Set ℕ) (I : Set ℕ) := by
    intro p hp
    have hm := Finset.mem_filter.mp (show p ∈ S from hp)
    have hd := (mem_support_iff hn).mp hm.1
    exact Finset.mem_Icc.mpr ⟨landing_ge n p,
      (prime_dvd_through_iff_landing hd.1).mp hd.2⟩
  have hinj : (S : Set ℕ).InjOn (landing n) := by
    intro p hp s hs he
    have hpm := Finset.mem_filter.mp (show p ∈ S from hp)
    have hsm := Finset.mem_filter.mp (show s ∈ S from hs)
    have hpp := ((mem_support_iff hn).mp hpm.1).1
    have hsp := ((mem_support_iff hn).mp hsm.1).1
    have hj := Finset.mem_Icc.mp (show landing n p ∈ I from hmap hp)
    exact large_primes_distinct_carrier hpp hsp hpm.2 hsm.2
      (by omega) hj.2 (dvd_landing hpp.pos) (by rw [he]; exact dvd_landing hsp.pos)
  have hc := Finset.card_le_card_of_injOn (landing n) hmap hinj
  simpa [S,I,Nat.card_Icc] using hc

/-- Prime-completeness forces every prime above sqrt x and below G
to occupy one of the available carriers. Natural subtraction handles
G below sqrt x (the count is then zero). -/
theorem pc_large_prime_capacity {n x : ℕ} (hn : 1 ≤ n)
    (hx : n+1 ≤ x) (hpc : PC (through n x)) :
    Nat.primeCounting (G n x) - Nat.primeCounting x.sqrt ≤ x+1-n := by
  let S := (G n x).primesLE
  let L := x.sqrt.primesLE
  have hsub : S \ L ⊆ (support n x).filter (fun p => x.sqrt < p) := by
    intro p hp
    obtain ⟨hS,hL⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hS
    have hbig : x.sqrt < p := by
      by_contra! h
      exact hL (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
    exact Finset.mem_filter.mpr
      ⟨(mem_support_iff hn).mpr ⟨hprime,dvd_of_prime_le_G_of_pc hn hx hpc hprime hle⟩,hbig⟩
  by_cases hG : x.sqrt ≤ G n x
  · have hLS : L ⊆ S := Nat.primesLE_mono hG
    have hcard := (Finset.card_le_card hsub).trans (large_support_capacity (x := x) hn)
    rw [Finset.card_sdiff_of_subset hLS] at hcard
    simpa [S,L,Nat.primesLE_card_eq_primeCounting] using hcard
  · have hc := Finset.card_le_card (Nat.primesLE_mono (show G n x ≤ x.sqrt by omega))
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at hc
    omega

end Capacity

section Mass

/-- The primes above k in a complete block must all occur in its binomial
cofactor. This is an exact divisibility statement, not a heuristic. -/
theorem pc_large_primorial_dvd_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hpc : PC (block n k)) :
    (∏ p ∈ (G n (n+k-1)).primesLE \ k.primesLE, p) ∣ (n+k-1).choose k := by
  have he : through n (n+k-1) = block n k := by
    unfold through
    rw [show n+k-1+1-n = k by omega]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.prime
  · intro p hp
    obtain ⟨hG,hnk⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hG
    have hpk : k < p := by
      by_contra! h
      exact hnk (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
    apply large_prime_divides_choose hprime hpk
    rw [← he]
    exact dvd_of_prime_le_G_of_pc hn (by omega) (by rw [he]; exact hpc) hprime hle

theorem pc_binomial_theta_mass {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hpc : PC (block n k)) (hkG : k ≤ G n (n+k-1)) :
    Chebyshev.theta (G n (n+k-1) : ℝ) - Chebyshev.theta (k : ℝ) ≤
      Real.log ((n+k-1).choose k : ℝ) := by
  let g := G n (n+k-1)
  let b := ∏ p ∈ g.primesLE \ k.primesLE, p
  have hb : 0 < b := Finset.prod_pos (fun p hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.pos)
  have hchoose : 0 < (n+k-1).choose k := Nat.choose_pos (by omega)
  have hd : b ∣ (n+k-1).choose k := pc_large_primorial_dvd_choose hn hk hpc
  have hp := Finset.prod_sdiff (f := id) (Nat.primesLE_mono hkG)
  change b * (∏ p ∈ k.primesLE, p) = ∏ p ∈ g.primesLE, p at hp
  rw [← primorial_eq_prod_primesLE, ← primorial_eq_prod_primesLE] at hp
  have hl : Real.log (b : ℝ) ≤ Real.log ((n+k-1).choose k : ℝ) :=
    Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast Nat.le_of_dvd hchoose hd)
  rw [Chebyshev.theta_eq_log_primorial, Chebyshev.theta_eq_log_primorial,
    Nat.floor_natCast,Nat.floor_natCast]
  change Real.log (_root_.primorial g : ℝ) - Real.log (_root_.primorial k : ℝ) ≤ _
  rw [← hp, Nat.cast_mul, Real.log_mul (by exact_mod_cast hb.ne')
    (by exact_mod_cast (primorial_ne_zero k))]
  linarith

/-- A factorial-sensitive upper bound for the binomial logarithmic mass. -/
theorem log_choose_le_factorial_mass {x k : ℕ} (hk : 0 < k) (hkx : k ≤ x) :
    Real.log (x.choose k : ℝ) ≤
      (k : ℝ)*Real.log x - Real.log (k.factorial : ℝ) := by
  have hx : 0 < x := by omega
  have hc : 0 < x.choose k := Nat.choose_pos hkx
  have h := Real.log_le_log (show 0 < (x.choose k : ℝ) by exact_mod_cast hc)
    (Nat.choose_le_pow_div (α := ℝ) k x)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
  exact h

theorem log_choose_le_entropy {x k : ℕ} (hk : 0 < k) (hkx : k ≤ x) :
    Real.log (x.choose k : ℝ) ≤
      (k : ℝ)*(1+Real.log ((x : ℝ)/k)) := by
  have hx : 0 < x := by omega
  have h := log_choose_le_factorial_mass hk hkx
  have hs := Stirling.le_log_factorial_stirling hk.ne'
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hlogpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by
    have := Real.pi_gt_three
    linarith)
  rw [Real.log_div (by positivity) (by positivity)]
  nlinarith

/-- Combining exact prime support with the factorial estimate. -/
theorem pc_binomial_entropy {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hpc : PC (block n k)) (hkG : k ≤ G n (n+k-1)) :
    Chebyshev.theta (G n (n+k-1) : ℝ) - Chebyshev.theta (k : ℝ) ≤
      (k : ℝ)*(1+Real.log (((n+k-1 : ℕ) : ℝ)/k)) :=
  (pc_binomial_theta_mass hn hk hpc hkG).trans (log_choose_le_entropy (by omega) (by omega))

end Mass

section Cofactors

/-- Exact acquisition/missing-prime formulation of threshold crossing.
No assumption of prime-completeness is required. -/
theorem threshold_le_G_iff_carrier_missing {n q x : ℕ}
    (hn : 1 ≤ n) (hq : NextPrime n q) (hx : n+1 ≤ x) :
    threshold n q ≤ G n x ↔
      ∃ p s a : ℕ, Missing n q p ∧ s.Prime ∧ p ≤ s ∧
        1 ≤ a ∧ n ≤ a*s ∧ a*s ≤ x := by
  constructor
  · intro h
    have ht := (threshold_spec hn hq).1
    have hg := G_prime_dvd hn hx
    obtain ⟨a,ha,han,hax⟩ := (cofactor_criterion hn hg.1).mp hg.2
    exact ⟨threshold n q,G n x,a,ht,hg.1,h,ha,han,hax⟩
  · rintro ⟨p,s,a,hp,hs,hps,ha,han,hax⟩
    have ht := (threshold_spec hn hq).2 p hp
    exact ht.trans (hps.trans (le_G_of_dvd hn hs
      ((cofactor_criterion hn hs).mpr ⟨a,ha,han,hax⟩)))

/-- A gap between consecutive multiples of a prime certifies that it
is missing from the entire remaining composite interval. -/
theorem missing_of_cofactor_gap {n q p a : ℕ}
    (hn : 1 ≤ n) (hq : NextPrime n q) (hp : p.Prime)
    (hl : a*p < n) (hr : q-1 < (a+1)*p) : Missing n q p := by
  refine ⟨hp,?_⟩
  by_contra! h
  have hd := (prime_dvd_through_iff_landing hp).mpr (show landing n p ≤ q-1 by omega)
  exact cofactor_gap hn hp hl hr hd

/-- Sufficient integer cofactor-layer crossing certificate. -/
theorem advance_cross_of_cofactor_layers {n q x p s a b : ℕ}
    (hn : 1 ≤ n) (hq : NextPrime n q) (hx : n+1 ≤ x) (hxq : x < q)
    (hp : p.Prime) (hs : s.Prime) (hps : p ≤ s)
    (hgapL : a*p < n) (hgapR : q-1 < (a+1)*p)
    (hb : 1 ≤ b) (hcarrierL : n ≤ b*s) (hcarrierR : b*s ≤ x) :
    q ≤ advance n q x := by
  apply (advance_cross_iff_threshold hn hq hxq).mpr
  exact (threshold_le_G_iff_carrier_missing hn hq hx).mpr
    ⟨p,s,b,missing_of_cofactor_gap hn hq hp hgapL hgapR,
      hs,hps,hb,hcarrierL,hcarrierR⟩

/-- The two-step obligation can be discharged by locating these
cofactor-layer witnesses whenever the initial step has not crossed. -/
theorem twoStep_of_cofactor_layers
    (h : ∀ n q, Eligible n q → run n q 1 < q →
      ∃ p s a b : ℕ, p.Prime ∧ s.Prime ∧ p ≤ s ∧
        a*p < n ∧ q-1 < (a+1)*p ∧
        1 ≤ b ∧ n ≤ b*s ∧ b*s ≤ run n q 1) :
    TwoStepExclusion := by
  intro n q he
  by_cases hq : q ≤ run n q 1
  · exact Or.inl hq
  · have hxq : run n q 1 < q := by omega
    obtain ⟨p,s,a,b,hp,hs,hps,hl,hr,hb,hbl,hbr⟩ := h n q he hxq
    have hx : n+1 ≤ run n q 1 := by
      have hstart := run_ge_start n q 1
      omega
    exact Or.inr (advance_cross_of_cofactor_layers (x := run n q 1)
      (eligible_positive he) he.2.1 hx hxq hp hs hps hl hr hb hbl hbr)

end Cofactors

end PrimeComplete.Track0
