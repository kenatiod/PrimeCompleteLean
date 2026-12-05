import PrimeComplete.Track1.LatticeDecay

/-!
# Sharp logarithmic target-budget asymptotic

The full prime number theorem is unnecessary for the leading coefficient:
Chebyshev's lower prime-counting bound and Stirling's factorial bound
suffice to prove log P_r ~ r log r.
-/

namespace PrimeComplete.Track1.LatticeCounting

open Filter
open scoped BigOperators Topology

theorem primeCount_nth (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n+1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime n+1) = n+1
  rw [Nat.count_succ, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  rw [if_pos (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n)]

theorem nthPrime_tendsto :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ)) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt b
  refine ⟨N, fun n hn => hN.le.trans ?_⟩
  exact_mod_cast (show N ≤ Nat.nth Nat.Prime n from
    hn.trans (by have := Nat.add_two_le_nth_prime n; omega))

theorem log_le_small_mul_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c*x := by
  filter_upwards [Real.isLittleO_log_id_atTop.bound hc,
    eventually_ge_atTop (1:ℝ)] with x hx h1
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (show 0 ≤ x by linarith), id_eq] using hx

/-- For every epsilon, log p_(n+1) is eventually at most
(1+epsilon) log(n+1). Chebyshev, not PNT, is enough. -/
theorem eventual_log_nthPrime_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (Nat.nth Nat.Prime n : ℝ) ≤ (1+ε)*Real.log ((n : ℝ)+1) := by
  let c : ℝ := Real.log 2/2
  let δ : ℝ := ε/(1+ε)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpTop := nthPrime_tendsto
  have hlTop := Real.tendsto_log_atTop.comp hpTop
  have hsmall := hpTop.eventually (log_le_small_mul_eventually (show 0 < Real.log 2/4 by positivity))
  have hp4 := hpTop.eventually (eventually_ge_atTop (4:ℝ))
  have hlSmall := hlTop.eventually (log_le_small_mul_eventually (show 0 < δ/2 by positivity))
  have hconst := hlTop.eventually (eventually_ge_atTop (Real.log (1/c)/(δ/2)))
  filter_upwards [hsmall,hp4,hlSmall,hconst] with n hsm h4 hls hco
  let p : ℝ := Nat.nth Nat.Prime n
  change Real.log p ≤ Real.log 2/4*p at hsm
  change 4 ≤ p at h4
  change Real.log (Real.log p) ≤ δ/2*Real.log p at hls
  change Real.log (1/c)/(δ/2) ≤ Real.log p at hco
  have hp : 0 < p := by linarith
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogadd : Real.log (p+1) ≤ c*p := by
    have hh := Real.log_le_log (show 0 < p+1 by positivity)
      (show p+1 ≤ 2*p by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hh
    have hq := mul_le_mul_of_nonneg_left h4 (show 0 ≤ Real.log 2/4 by positivity)
    dsimp [c]
    linarith
  have hcheb := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  rw [primeCount_nth n] at hcheb
  change (p*Real.log 2-Real.log (p+1))/Real.log p ≤ ((n+1:ℕ):ℝ) at hcheb
  push_cast at hcheb
  have hcheb' := (div_le_iff₀ hlp).1 hcheb
  have hmain : p*c ≤ ((n:ℝ)+1)*Real.log p := by
    dsimp [c] at hlogadd ⊢
    nlinarith [hcheb']
  have hpbound : p ≤ (((n:ℝ)+1)*Real.log p)*(1/c) := by
    rw [mul_one_div]
    exact (le_div_iff₀ hc).2 hmain
  have hlog := Real.log_le_log hp hpbound
  rw [Real.log_mul (by positivity : (((n:ℝ)+1)*Real.log p) ≠ 0)
      (by positivity : (1/c) ≠ 0),
    Real.log_mul (by positivity : (n:ℝ)+1 ≠ 0) hlp.ne'] at hlog
  have hco' := (div_le_iff₀ (show 0 < δ/2 by positivity)).1 hco
  have hbalance : (1-δ)*Real.log p ≤ Real.log ((n:ℝ)+1) := by linarith
  have hm := mul_le_mul_of_nonneg_left hbalance (show 0 ≤ 1+ε by positivity)
  have he : (1+ε)*(1-δ)=1 := by
    dsimp [δ]
    field_simp <;> ring
  rw [← mul_assoc, he, one_mul] at hm
  exact hm

/-- A lower bound for the primorial mass from r! ≤ P_r and Stirling. -/
theorem primorialLog_lower {r : ℕ} (hr : 0 < r) :
    (r : ℝ)*Real.log r-r ≤ primorialLog r := by
  have hfac : Real.log (r.factorial : ℝ) ≤ primorialLog r := by
    unfold primorialLog
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      Real.log_prod (fun i _ => by positivity : ∀ i ∈ Finset.range r, ((i+1:ℕ):ℝ) ≠ 0)]
    rw [show (∑ i : Fin r, Real.log (Nat.nth Nat.Prime i : ℝ)) =
        ∑ i ∈ Finset.range r, Real.log (Nat.nth Nat.Prime i : ℝ) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log (Nat.nth Nat.Prime i : ℝ)) r]
    apply Finset.sum_le_sum
    intro i hi
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show i+1 ≤ Nat.nth Nat.Prime i from
      by have := Nat.add_two_le_nth_prime i; omega)
  have hs := Stirling.le_log_factorial_stirling hr.ne'
  have hlogr : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hr)
  have hlogpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by
    linarith [Real.two_le_pi])
  linarith

theorem primorialLog_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop,
      primorialLog r ≤ (1+ε)*((r:ℝ)*Real.log r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_log_nthPrime_upper hε)
  apply eventually_atTop.mpr
  refine ⟨N+1, ?_⟩
  intro r hr
  have hlast := hN (r-1) (by omega)
  have hr0 : 0 < r := by omega
  have hradd : ((r-1:ℕ):ℝ)+1 = (r:ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  rw [hradd] at hlast
  unfold primorialLog
  calc
    _ ≤ ∑ _ : Fin r, (1+ε)*Real.log r := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (i:ℕ) ≤ r-1 := by have := i.isLt; omega
      have hp : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime (r-1) :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hi
      exact (Real.log_le_log (by linarith [nth_prime_real_gt_one i])
        (by exact_mod_cast hp)).trans hlast
    _ = _ := by simp; ring

/-- The classical leading log-primorial scale, without PNT. -/
theorem primorialLog_asymptotic :
    Tendsto (fun r : ℕ => primorialLog r / ((r:ℝ)*Real.log r)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlTop.eventually (eventually_ge_atTop (2/ε))
  filter_upwards [primorialLog_upper (show 0 < ε/2 by positivity),
    hlarge, eventually_ge_atTop (2:ℕ)] with r hu hlog hr
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hlogpos : 0 < Real.log (r:ℝ) := Real.log_pos (by linarith)
  have hden : 0 < (r:ℝ)*Real.log r := by positivity
  have hlo := primorialLog_lower (show 0 < r by omega)
  change 2/ε ≤ Real.log (r:ℝ) at hlog
  have hεlog := (div_le_iff₀ hε).1 hlog
  have hεr := mul_le_mul_of_nonneg_left hεlog (show 0 ≤ (r:ℝ) by positivity)
  have hlow : 1-ε/2 ≤ primorialLog r / ((r:ℝ)*Real.log r) := by
    apply (le_div_iff₀ hden).2
    nlinarith
  have hupp : primorialLog r / ((r:ℝ)*Real.log r) ≤ 1+ε/2 :=
    (div_le_iff₀ hden).2 (by simpa using hu)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Sharp asymptotic coefficient for the logarithmic target budget. -/
theorem targetBudget_log_asymptotic :
    Tendsto (fun r : ℕ => Real.log (targetBudget r) / ((r:ℝ)*Real.log r))
      atTop (𝓝 (-1/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hmass := Metric.tendsto_nhds.mp primorialLog_asymptotic ε hε
  have hlTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hlTop.eventually (eventually_ge_atTop (4*Real.log 8/ε))
  filter_upwards [hmass,hlarge,eventually_ge_atTop (2:ℕ)] with r hm hlog hr
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hlogpos : 0 < Real.log (r:ℝ) := Real.log_pos (by linarith)
  have hden : 0 < (r:ℝ)*Real.log r := by positivity
  rw [Real.dist_eq, abs_lt] at hm ⊢
  have hb := log_targetBudget_bounds r
  have hlo := (lt_div_iff₀ hden).1 (show 1-ε < primorialLog r / ((r:ℝ)*Real.log r) by linarith [hm.1])
  have hhi := (div_lt_iff₀ hden).1 (show primorialLog r / ((r:ℝ)*Real.log r) < 1+ε by linarith [hm.2])
  change 4*Real.log 8/ε ≤ Real.log (r:ℝ) at hlog
  have hlog' := (div_le_iff₀ hε).1 hlog
  have hcorr := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (r:ℝ) by positivity)
  have hl : (-1/2-ε:ℝ) < Real.log (targetBudget r)/((r:ℝ)*Real.log r) := by
    apply (lt_div_iff₀ hden).2
    nlinarith [hb.1]
  have hu : Real.log (targetBudget r)/((r:ℝ)*Real.log r) < -1/2+ε := by
    apply (div_lt_iff₀ hden).2
    nlinarith [hb.2]
  constructor <;> linarith

#print axioms primorialLog_asymptotic
#print axioms targetBudget_log_asymptotic

end PrimeComplete.Track1.LatticeCounting
