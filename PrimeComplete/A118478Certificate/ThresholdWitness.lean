import PrimeComplete.A118478Certificate.ThresholdCutCore

/-! Pure arithmetic witness exclusion. The CRT frontier is generated from
validated steps. A terminal representative may be eliminated by an
extra prime outside the required support. No analytic premise enters. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem frontier_complete {ps : List ℕ} (ss : List Step) {M a k : ℕ}
    (hv : valid ps M ss = true) (hall : Alloc ps k)
    (hm : k ≡ a [MOD M]) :
    ∃ b ∈ frontier M a ss, k ≡ b [MOD cutModulus M ss] := by
  induction ss generalizing M a with
  | nil => exact ⟨a, by simp [frontier], hm⟩
  | cons s ss ih =>
    have hv' : StepOK ps M s ∧ valid ps (M*s.p) ss = true := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using hv
    rcases hall s.p hv'.1.2.1 with hd | hd
    · obtain ⟨b,hb,hmod⟩ := ih hv'.2
        (lift_complete hv'.1 hm (Nat.modEq_zero_iff_dvd.mpr hd))
      exact ⟨b, by simp [frontier, hb], by simpa only [cutModulus] using hmod⟩
    · have hmod := mod_eq_pred_of_dvd_succ hv'.1.1 hd
      have ht : k ≡ s.p-1 [MOD s.p] := by
        change k % s.p = (s.p-1) % s.p
        rw [hmod, Nat.mod_eq_of_lt (by have := hv'.1.1; omega)]
      obtain ⟨b,hb,hmod'⟩ := ih hv'.2 (lift_complete hv'.1 hm ht)
      exact ⟨b, by simp [frontier, hb], by simpa only [cutModulus] using hmod'⟩

def terminalWitness (ps : List ℕ) (T q a : ℕ) : Bool :=
  terminal ps T a || decide (q ∣ a*(a+1))

def witnessCheck (ps : List ℕ) (T q : ℕ) (ss : List Step) : Bool :=
  decide (T < cutModulus 1 ss) &&
    (frontier 1 0 ss).all (terminalWitness ps T q)

/-- A successful witness check excludes prime-complete starts, not
necessarily all allocations. Primality and absence from the required
support are explicit premises, checked independently of enumeration. -/
theorem primeComplete_gt_of_witnessCheck {r T q : ℕ} {ps : List ℕ}
    {ss : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hq : q.Prime) (hqout : q ∉ primeSupport r)
    (hv : valid ps 1 ss = true)
    (hh : witnessCheck ps T q ss = true) :
    ∀ k : ℕ, primeComplete r k → T < k := by
  intro k hk
  by_contra hn
  have hT : k ≤ T := by omega
  have had := admissible_iff_prime_allocations.mp (primeComplete_imp_admissible hk)
  have hall : Alloc ps k := fun p hp => had.2 p (hps p hp)
  have hh' : T < cutModulus 1 ss ∧
      (frontier 1 0 ss).all (terminalWitness ps T q) = true := by
    simpa only [witnessCheck, Bool.and_eq_true, decide_eq_true_eq] using hh
  obtain ⟨a,ha,hmod⟩ := frontier_complete ss hv hall Nat.modEq_one
  have ha' := frontier_canonical ss (by decide : 0 < (1 : ℕ))
    (by decide : (0 : ℕ) < 1) hv ha
  have he := terminal_unique hh'.1 ha' hT hmod
  have ht := List.all_eq_true.mp hh'.2 a ha
  have hf : terminal ps T a = false := by
    rw [← he]
    simp [terminal, had.1, hT, allAlloc_of_Alloc hall]
  have hd : q ∣ a*(a+1) := by
    simpa [terminalWitness, hf] using ht
  apply hqout
  exact (primeComplete_iff_support.mp hk q hq).mp (by simpa [he] using hd)

def order18Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def order18Steps : List Step := [⟨61,0,1⟩,⟨59,1770,1830⟩,⟨53,115169,75579⟩,⟨47,7248387,1716723⟩,⟨43,98616200,286883488⟩,⟨41,8866492802,6938994366⟩,⟨37,489970102178,94832923002⟩,⟨31,6432833276970,11696060503580⟩,⟨29,90644468902746,435093450733176⟩,⟨23,5783117115995132,6308855035631052⟩,⟨19,157195637971140380,72551832909757098⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order18_support : ∀ p ∈ order18Primes, p ∈ primeSupport 18 := by
  have hc : Nat.count Nat.Prime 67 = 18 := by decide
  have hn : Nat.nth Nat.Prime 18 = 67 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [order18Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def order19Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
def order19Steps : List Step := [⟨67,0,1⟩,⟨61,671,3417⟩,⟨59,44958,196176⟩,⟨53,6028326,6751724⟩,⟨47,204480785,396181519⟩,⟨43,7808609940,18019869090⟩,⟨41,878168286987,180799353203⟩,⟨37,23297288084159,15884514602835⟩,⟨31,1057908672548812,156727210747972⟩,⟨29,8502451183077482,26721989432529226⟩,⟨23,211346643693640243,598815490465314019⟩,⟨19,5671134939112679828,9721945609907451132⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem order19_support : ∀ p ∈ order19Primes, p ∈ primeSupport 19 := by
  have hc : Nat.count Nat.Prime 71 = 19 := by decide
  have hn : Nat.nth Nat.Prime 19 = 71 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [order19Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem order18_exclusion : (2 : ℕ)^57 < A118478 18 := by
  apply exclusion_of_check order18_support (ss := order18Steps)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem order19_witness_exclusion :
    ∀ k : ℕ, primeComplete 19 k → (2 : ℕ)^61 < k := by
  apply primeComplete_gt_of_witnessCheck order19_support
    (q := 8219) (ss := order19Steps)
  · norm_num
  · have hn : Nat.nth Nat.Prime 19 = 71 := by
      have hc : Nat.count Nat.Prime 71 = 19 := by decide
      rw [← hc]
      exact Nat.nth_count (by norm_num)
    rw [mem_primeSupport, hn]
    norm_num
  · decide +kernel
  · decide +kernel

-- Deliberate negative controls: the allocation-only test cannot pass,
-- and a nondividing witness cannot eliminate the surviving representative.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem order19_no_witness_control :
    check order19Primes (2^61) 1 0 order19Steps = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem order19_wrong_witness_control :
    witnessCheck order19Primes (2^61) 8221 order19Steps = false := by
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
