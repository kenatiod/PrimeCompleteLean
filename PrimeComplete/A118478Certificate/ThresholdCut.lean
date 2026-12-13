import PrimeComplete.A118478Certificate.ThresholdTree
import PrimeComplete.Track1.ExactThreshold

/-! Complete cuts of the CRT tree. The frontier is generated from
the checked steps themselves; neither residues nor branch coverage
are supplied as unverified external inputs. -/

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem parent_excluded {ps : List ℕ} {T M a : ℕ} {s : Step}
    (hs : StepOK ps M s)
    (hl : NodeExcluded ps T (M*s.p) (lift M a s 0))
    (hr : NodeExcluded ps T (M*s.p) (lift M a s (s.p-1))) :
    NodeExcluded ps T M a := by
  intro k hk hT hall hm
  rcases hall s.p hs.2.1 with hd | hd
  · exact hl k hk hT hall
      (lift_complete hs hm (Nat.modEq_zero_iff_dvd.mpr hd))
  · have hmod := mod_eq_pred_of_dvd_succ hs.1 hd
    have ht : k ≡ s.p-1 [MOD s.p] := by
      change k % s.p = (s.p-1) % s.p
      rw [hmod, Nat.mod_eq_of_lt (by have := hs.1; omega)]
    exact hr k hk hT hall (lift_complete hs hm ht)

def cutModulus (M : ℕ) : List Step → ℕ
  | [] => M
  | s::ss => cutModulus (M*s.p) ss

def frontier (M a : ℕ) : List Step → List ℕ
  | [] => [a]
  | s::ss => frontier (M*s.p) (lift M a s 0) ss ++
      frontier (M*s.p) (lift M a s (s.p-1)) ss

theorem frontier_length (M a : ℕ) (ss : List Step) :
    (frontier M a ss).length = 2^ss.length := by
  induction ss generalizing M a with
  | nil => simp [frontier]
  | cons s ss ih =>
    simp only [frontier, List.length_append, List.length_cons, ih, pow_succ]
    omega

theorem cutModulus_pos {ps : List ℕ} (ss : List Step) {M : ℕ}
    (hM : 0 < M) (hv : valid ps M ss = true) :
    0 < cutModulus M ss := by
  induction ss generalizing M with
  | nil => exact hM
  | cons s ss ih =>
    have h : StepOK ps M s ∧ valid ps (M*s.p) ss = true := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using hv
    exact ih (Nat.mul_pos hM (by have := h.1.1; omega)) h.2

theorem frontier_canonical {ps : List ℕ} (ss : List Step) {M a b : ℕ}
    (hM : 0 < M) (ha : a < M) (hv : valid ps M ss = true)
    (hb : b ∈ frontier M a ss) : b < cutModulus M ss := by
  induction ss generalizing M a with
  | nil =>
    have he : b = a := by simpa [frontier] using hb
    simpa [cutModulus, he] using ha
  | cons s ss ih =>
    have h : StepOK ps M s ∧ valid ps (M*s.p) ss = true := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using hv
    have hMp : 0 < M*s.p := Nat.mul_pos hM (by have := h.1.1; omega)
    simp only [frontier, List.mem_append] at hb
    rcases hb with hl | hr
    · exact ih hMp (lift_lt hM h.1) h.2 hl
    · exact ih hMp (lift_lt hM h.1) h.2 hr

/-- Every leaf of the generated prefix must be excluded. -/
theorem cut_sound (ps : List ℕ) (T : ℕ) (ss : List Step)
    {M a : ℕ} (hv : valid ps M ss = true)
    (h : ∀ b ∈ frontier M a ss, NodeExcluded ps T (cutModulus M ss) b) :
    NodeExcluded ps T M a := by
  induction ss generalizing M a with
  | nil => exact h a (by simp [frontier])
  | cons s ss ih =>
    have hv' : StepOK ps M s ∧ valid ps (M*s.p) ss = true := by
      simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using hv
    apply parent_excluded hv'.1
    · apply ih hv'.2
      intro b hb
      exact h b (by simp [frontier, hb])
    · apply ih hv'.2
      intro b hb
      exact h b (by simp [frontier, hb])

theorem cut_exclusion {r T : ℕ} {ps : List ℕ} {pre post : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hv : valid ps 1 pre = true)
    (hv' : valid ps (cutModulus 1 pre) post = true)
    (h : ∀ b ∈ frontier 1 0 pre, check ps T (cutModulus 1 pre) b post = true) :
    T < A118478 r := by
  have hex : NodeExcluded ps T 1 0 := by
    apply cut_sound ps T pre hv
    intro b hb
    exact check_sound ps T post
      (cutModulus_pos pre (by decide) hv)
      (frontier_canonical pre (by decide) (by decide) hv hb)
      hv' (h b hb)
  have had := admissible_iff_prime_allocations.mp (A118478_is_admissible r)
  by_contra hn
  exact hex _ had.1 (by omega) (fun p hp => had.2 p (hps p hp)) Nat.modEq_one

theorem bad_coefficients_control :
    valid pilotPrimes 1 [⟨5,1,1⟩] = false := by decide +kernel

theorem repeated_prime_control :
    valid pilotPrimes 1 [⟨5,0,1⟩,⟨5,0,1⟩] = false := by decide +kernel

theorem subset_order_control : 4 < A118478 3 := by
  apply exclusion_of_check (ps := [3,5]) (ss := [⟨3,0,1⟩,⟨5,10,6⟩])
  · intro p hp
    apply pilot_support
    simp at hp
    rcases hp with rfl | rfl <;> decide
  · decide +kernel
  · decide +kernel

theorem cut_pilot : 4 < A118478 3 := by
  apply cut_exclusion pilot_support (pre := [⟨5,0,1⟩]) (post := [⟨3,6,10⟩,⟨2,16,15⟩])
  · decide +kernel
  · decide +kernel
  · intro b hb
    have he : b = 0 ∨ b = 4 := by
      simpa [frontier, lift] using hb
    rcases he with rfl | rfl <;> decide +kernel

def block20Primes : List ℕ := [71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block20Steps : List Step := [⟨71,0,1⟩,⟨67,3551,1207⟩,⟨61,4758,285420⟩,⟨59,15959736,1160708⟩,⟨53,376649747,530733733⟩,⟨47,29036271329,13610752185⟩,⟨43,85294047027,1748527964033⟩,⟨41,42177906254358,33008796199062⟩,⟨37,375933512267096,2405974478509408⟩,⟨31,8345723972329510,77893423741742084⟩,⟨29,431195738570357966,2069739545137718232⟩,⟨23,7502805851124228592,50018705674161523940⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block20_support : ∀ p ∈ block20Primes, p ∈ primeSupport 20 := by
  have hc : Nat.count Nat.Prime 73 = 20 := by decide
  have hn : Nat.nth Nat.Prime 20 = 73 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block20Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- First unpartitioned production pilot. Resource limits are deliberately
local. The theorem is an exact exclusion, not a timing assertion. -/
theorem block20_exclusion : (2 : ℕ)^65 < A118478 20 := by
  apply exclusion_of_check block20_support (ss := block20Steps)
  · decide +kernel
  · decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
