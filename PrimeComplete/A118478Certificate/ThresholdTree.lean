import PrimeComplete.A118478Certificate.Foundations

/-! A kernel-only threshold exclusion checker. Each CRT step carries
two coefficients; the checker validates their residues and coprimality.
Stopping requires the strict inequality T < M, including for residue 0.
A successful check excludes every positive candidate <= T, not merely
the candidates emitted by an external generator. -/

namespace PrimeComplete.A118478Certificate.ThresholdTree

structure Step where
  p : ℕ
  u : ℕ
  v : ℕ
  deriving Repr

def StepOK (ps : List ℕ) (M : ℕ) (s : Step) : Prop :=
  1 < s.p ∧ s.p ∈ ps ∧ M.Coprime s.p ∧
  (s.u ≡ 1 [MOD M]) ∧ (s.u ≡ 0 [MOD s.p]) ∧
  (s.v ≡ 0 [MOD M]) ∧ (s.v ≡ 1 [MOD s.p])

instance (ps : List ℕ) (M : ℕ) (s : Step) : Decidable (StepOK ps M s) := by
  unfold StepOK
  infer_instance

def valid (ps : List ℕ) (M : ℕ) : List Step → Bool
  | [] => true
  | s::ss => decide (StepOK ps M s) && valid ps (M*s.p) ss

def lift (M a : ℕ) (s : Step) (t : ℕ) : ℕ :=
  (a*s.u+t*s.v) % (M*s.p)

def Alloc (ps : List ℕ) (k : ℕ) : Prop :=
  ∀ p ∈ ps, p ∣ k ∨ p ∣ k+1

def allAlloc (ps : List ℕ) (k : ℕ) : Bool :=
  ps.all (fun p => decide (p ∣ k ∨ p ∣ k+1))

theorem allAlloc_of_Alloc {ps : List ℕ} {k : ℕ} (h : Alloc ps k) :
    allAlloc ps k = true := by
  unfold allAlloc
  apply List.all_eq_true.mpr
  intro p hp
  exact decide_eq_true (h p hp)

theorem lift_lt {ps : List ℕ} {M a t : ℕ} {s : Step}
    (hM : 0 < M) (hs : StepOK ps M s) :
    lift M a s t < M*s.p := by
  unfold lift
  exact Nat.mod_lt _ (Nat.mul_pos hM (by have := hs.1; omega))

/-- Every candidate with the two specified residues follows this lift. -/
theorem lift_complete {ps : List ℕ} {M a k t : ℕ} {s : Step}
    (hs : StepOK ps M s) (ha : k ≡ a [MOD M]) (ht : k ≡ t [MOD s.p]) :
    k ≡ lift M a s t [MOD M*s.p] := by
  obtain ⟨_,_,hc,huM,hup,hvM,hvp⟩ := hs
  have hm : a*s.u+t*s.v ≡ k [MOD M] := by
    have hh := (ha.symm.mul huM).add (hvM.mul_left t)
    simpa using hh
  have hp : a*s.u+t*s.v ≡ k [MOD s.p] := by
    have hh := (hup.mul_left a).add (ht.symm.mul hvp)
    simpa using hh
  exact ((Nat.mod_modEq _ _).trans
    ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hm,hp⟩)).symm

/-- Only one representative is possible when both are below the modulus.
In particular zero cannot hide the positive representative M. -/
theorem terminal_unique {T M a k : ℕ}
    (hTM : T < M) (ha : a < M) (hk : k ≤ T)
    (h : k ≡ a [MOD M]) : k = a :=
  h.eq_of_lt_of_lt (hk.trans_lt hTM) ha

def terminal (ps : List ℕ) (T a : ℕ) : Bool :=
  !(decide (0 < a ∧ a ≤ T) && allAlloc ps a)

/-- True means exclusion, false means failure to certify.
Exhausting the list before the modulus crosses T fails closed. -/
def check (ps : List ℕ) (T : ℕ) (M a : ℕ) : List Step → Bool
  | [] => if T < M then terminal ps T a else false
  | s::ss => if T < M then terminal ps T a else
      check ps T (M*s.p) (lift M a s 0) ss &&
      check ps T (M*s.p) (lift M a s (s.p-1)) ss

def NodeExcluded (ps : List ℕ) (T M a : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ T → Alloc ps k → (k ≡ a [MOD M]) → False

theorem terminal_sound {ps : List ℕ} {T M a : ℕ}
    (hTM : T < M) (ha : a < M) (h : terminal ps T a = true) :
    NodeExcluded ps T M a := by
  intro k hk hT hall hm
  have he := terminal_unique hTM ha hT hm
  subst k
  simp [terminal, hk, hT, allAlloc_of_Alloc hall] at h

/-- Soundness for arbitrary subtrees, suitable for independent chunks. -/
theorem check_sound (ps : List ℕ) (T : ℕ) (ss : List Step)
    {M a : ℕ} (hM : 0 < M) (ha : a < M)
    (hv : valid ps M ss = true) (hh : check ps T M a ss = true) :
    NodeExcluded ps T M a := by
  induction ss generalizing M a with
  | nil =>
    by_cases hTM : T < M
    · exact terminal_sound hTM ha (by simpa [check,hTM] using hh)
    · simp [check,hTM] at hh
  | cons s ss ih =>
    by_cases hTM : T < M
    · exact terminal_sound hTM ha (by simpa [check,hTM] using hh)
    · have hv' : StepOK ps M s ∧ valid ps (M*s.p) ss = true := by
        simpa only [valid, Bool.and_eq_true, decide_eq_true_eq] using hv
      have hh' : check ps T (M*s.p) (lift M a s 0) ss = true ∧
          check ps T (M*s.p) (lift M a s (s.p-1)) ss = true := by
        simpa only [check, if_neg hTM, Bool.and_eq_true] using hh
      have hMp : 0 < M*s.p := Nat.mul_pos hM (by have := hv'.1.1; omega)
      have hleft := ih hMp (lift_lt hM hv'.1) hv'.2 hh'.1
      have hright := ih hMp (lift_lt hM hv'.1) hv'.2 hh'.2
      intro k hk hT hall hm
      rcases hall s.p hv'.1.2.1 with hd | hd
      · exact hleft k hk hT hall
          (lift_complete hv'.1 hm (Nat.modEq_zero_iff_dvd.mpr hd))
      · have hmod := mod_eq_pred_of_dvd_succ hv'.1.1 hd
        have ht : k ≡ s.p-1 [MOD s.p] := by
          change k % s.p = (s.p-1) % s.p
          rw [hmod, Nat.mod_eq_of_lt (by have := hv'.1.1; omega)]
        exact hright k hk hT hall (lift_complete hv'.1 hm ht)

/-- A supplied list need only be a subset of the order's prime support.
Omitting a prime weakens the test; it cannot create a false exclusion. -/
theorem exclusion_of_check {r T : ℕ} {ps : List ℕ} {ss : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hv : valid ps 1 ss = true) (hh : check ps T 1 0 ss = true) :
    T < A118478 r := by
  have h := check_sound ps T ss (by decide : 0 < (1 : ℕ))
    (by decide : (0 : ℕ) < 1) hv hh
  have had := admissible_iff_prime_allocations.mp (A118478_is_admissible r)
  by_contra hn
  exact h _ had.1 (by omega) (fun p hp => had.2 p (hps p hp)) Nat.modEq_one

def pilotPrimes : List ℕ := [5,3,2]
def pilotSteps : List Step := [⟨5,0,1⟩,⟨3,6,10⟩,⟨2,16,15⟩]

theorem pilot_support : ∀ p ∈ pilotPrimes, p ∈ primeSupport 3 := by
  intro p hp
  have hn : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
  rw [mem_primeSupport, hn]
  simp [pilotPrimes] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem pilot_exclusion : 4 < A118478 3 := by
  apply exclusion_of_check pilot_support (ss := pilotSteps)
  · decide +kernel
  · decide +kernel

/-- At T=5 the first modulus equals the threshold. The checker must
continue, and it finds the admissible representative 5. -/
theorem pilot_positive_control : check pilotPrimes 5 1 0 pilotSteps = false := by
  decide +kernel

theorem pilot_exhaustion_control : check pilotPrimes 5 1 0 [] = false := by
  decide +kernel

theorem pilot_exact : A118478 3 = 5 := by
  have had : admissible 3 5 := by
    apply admissible_iff_prime_allocations.mpr
    refine ⟨by decide, ?_⟩
    intro p hp
    rw [mem_primeSupport, Nat.nth_prime_three_eq_seven] at hp
    have hlt := hp.1
    have hprime := hp.2
    interval_cases p <;> (norm_num at hprime <;> norm_num)
  have hle := A118478_le_of_admissible had
  have hlo := pilot_exclusion
  omega

end PrimeComplete.A118478Certificate.ThresholdTree
