import PrimeComplete.Mitm.Scan

/-! Cross-check only close pairs with extra primes. The right endpoint check
excludes wraparound. Equal residues allow only a zero start. -/
namespace PrimeComplete.Mitm.Hybrid

def misses (qs : List ℕ) (m : ℕ) : Bool :=
  qs.any fun q => decide (m * (m+1) % q ≠ 0)

def look (T : ℕ) (qs : List ℕ) (b : ℕ) : List Entry → Bool
  | [] => true
  | (a,t)::xs =>
    if b+T < a then true
    else (!t || decide (a ≤ b) || misses qs (a-b)) && look T qs b xs

def sweep (M T : ℕ) (qs : List ℕ) : List Entry → ℕ → Bool
  | [], _ => true
  | (a,true)::xs, low => decide (low ≤ a) && sweep M T qs xs a
  | (b,false)::xs, low =>
    decide (low ≤ b) && decide (b+T < M) && look T qs b xs && sweep M T qs xs b

theorem lower {M T : ℕ} {qs : List ℕ} (xs : List Entry) (low : ℕ)
    (ok : sweep M T qs xs low = true) :
    ∀ z ∈ xs, low ≤ z.1 := by
  induction xs generalizing low with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨x, _|_⟩ <;>
      simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at ok
    · rintro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ok.1.1.1
      · exact le_trans ok.1.1.1 (ih _ ok.2 z h)
    · rintro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ok.1
      · exact le_trans ok.1 (ih _ ok.2 z h)

theorem look_ok {M T b a : ℕ} {qs : List ℕ} (xs : List Entry) (low : ℕ)
    (ok : sweep M T qs xs low = true) (pass : look T qs b xs = true)
    (ha : (a,true) ∈ xs) (h : b < a) (ht : a ≤ b+T) : misses qs (a-b) = true := by
  induction xs generalizing low with
  | nil => simp at ha
  | cons x xs ih =>
    rcases x with ⟨x,t⟩
    have tail : sweep M T qs xs x = true := by
      cases t <;> simp only [sweep, Bool.and_eq_true] at ok <;> exact ok.2
    have hx : ¬ b+T < x := by
      rcases List.mem_cons.mp ha with he|he
      · have : a = x := congrArg Prod.fst he
        omega
      · have : x ≤ a := lower xs x tail (a,true) he
        omega
    rw [look, if_neg hx, Bool.and_eq_true] at pass
    rcases List.mem_cons.mp ha with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa [Nat.not_le.mpr h] using pass.1
    · exact ih _ tail pass.2 he

theorem sweep_ok {M T : ℕ} {qs : List ℕ} (xs : List Entry) (low : ℕ)
    (ok : sweep M T qs xs low = true) :
    (∀ b, (b,false) ∈ xs → b+T < M) ∧
    (∀ a, (a,true) ∈ xs → ∀ b, (b,false) ∈ xs → b < a → a ≤ b+T →
      misses qs (a-b) = true) := by
  induction xs generalizing low with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨x, _|_⟩ <;>
      simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at ok
    · obtain ⟨hb,hc⟩ := ih _ ok.2
      simp only [List.mem_cons, Prod.mk.injEq, Bool.true_eq_false,
        and_false, and_true, false_or]
      constructor
      · rintro b (rfl|ib)
        · exact ok.1.1.2
        · exact hb b ib
      · rintro a ia b (rfl|ib) h ht
        · exact look_ok xs _ ok.2 ok.1.2 ia h ht
        · exact hc a ia b ib h ht
    · obtain ⟨hb,hc⟩ := ih _ ok.2
      simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
        and_false, and_true, false_or]
      refine ⟨hb, ?_⟩
      rintro a (rfl|ia) b ib h ht
      · exact False.elim ((Nat.not_lt.mpr (lower xs _ ok.2 (b,false) ib)) h)
      · exact hc a ia b ib h ht

def Safe (qs : List ℕ) (M T : ℕ) (l r : Weights) (u v : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ T → misses qs m = false → ¬ (m + (v + pick m r) ≡ u + pick m l [MOD M])

theorem splitL {M T p w u v : ℕ} {l r : Weights} {qs : List ℕ}
    (h0 : Safe qs M T l r u v) (h1 : Safe qs M T l r (u+w) v) :
    Safe qs M T ((p,w)::l) r u v := by
  intro m hm ht hz
  rw [pick]
  split
  · rw [zero_add]
    exact h0 m hm ht hz
  · rw [← Nat.add_assoc u w]
    exact h1 m hm ht hz

theorem splitR {M T p w u v : ℕ} {l r : Weights} {qs : List ℕ}
    (h0 : Safe qs M T l r u v) (h1 : Safe qs M T l r u (v+w)) :
    Safe qs M T l ((p,w)::r) u v := by
  intro m hm ht hz
  rw [pick]
  split
  · rw [zero_add]
    exact h0 m hm ht hz
  · rw [← Nat.add_assoc v w]
    exact h1 m hm ht hz

theorem of_scan {M T u v : ℕ} {l r : Weights} {qs : List ℕ}
    (check : sweep M T qs (events M l r u v) 0 = true) : Safe qs M T l r u v := by
  intro m hm hh hz he
  let a := (u + pick m l) % M
  let b := (v + pick m r) % M
  have ha : (a,true) ∈ events M l r u v := by
    unfold events
    rw [mem_weave]
    exact Or.inl (runs_mem M m true l u)
  have hb : (b,false) ∈ events M l r u v := by
    unfold events
    rw [mem_weave]
    exact Or.inr (runs_mem M m false r v)
  obtain ⟨hb',hc⟩ := sweep_ok _ _ _ check
  have hx : m+b < M := by have := hb' b hb; omega
  have eq : m + b = a :=
    (Nat.mod_eq_of_lt hx).symm.trans (((Nat.mod_modEq _ M).add_left m).trans he)
  have h := hc a ha b hb (by omega) (by omega)
  rw [show a-b=m by omega,hz] at h
  contradiction

theorem bound {s T : ℕ} (ps qs : List ℕ) (l r : Weights)
    (hq : ∀ p ∈ qs, p ∈ primeSupport s)
    (hs : ∀ p ∈ ps, p ∈ primeSupport s) (hv : valid ps l r)
    (check : Safe qs (modulus ps) T l r 0 0) :
    T < A118478 s := by
  let m := A118478 s
  have hm : admissible s m := A118478_is_admissible s
  have hp := fun p h => (mem_primeSupport.mp (hs p h)).2
  let M := modulus ps
  have he : m + pick m r ≡ pick m l [MOD M] := by
    apply combine hp
    intro p h
    obtain ⟨hl,hr,hw⟩ := hv p h
    have el := project m p l hl
    have er := project m p r hr
    have hd : p ∣ m * (m+1) :=
      dvd_trans (Finset.dvd_prod_of_mem (fun x : ℕ => x) (hs p h)) hm.2
    by_cases h0 : p ∣ m
    · rw [if_pos h0] at el er
      exact ((Nat.modEq_zero_iff_dvd.mpr h0).add er).trans (by simpa using el.symm)
    · rw [if_neg h0] at el er
      have h1 := Nat.modEq_zero_iff_dvd.mpr (((hp p h).dvd_mul.mp hd).resolve_left h0)
      have ew : total r ≡ total l + 1 [MOD p] := hw
      refine (er.add_left m).trans ((ew.add_left m).trans ?_)
      rw [show m + (total l + 1) = (m+1) + total l by omega]
      exact (h1.add_right _).trans (by simpa using el.symm)
  by_contra! hh
  apply check m hm.1 hh
  · apply Bool.eq_false_iff.mpr
    intro hbad
    obtain ⟨q,h,hbad'⟩ := List.any_eq_true.mp hbad
    have hd : q ∣ m * (m+1) :=
      dvd_trans (Finset.dvd_prod_of_mem (fun x : ℕ => x) (hq q h)) hm.2
    simp [Nat.mod_eq_zero_of_dvd hd] at hbad'
  · simpa only [zero_add] using he

end PrimeComplete.Mitm.Hybrid
