import PrimeComplete.Spine

/-! A two-list CRT lower bound. All data are checked by the Lean kernel.
A true tag denotes a left residue a, false a right residue b.
The input order is checked by the scan. Only membership is needed from sorting. -/
namespace PrimeComplete.Mitm

abbrev Weights := List (ℕ × ℕ)

def pick (m : ℕ) : Weights → ℕ
  | [] => 0
  | (p,w)::xs => (if p ∣ m then 0 else w) + pick m xs

def total (xs : Weights) := (xs.map Prod.snd).sum

theorem project (m p : ℕ) (xs : Weights)
    (h : ∀ x ∈ xs, x.1 = p ∨ p ∣ x.2) :
    pick m xs ≡ (if p ∣ m then 0 else total xs) [MOD p] := by
  induction xs with
  | nil => simp [pick,total,Nat.ModEq]
  | cons x xs ih =>
    rcases x with ⟨q,w⟩
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hw : (if q ∣ m then 0 else w) ≡ (if p ∣ m then 0 else w) [MOD p] := by
      rcases h (q,w) (by simp) with he|hd
      · change q = p at he
        subst q
        exact Nat.ModEq.refl _
      · have hz := Nat.modEq_zero_iff_dvd.mpr (show p ∣ w from hd)
        split_ifs <;> first | exact Nat.ModEq.refl _ | exact hz | exact hz.symm
    rw [pick]
    refine (hw.add hi).trans ?_
    by_cases hp : p ∣ m <;> simp [hp,total,Nat.ModEq]

def valid (ps : List ℕ) (l r : Weights) : Prop :=
  ∀ p ∈ ps, (∀ x ∈ l, x.1 = p ∨ p ∣ x.2) ∧
    (∀ x ∈ r, x.1 = p ∨ p ∣ x.2) ∧ total r % p = (total l + 1) % p

instance (ps : List ℕ) (l r : Weights) : Decidable (valid ps l r) := by
  unfold valid
  infer_instance

def modulus (ps : List ℕ) := ∏ p ∈ ps.toFinset, p

theorem combine {ps : List ℕ} {a b : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (h : ∀ p ∈ ps, a ≡ b [MOD p]) : a ≡ b [MOD modulus ps] := by
  have all : ∀ n : ℕ, (∀ p ∈ ps, p ∣ n) → modulus ps ∣ n := by
    intro n hn
    apply Finset.prod_primes_dvd
    · intro p hmem
      exact (hp p (List.mem_toFinset.mp hmem)).prime
    · intro p hmem
      exact hn p (List.mem_toFinset.mp hmem)
  rcases le_total a b with hab|hab
  · exact (Nat.modEq_iff_dvd' hab).mpr (all _ fun p hx => (Nat.modEq_iff_dvd' hab).mp (h p hx))
  · exact ((Nat.modEq_iff_dvd' hab).mpr (all _ fun p hx => (Nat.modEq_iff_dvd' hab).mp (h p hx).symm)).symm

abbrev Entry := ℕ × Bool

-- Fuel makes reduction structural. Even an underestimate preserves membership.
def weave : ℕ → List Entry → List Entry → List Entry
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | n+1, x::xs, y::ys =>
    if x.1 ≤ y.1 then x :: weave n xs (y::ys) else y :: weave n (x::xs) ys

theorem mem_weave (z : Entry) (n : ℕ) (xs ys : List Entry) :
    z ∈ weave n xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [weave]
  | succ n ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split <;> simp only [List.mem_cons, ih] <;> tauto

def runs (M : ℕ) (tag : Bool) : Weights → ℕ → List Entry
  | [], x => [(x % M,tag)]
  | (_,w)::xs, x =>
    weave (2^(xs.length+1)) (runs M tag xs x) (runs M tag xs (x+w))

theorem runs_mem (M m : ℕ) (tag : Bool) (xs : Weights) (x : ℕ) :
    ((x + pick m xs) % M,tag) ∈ runs M tag xs x := by
  induction xs generalizing x with
  | nil => simp [runs,pick]
  | cons y ys ih =>
    rcases y with ⟨p,w⟩
    rw [runs, mem_weave, pick]
    split
    · left
      rw [zero_add]
      exact ih x
    · right
      rw [← Nat.add_assoc]
      exact ih (x+w)

def events (M : ℕ) (l r : Weights) (u v : ℕ) : List Entry :=
  weave (2^l.length + 2^r.length) (runs M true l u) (runs M false r v)

def scan (M T : ℕ) : List (ℕ × Bool) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (a,true)::xs, lower, cut =>
      decide (lower ≤ a) && decide (cut ≤ a) && scan M T xs a cut
  | (b,false)::xs, lower, cut =>
      decide (lower ≤ b) && decide (b + T < M) && scan M T xs b (max cut (b+T+1))

theorem scan_ok {M T : ℕ} (xs : List (ℕ × Bool)) (lower cut : ℕ)
    (h : scan M T xs lower cut = true) :
    (∀ a, (a,true) ∈ xs → lower ≤ a ∧ cut ≤ a) ∧
    (∀ b, (b,false) ∈ xs → lower ≤ b ∧ b + T < M) ∧
    (∀ a, (a,true) ∈ xs → ∀ b, (b,false) ∈ xs → a ≤ b ∨ b+T < a) := by
  induction xs generalizing lower cut with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨x, _|_⟩
    · simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha,hb,hc⟩ := ih _ _ h.2
      simp only [List.mem_cons, Prod.mk.injEq, Bool.true_eq_false,
        and_false, and_true, false_or]
      refine ⟨fun a ia => ⟨h.1.1.trans (ha a ia).1, le_trans (le_max_left _ _) (ha a ia).2⟩, ?_, ?_⟩
      · rintro b (rfl|ib)
        · exact h.1
        · exact ⟨h.1.1.trans (hb b ib).1, (hb b ib).2⟩
      · rintro a ia b (rfl|ib)
        · exact Or.inr (le_trans (le_max_right _ _) (ha a ia).2)
        · exact hc a ia b ib
    · simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha,hb,hc⟩ := ih _ _ h.2
      simp only [List.mem_cons, Prod.mk.injEq, Bool.false_eq_true,
        and_false, and_true, false_or]
      refine ⟨?_, fun b ib => ⟨h.1.1.trans (hb b ib).1, (hb b ib).2⟩, ?_⟩
      · rintro a (rfl|ia)
        · exact h.1
        · exact ⟨h.1.1.trans (ha a ia).1, (ha a ia).2⟩
      · rintro a (rfl|ia) b ib
        · exact Or.inl (hb b ib).1
        · exact hc a ia b ib

def Safe (M T : ℕ) (l r : Weights) (u v : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ T → ¬ (m + (v + pick m r) ≡ u + pick m l [MOD M])

theorem splitL {M T p w u v : ℕ} {l r : Weights}
    (h0 : Safe M T l r u v) (h1 : Safe M T l r (u+w) v) :
    Safe M T ((p,w)::l) r u v := by
  intro m hm ht
  rw [pick]
  split
  · rw [zero_add]
    exact h0 m hm ht
  · rw [← Nat.add_assoc u w]
    exact h1 m hm ht

theorem splitR {M T p w u v : ℕ} {l r : Weights}
    (h0 : Safe M T l r u v) (h1 : Safe M T l r u (v+w)) :
    Safe M T l ((p,w)::r) u v := by
  intro m hm ht
  rw [pick]
  split
  · rw [zero_add]
    exact h0 m hm ht
  · rw [← Nat.add_assoc v w]
    exact h1 m hm ht

theorem of_scan {M T u v : ℕ} {l r : Weights}
    (check : scan M T (events M l r u v) 0 0 = true) : Safe M T l r u v := by
  intro m hm hh he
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
  obtain ⟨_,hb',hc⟩ := scan_ok _ _ _ check
  have hx : m+b < M := by have := (hb' b hb).2; omega
  have eq : m + b = a :=
    (Nat.mod_eq_of_lt hx).symm.trans (((Nat.mod_modEq _ M).add_left m).trans he)
  rcases hc a ha b hb with h|h <;> omega

theorem bound {s T : ℕ} (ps : List ℕ) (l r : Weights)
    (hs : ∀ p ∈ ps, p ∈ primeSupport s) (hv : valid ps l r)
    (check : Safe (modulus ps) T l r 0 0) :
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
  simpa only [zero_add] using he

end PrimeComplete.Mitm
