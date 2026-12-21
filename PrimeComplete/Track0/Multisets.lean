import PrimeComplete.Track0.Factorials

/-!
# Finite Hickerson certificate

Search sorted lists of factorial arguments, dividing the remaining
target by a factorial at each step. Completeness is proved separately
from the finite kernel computation.
-/
namespace PrimeComplete.Track0

def factorialReps : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, t, _ => if t = 1 then [[]] else []
  | f+1, t, cap =>
    (if t = 1 then [[]] else []) ++
      (List.range (cap+1)).flatMap (fun a =>
        if 2 ≤ a ∧ a.factorial ∣ t then
          (factorialReps f (t/a.factorial) a).map (fun as => a::as)
        else [])

theorem factorialReps_complete {fuel t cap : ℕ} {as : List ℕ}
    (hlen : as.length ≤ fuel) (hsort : as.Pairwise (· ≥ ·))
    (hentries : ∀ a ∈ as, 2 ≤ a ∧ a ≤ cap)
    (ht : t = (as.map Nat.factorial).prod) :
    as ∈ factorialReps fuel t cap := by
  induction fuel generalizing t cap as with
  | zero =>
    have he : as = [] := List.length_eq_zero_iff.mp (by omega)
    subst as
    simp at ht
    simp [factorialReps, ht]
  | succ f ih =>
    cases as with
    | nil =>
      simp at ht
      simp [factorialReps, ht]
    | cons a as =>
      have ha := hentries a (by simp)
      have hsort' := List.pairwise_cons.mp hsort
      have hprod : t = a.factorial * (as.map Nat.factorial).prod := by
        simpa only [List.map_cons, List.prod_cons] using ht
      have hd : a.factorial ∣ t := ⟨_,hprod⟩
      have hquot : t/a.factorial = (as.map Nat.factorial).prod := by
        rw [hprod, Nat.mul_div_cancel_left _ (Nat.factorial_pos a)]
      have htail : ∀ d ∈ as, 2 ≤ d ∧ d ≤ a := by
        intro d hd
        exact ⟨(hentries d (List.mem_cons_of_mem a hd)).1, hsort'.1 d hd⟩
      have hlen' : as.length ≤ f := by simp at hlen; omega
      have hm := ih hlen' hsort'.2 htail hquot
      simp only [factorialReps]
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (by omega),?_⟩
      rw [if_pos ⟨ha.1,hd⟩]
      exact List.mem_map.mpr ⟨as,hm,rfl⟩

theorem two_pow_length_le_prod {as : List ℕ}
    (hmin : ∀ a ∈ as, 2 ≤ a) :
    2 ^ as.length ≤ (as.map Nat.factorial).prod := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha : 2 ≤ a.factorial := by
      have h := Nat.factorial_le (hmin a (by simp))
      norm_num at h
      exact h
    have ht := ih (fun d hd => hmin d (List.mem_cons_of_mem a hd))
    simp only [List.length_cons, pow_succ, List.map_cons,List.prod_cons]
    calc
      _ ≤ (as.map Nat.factorial).prod * a.factorial := by gcongr
      _ = _ := by ring

def AllowedRepresentation (n k : ℕ) (as : List ℕ) : Prop :=
  (n = 8 ∧ k = 2 ∧ as = [3,3,2]) ∨
  (n = 15 ∧ k = 2 ∧ as = [5,2]) ∨
  (n = 8 ∧ k = 3 ∧ as = [6]) ∨
  (n = 8 ∧ k = 3 ∧ as = [5,3])

instance (n k : ℕ) (as : List ℕ) : Decidable (AllowedRepresentation n k as) := by
  unfold AllowedRepresentation
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem multiset_check :
    ∀ k : Fin 5, ∀ n ∈ shortStarts k.val,
      ∀ as ∈ factorialReps 84 (block n k.val) (min 24 (n-1)),
        2 ≤ k.val → AllowedRepresentation n k.val as := by decide +kernel

theorem finite_multiset_certificate : ShortMultisetCertificate := by
  intro k n hk hk4 hm as hsort hentries he
  have hlt := short_block_lt_factorial25 (short_start_bound hm) hk hk4
  have hpow := two_pow_length_le_prod (fun a ha => (hentries a ha).1)
  have hpos : 0 < (as.map Nat.factorial).prod :=
    lt_of_lt_of_le (by positivity : 0 < 2 ^ as.length) hpow
  have hlen : as.length ≤ 84 := by
    by_contra hnot
    have hbig : 2^84 ≤ (2 : ℕ)^as.length := by
      gcongr <;> omega
    have hnum : (25 : ℕ).factorial < 2^84 := by decide
    omega
  have hcap : ∀ a ∈ as, 2 ≤ a ∧ a ≤ min 24 (n-1) := by
    intro a ha
    obtain ⟨ha2,han⟩ := hentries a ha
    have hd : a.factorial ∣ (as.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have hle := Nat.le_of_dvd hpos hd
    have ha24 : a ≤ 24 := by
      by_contra hnot
      have hf := Nat.factorial_le (show 25 ≤ a by omega)
      omega
    exact ⟨ha2,le_min ha24 (by omega)⟩
  have hf := factorialReps_complete hlen hsort hcap he
  exact multiset_check ⟨k,by omega⟩ n hm as hf hk

theorem hickerson_of_forced_exclusion (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) (exclude : ForcedExclusion)
    {b c a : ℕ} {as : List ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (hmax : ∀ d ∈ as, d ≤ a) (hmin : ∀ d ∈ as, 2 ≤ d)
    (hsort : (a::as).Pairwise (· ≥ ·))
    (he : c.factorial = ((b::a::as).map Nat.factorial).prod) :
    (b = 7 ∧ c = 9 ∧ a::as = [3,3,2]) ∨
    (b = 14 ∧ c = 16 ∧ a::as = [5,2]) ∨
    (b = 7 ∧ c = 10 ∧ a::as = [6]) ∨
    (b = 7 ∧ c = 10 ∧ a::as = [5,3]) :=
  hickerson_of_exclusion terminal cert
    (composite_exclusion_implies_factorial_product (forced_iff_composite_exclusion.mp exclude))
    finite_multiset_certificate ha hab hbc hmax hmin hsort he

#print axioms factorialReps_complete
#print axioms finite_multiset_certificate
#print axioms hickerson_of_forced_exclusion

end PrimeComplete.Track0
