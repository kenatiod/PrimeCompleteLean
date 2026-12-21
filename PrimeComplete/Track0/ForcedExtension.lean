import PrimeComplete.Track0.Support

/-!
# Track 0 v0.3: forced prime-support extension

The right boundary is a parameter q with a next-prime specification.
This keeps the computational recurrence executable, without making it
depend on a noncomputable choice of next prime.
-/
namespace PrimeComplete.Track0

/-- The first multiple of p at or above n (for positive p). -/
def landing (n p : ℕ) : ℕ := n + (p - n % p) % p

theorem landing_ge (n p : ℕ) : n ≤ landing n p := by
  unfold landing
  omega

theorem landing_lt_add {n p : ℕ} (hp : 0 < p) :
    landing n p < n + p := by
  unfold landing
  have := Nat.mod_lt (p - n % p) hp
  omega

theorem dvd_landing {n p : ℕ} (hp : 0 < p) : p ∣ landing n p := by
  unfold landing
  by_cases h : n % p = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
    exact Nat.dvd_iff_mod_eq_zero.mpr h
  · have hlt := Nat.mod_lt n hp
    have hsub : p - n % p < p := by omega
    rw [Nat.mod_eq_of_lt hsub]
    refine ⟨n / p + 1, ?_⟩
    rw [Nat.mul_succ]
    have he := Nat.mod_add_div n p
    omega

theorem landing_le_of_dvd {n p j : ℕ} (hp : 0 < p)
    (hnj : n ≤ j) (hd : p ∣ j) : landing n p ≤ j := by
  by_contra h
  have hj : j < landing n p := by omega
  let d := j - n
  have he : j = n + d := by dsimp [d]; omega
  have hlt := Nat.mod_lt n hp
  have hdlt : d < p := by
    have := landing_lt_add (n := n) hp
    omega
  have hsum : n % p + d < p := by
    have hs := Nat.mod_lt (p - n % p) hp
    have hm : (p - n % p) % p ≤ p - n % p := Nat.mod_le _ _
    unfold landing at hj
    omega
  have hz := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [he, Nat.add_mod, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hsum] at hz
  have hn0 : n % p = 0 := by omega
  simp [landing, hn0] at hj
  omega

/-- Exact prime-divisor criterion in landing coordinates. -/
theorem prime_dvd_through_iff_landing {n x p : ℕ} (hp : p.Prime) :
    p ∣ through n x ↔ landing n p ≤ x := by
  rw [prime_dvd_through_iff hp]
  constructor
  · rintro ⟨j, hj, hx, hd⟩
    exact le_trans (landing_le_of_dvd hp.pos hj hd) hx
  · intro h
    exact ⟨landing n p, landing_ge n p, h, dvd_landing hp.pos⟩

/-- Greatest prime factor of the endpoint block, with default 0.
The bound x is valid whenever all factors are positive. -/
def support (n x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter (fun p => p.Prime ∧ p ∣ through n x)

def G (n x : ℕ) : ℕ := (support n x).sup id

def R (n P : ℕ) : ℕ :=
  ((Finset.range (P+1)).filter Nat.Prime).sup (landing n)

theorem mem_support_iff {n x p : ℕ} (hn : 1 ≤ n) :
    p ∈ support n x ↔ p.Prime ∧ p ∣ through n x := by
  simp only [support, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, hd⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨j, hj, hx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
    have hle := Nat.le_of_dvd (show 0 < j by omega) hdj
    exact ⟨by omega, hp, hd⟩

theorem le_G_of_dvd {n x p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hd : p ∣ through n x) : p ≤ G n x := by
  exact Finset.le_sup (f := id) ((mem_support_iff hn).mpr ⟨hp, hd⟩)

theorem G_le {n x b : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ through n x → p ≤ b) :
    G n x ≤ b := by
  apply Finset.sup_le
  intro p hp
  simp only [support, Finset.mem_filter, Finset.mem_range] at hp
  exact h p hp.2.1 hp.2.2

theorem G_mono {n x y : ℕ} (hn : 1 ≤ n) (hxy : x ≤ y) :
    G n x ≤ G n y := by
  apply G_le
  intro p hp hd
  exact le_G_of_dvd hn hp (support_mono hp hxy hd)

theorem G_ge_two {n x : ℕ} (hn : 1 ≤ n) (hx : n + 1 ≤ x) :
    2 ≤ G n x := by
  apply le_G_of_dvd hn (by decide : Nat.Prime 2)
  apply (prime_dvd_through_iff (by decide : Nat.Prime 2)).mpr
  by_cases h : 2 ∣ n
  · exact ⟨n, le_rfl, by omega, h⟩
  · exact ⟨n+1, by omega, hx, by omega⟩

theorem R_le_iff {n P x : ℕ} :
    R n P ≤ x ↔ ∀ p : ℕ, p.Prime → p ≤ P → landing n p ≤ x := by
  constructor
  · intro h p hp hP
    have hm : p ∈ (Finset.range (P+1)).filter Nat.Prime := by
      simp [hp]; omega
    exact le_trans (Finset.le_sup (f := landing n) hm) h
  · intro h
    apply Finset.sup_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact h p hp.2 (by omega)

theorem R_mono {n P Q : ℕ} (h : P ≤ Q) : R n P ≤ R n Q := by
  apply R_le_iff.mpr
  intro p hp hpP
  exact R_le_iff.mp le_rfl p hp (le_trans hpP h)

/-- Memo required-extension lemma: every complete extension must reach R. -/
theorem required_extension {n x u : ℕ} (hn : 1 ≤ n)
    (hxu : x ≤ u) (hpc : PC (through n u)) : R n (G n x) ≤ u := by
  obtain ⟨b, hb, h⟩ := hpc
  have hG : G n x ≤ b := by
    apply G_le
    intro p hp hd
    exact (h p hp).mp (support_mono hp hxu hd)
  apply R_le_iff.mpr
  intro p hp hpG
  exact (prime_dvd_through_iff_landing hp).mp ((h p hp).mpr (le_trans hpG hG))

/-- Fixed-point criterion. No monotonicity of PC is assumed. -/
theorem pc_iff_required_le {n x : ℕ} (hn : 1 ≤ n) (hx : n + 1 ≤ x) :
    PC (through n x) ↔ R n (G n x) ≤ x := by
  constructor
  · exact required_extension hn le_rfl
  · intro h
    refine ⟨G n x, G_ge_two hn hx, ?_⟩
    intro p hp
    constructor
    · exact le_G_of_dvd hn hp
    · intro hpG
      exact (prime_dvd_through_iff_landing hp).mpr (R_le_iff.mp h p hp hpG)

def NextPrime (n q : ℕ) : Prop :=
  q.Prime ∧ n < q ∧ ∀ p : ℕ, p.Prime → n < p → q ≤ p

theorem exists_nextPrime (n : ℕ) : ∃ q, NextPrime n q := by
  have he : ∃ p : ℕ, p.Prime ∧ n < p := by
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨p, hprime, by omega⟩
  let q := Nat.find he
  have hq := Nat.find_spec he
  exact ⟨q, hq.1, hq.2, fun p hp hnp => Nat.find_min' he ⟨hp, hnp⟩⟩

def Eligible (n q : ℕ) : Prop :=
  Composite n ∧ NextPrime n q ∧ n+4 < q

theorem compositeInterval_iff {n q x : ℕ} (hn : Composite n)
    (hq : NextPrime n q) (hx : n ≤ x) :
    CompositeInterval n x ↔ x < q := by
  constructor
  · intro h
    by_contra hnot
    exact (h q (by have := hq.2.1; omega) (by omega)).2 hq.1
  · intro h j hj hxj
    refine ⟨by have := hn.1; omega, ?_⟩
    intro hp
    by_cases hjn : j = n
    · subst j
      exact hn.2 hp
    · have := hq.2.2 j hp (by omega)
      omega

/-- The recurrence is frozen once it crosses the supplied boundary. -/
def advance (n q x : ℕ) : ℕ :=
  if q ≤ x then x else max x (R n (G n x))

def run (n q : ℕ) : ℕ → ℕ
  | 0 => n+4
  | t+1 => advance n q (run n q t)

theorem advance_ge (n q x : ℕ) : x ≤ advance n q x := by
  unfold advance
  split <;> omega

theorem run_ge_start (n q t : ℕ) : n+4 ≤ run n q t := by
  induction t with
  | zero => rfl
  | succ t ih => exact le_trans ih (advance_ge n q _)

def Candidate (n q u : ℕ) : Prop :=
  n+4 ≤ u ∧ u < q ∧ PC (through n u)

theorem run_le_candidate {n q u : ℕ} (hn : 1 ≤ n)
    (hu : Candidate n q u) (t : ℕ) : run n q t ≤ u := by
  induction t with
  | zero => exact hu.1
  | succ t ih =>
    change advance n q (run n q t) ≤ u
    have hR := required_extension hn ih hu.2.2
    unfold advance
    split <;> omega

theorem fixed_iff_pc {n q x : ℕ} (hn : 1 ≤ n) (hx : n+4 ≤ x)
    (hq : x < q) :
    advance n q x = x ↔ PC (through n x) := by
  rw [pc_iff_required_le hn (by omega)]
  simp only [advance, if_neg (show ¬ q ≤ x by omega)]
  omega

theorem run_fixed_or_large (n q t : ℕ) :
    (∃ i ≤ t, q ≤ run n q i ∨ advance n q (run n q i) = run n q i)
      ∨ t ≤ run n q t := by
  induction t with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ t ih =>
    rcases ih with ⟨i, hi, h⟩ | ih
    · exact Or.inl ⟨i, by omega, h⟩
    · by_cases h : q ≤ run n q t ∨ advance n q (run n q t) = run n q t
      · exact Or.inl ⟨t, by omega, h⟩
      · right
        have hge := advance_ge n q (run n q t)
        change t+1 ≤ advance n q (run n q t)
        omega

theorem run_terminates (n q : ℕ) :
    ∃ i ≤ q, q ≤ run n q i ∨ advance n q (run n q i) = run n q i := by
  rcases run_fixed_or_large n q q with h | h
  · exact h
  · exact ⟨q, le_rfl, Or.inl h⟩

/-- Exact dichotomy: crossing excludes all candidates; otherwise the
fixed point is a candidate and is the least such endpoint. -/
theorem forced_dichotomy {n q : ℕ} (hn : 1 ≤ n) :
    (∃ t ≤ q, q ≤ run n q t) ∨
    (∃ t ≤ q, Candidate n q (run n q t) ∧
      ∀ u, Candidate n q u → run n q t ≤ u) := by
  obtain ⟨t, ht, h⟩ := run_terminates n q
  by_cases hc : q ≤ run n q t
  · exact Or.inl ⟨t, ht, hc⟩
  · have hf := h.resolve_left hc
    have hs := run_ge_start n q t
    have hp := (fixed_iff_pc hn hs (by omega)).mp hf
    exact Or.inr ⟨t, ht, ⟨hs, by omega, hp⟩, fun u hu => run_le_candidate hn hu t⟩

theorem crossing_iff_no_candidate {n q : ℕ} (hn : 1 ≤ n) :
    (∃ t ≤ q, q ≤ run n q t) ↔ ¬ ∃ u, Candidate n q u := by
  constructor
  · rintro ⟨t, ht, hc⟩ ⟨u, hu⟩
    have := run_le_candidate hn hu t
    have := hu.2.1
    omega
  · intro h
    rcases forced_dichotomy (q := q) hn with hc | ⟨t, ht, hu, _⟩
    · exact hc
    · exact False.elim (h ⟨_, hu⟩)

/-- One-step sufficient condition (not a universal theorem). -/
theorem one_step_exclusion {n q : ℕ} (hn : 1 ≤ n)
    (hR : q ≤ R n (G n (n+4))) : ¬ ∃ u, Candidate n q u := by
  rintro ⟨u, hu⟩
  have h := required_extension hn hu.1 hu.2.2
  have := hu.2.1
  omega

/-- Missing-prime witness for the remaining part of a gap. -/
def Missing (n q p : ℕ) : Prop := p.Prime ∧ q ≤ landing n p

theorem exists_missing {n q : ℕ} (hn : 1 ≤ n) (hq : NextPrime n q) :
    ∃ p, Missing n q p := by
  refine ⟨q, hq.1, ?_⟩
  have hle := landing_le_of_dvd hq.1.pos (le_of_lt hq.2.1) (dvd_refl q)
  have hge := landing_ge n q
  have hd := dvd_landing (n := n) hq.1.pos
  have hp := Nat.le_of_dvd (show 0 < landing n q by omega) hd
  omega

noncomputable def threshold (n q : ℕ) : ℕ :=
  sInf {p : ℕ | Missing n q p}

theorem threshold_spec {n q : ℕ} (hn : 1 ≤ n) (hq : NextPrime n q) :
    Missing n q (threshold n q) ∧
      ∀ p, Missing n q p → threshold n q ≤ p := by
  have he : ∃ p, Missing n q p := exists_missing hn hq
  have hs : ({p : ℕ | Missing n q p} : Set ℕ).Nonempty := he
  exact ⟨Nat.sInf_mem hs, fun p hp => Nat.sInf_le hp⟩

theorem threshold_gt_remaining {n q : ℕ} (hn : 1 ≤ n) (hq : NextPrime n q) :
    q - n < threshold n q := by
  obtain ⟨ht, _⟩ := threshold_spec hn hq
  have hlt := landing_lt_add (n := n) ht.1.pos
  have := ht.2
  have := hq.2.1
  omega

theorem R_ge_iff_threshold {n q P : ℕ} (hn : 1 ≤ n) (hq : NextPrime n q) :
    q ≤ R n P ↔ threshold n q ≤ P := by
  obtain ⟨ht, hmin⟩ := threshold_spec hn hq
  constructor
  · intro h
    by_contra hnot
    have hR : R n P ≤ q-1 := by
      apply R_le_iff.mpr
      intro p hp hpP
      by_contra hbad
      have hm : Missing n q p := ⟨hp, by have := hq.2.1; omega⟩
      have := hmin p hm
      omega
    have := hq.2.1
    omega
  · intro h
    have hh := R_le_iff.mp (show R n P ≤ R n P from le_rfl) _ ht.1 h
    exact le_trans ht.2 hh

/-- Main open proposition. It is NOT asserted as an axiom. -/
def ForcedExclusion : Prop :=
  ∀ n q, Eligible n q → ∃ t ≤ q, q ≤ run n q t

/-- Stronger open proposition (two steps suffice). -/
def TwoStepExclusion : Prop :=
  ∀ n q, Eligible n q → q ≤ run n q 1 ∨ q ≤ run n q 2

def CompositeBlockExclusion : Prop :=
  ∀ n x, n+4 ≤ x → CompositeInterval n x → ¬ PC (through n x)

theorem forced_iff_composite_exclusion :
    ForcedExclusion ↔ CompositeBlockExclusion := by
  constructor
  · intro h n x hx hc hp
    have hn := hc n le_rfl (by omega)
    obtain ⟨q, hq⟩ := exists_nextPrime n
    have hlt := (compositeInterval_iff hn hq (by omega)).mp hc
    have he : Eligible n q := ⟨hn, hq, by omega⟩
    exact (crossing_iff_no_candidate (q := q) (by have := hn.1; omega)).mp
      (h n q he) ⟨x, hx, hlt, hp⟩
  · intro h n q he
    have hn := he.1
    apply (crossing_iff_no_candidate (n := n) (q := q) (by have := hn.1; omega)).mpr
    rintro ⟨u, hu⟩
    exact h n u hu.1 ((compositeInterval_iff hn he.2.1 (by have := hu.1; omega)).mpr hu.2.1) hu.2.2

theorem two_step_implies_forced (h : TwoStepExclusion) : ForcedExclusion := by
  intro n q he
  have hb := he.2.2
  rcases h n q he with h1 | h2
  · exact ⟨1, by omega, h1⟩
  · exact ⟨2, by omega, h2⟩

section
set_option maxRecDepth 32768
set_option maxHeartbeats 0

-- Evaluate the individual factorizations once and reuse the two steps.
private theorem g1334 : G 1330 1334 = 43 := by
  apply Nat.le_antisymm
  · have h : ∀ i : Fin 5, ∀ p ∈ (1330 + i.val).primeFactors, p ≤ 43 := by decide +kernel
    apply G_le
    intro p hp hd
    obtain ⟨j, hj, hx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
    have hmem : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdj, by omega⟩
    have h' := h ⟨j - 1330, by omega⟩
    apply h' p
    change p ∈ (1330 + (j - 1330)).primeFactors
    rw [Nat.add_sub_of_le hj]
    exact hmem
  · exact le_G_of_dvd (by decide) (by decide) ((prime_dvd_through_iff_landing
      (by decide : Nat.Prime 43)).mpr (by decide +kernel))

private theorem g1353 : G 1330 1353 = 673 := by
  apply Nat.le_antisymm
  · have h : ∀ i : Fin 24, ∀ p ∈ (1330 + i.val).primeFactors, p ≤ 673 := by decide +kernel
    apply G_le
    intro p hp hd
    obtain ⟨j, hj, hx, hdj⟩ := (prime_dvd_through_iff hp).mp hd
    have hmem : p ∈ j.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdj, by omega⟩
    have h' := h ⟨j - 1330, by omega⟩
    apply h' p
    change p ∈ (1330 + (j - 1330)).primeFactors
    rw [Nat.add_sub_of_le hj]
    exact hmem
  · exact le_G_of_dvd (by decide) (by decide) ((prime_dvd_through_iff_landing
      (by decide : Nat.Prime 673)).mpr (by decide +kernel))

private theorem r43 : R 1330 43 = 1353 := by decide +kernel
private theorem r673 : R 1330 673 = 1983 := by decide +kernel

theorem run_1330_one : run 1330 1361 1 = 1353 := by
  change advance 1330 1361 1334 = _
  unfold advance
  rw [g1334, r43]
  decide

theorem run_1330_two : run 1330 1361 2 = 1983 := by
  change advance 1330 1361 (run 1330 1361 1) = _
  rw [run_1330_one]
  unfold advance
  rw [g1353, r673]
  decide

/-- Full statement of the numerical counterexample to universal one-step exclusion. -/
theorem nextPrime_1330 : NextPrime 1330 1361 := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  intro p hp hnp
  by_contra h
  have hlt : p < 1361 := by omega
  interval_cases p <;> revert hp <;> decide +kernel

theorem not_universal_one_step :
    ¬ (∀ n q, Eligible n q → q ≤ R n (G n (n+4))) := by
  intro h
  have he : Eligible 1330 1361 := ⟨⟨by decide,by decide +kernel⟩,nextPrime_1330,by decide⟩
  have hbad : ¬ 1361 ≤ R 1330 (G 1330 (1330+4)) := by
    change ¬ 1361 ≤ R 1330 (G 1330 1334)
    rw [g1334, r43]
    decide
  exact hbad (h 1330 1361 he)

end

#print axioms required_extension
#print axioms forced_dichotomy
#print axioms forced_iff_composite_exclusion
#print axioms R_ge_iff_threshold

end PrimeComplete.Track0
