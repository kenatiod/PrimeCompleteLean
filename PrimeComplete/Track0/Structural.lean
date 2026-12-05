import PrimeComplete.Track0.ForcedExtension
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Bertrand

/-!
# Structural lemmas for the composite-block problem

These results are independent of the open tail conjectures. All interval
inequalities are expressed in natural-number cross-multiplied coordinates.
-/
namespace PrimeComplete.Track0

theorem G_prime_dvd {n x : ℕ} (hn : 1 ≤ n) (hx : n+1 ≤ x) :
    (G n x).Prime ∧ G n x ∣ through n x := by
  have h2 : 2 ≤ G n x := G_ge_two hn hx
  have hne : (support n x).Nonempty := by
    by_contra h
    have he : support n x = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [G, he] at h2
  obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup (support n x) hne id
  have he' : G n x = p := he
  rw [he']
  exact (mem_support_iff hn).mp hp

/-- The floor-quotient version of the missing-prime criterion. -/
theorem missing_iff_floor {n q p : ℕ} (hn : 1 ≤ n) (hnq : n < q) (hp : p.Prime) :
    Missing n q p ↔ (q-1)/p = (n-1)/p := by
  have hpos := hp.pos
  have hle : (n-1)/p ≤ (q-1)/p :=
    Nat.div_le_div_right (by omega)
  have hfirst : landing n p = ((n-1)/p+1)*p := by
    let z := ((n-1)/p+1)*p
    have hzge : n ≤ z := by
      have hlt : n-1 < ((n-1)/p+1)*p :=
        (Nat.div_lt_iff_lt_mul hpos).mp (by omega)
      dsimp [z]
      omega
    have hzdvd : p ∣ z := by
      refine ⟨(n-1)/p+1, ?_⟩
      dsimp [z]
      ring
    have hl := landing_le_of_dvd hpos hzge hzdvd
    obtain ⟨a,ha⟩ := dvd_landing (n := n) hpos
    have hge := landing_ge n p
    have hdiv : (n-1)/p < a := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      rw [mul_comm a p, ← ha]
      omega
    have hm := Nat.mul_le_mul_right p (show (n-1)/p+1 ≤ a by omega)
    rw [mul_comm a p, ← ha] at hm
    dsimp [z] at hl
    omega
  have hlt : (q-1)/p < (n-1)/p+1 ↔ q-1 < ((n-1)/p+1)*p :=
    Nat.div_lt_iff_lt_mul hpos
  constructor
  · intro hm
    have hh := hm.2
    rw [hfirst] at hh
    have hh' := hlt.mpr (by omega)
    omega
  · intro he
    refine ⟨hp, ?_⟩
    rw [hfirst]
    have hh := hlt.mp (by omega)
    omega

/-- A strict step which does not acquire a larger prime factor is
stationary at the next step, unless the boundary has already been crossed. -/
theorem stationary_of_same_G {n q x : ℕ} (hx : x < q)
    (hy : advance n q x < q)
    (hG : G n (advance n q x) = G n x) :
    advance n q (advance n q x) = advance n q x := by
  have hR : R n (G n x) ≤ advance n q x := by
    simp [advance, if_neg (show ¬ q ≤ x by omega)]
  change (if q ≤ advance n q x then advance n q x
    else max (advance n q x) (R n (G n (advance n q x)))) = advance n q x
  rw [if_neg (show ¬ q ≤ advance n q x by omega), hG, max_eq_left hR]

/-- Permanent prime-completeness beyond the doubling endpoint. -/
theorem permanent_pc {n x : ℕ} (hn : 2 ≤ n) (hx : 2*n-2 ≤ x) :
    PC (through n x) := by
  refine ⟨x, by omega, ?_⟩
  intro p hp
  constructor
  · intro h
    obtain ⟨j,hj,hxj,hd⟩ := (prime_dvd_through_iff hp).mp h
    exact le_trans (Nat.le_of_dvd (by omega) hd) hxj
  · intro hpx
    apply (prime_dvd_through_iff_landing hp).mpr
    by_cases hnp : n ≤ p
    · exact le_trans (landing_le_of_dvd hp.pos hnp (dvd_refl p)) hpx
    · have h := landing_lt_add (n := n) hp.pos
      omega

/-- A cofactor layer contains p exactly when some positive multiple
of p lies in the block. This is the memo's cofactor-layer criterion. -/
theorem cofactor_criterion {n x p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    p ∣ through n x ↔ ∃ a : ℕ, 1 ≤ a ∧ n ≤ a*p ∧ a*p ≤ x := by
  rw [prime_dvd_through_iff hp]
  constructor
  · rintro ⟨j,hj,hx,⟨a,ha⟩⟩
    refine ⟨a, ?_, ?_, ?_⟩
    · by_contra h
      have ha0 : a = 0 := by omega
      simp [ha0] at ha
      omega
    · rw [ha] at hj
      simpa only [Nat.mul_comm p a] using hj
    · rw [ha] at hx
      simpa only [Nat.mul_comm p a] using hx
  · rintro ⟨a,ha,han,hax⟩
    exact ⟨a*p, han, hax, ⟨a,by ring⟩⟩

/-- Cofactor-gap obstruction, avoiding real division:
a*p<n and x<(a+1)*p means that no multiple can occur. -/
theorem cofactor_gap {n x p a : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hl : a*p < n) (hr : x < (a+1)*p) :
    ¬ p ∣ through n x := by
  intro h
  obtain ⟨t,ht,htn,htx⟩ := (cofactor_criterion hn hp).mp h
  by_cases ha : t ≤ a
  · have hm := Nat.mul_le_mul_right p ha
    omega
  · have hm := Nat.mul_le_mul_right p (show a+1 ≤ t by omega)
    omega

/-- Each cofactor gap at or above the top cofactor is prime-free
for a hypothetical complete block. -/
theorem cofactor_cascade {n x c a p : ℕ} (hn : 1 ≤ n) (hx : n+1 ≤ x)
    (hpc : PC (through n x)) (hc : n ≤ c*G n x) (hca : c ≤ a)
    (hl : a*p < n) (hr : x < (a+1)*p) : ¬ p.Prime := by
  intro hp
  have hlt : p < G n x := by
    by_contra h
    have h1 := Nat.mul_le_mul_left c (show G n x ≤ p by omega)
    have h2 := Nat.mul_le_mul_right p hca
    omega
  obtain ⟨b,hb,h⟩ := hpc
  have hG := (G_prime_dvd hn hx)
  have hGb := (h _ hG.1).mp hG.2
  exact cofactor_gap hn hp hl hr ((h p hp).mpr (by omega))

/-- FEF on the full exponent vector, including missing primes. -/
def FEF (N : ℕ) : Prop :=
  N ≠ 0 ∧ ∃ q : ℕ, q.Prime ∧ N.factorization q = 1 ∧
    (∀ p : ℕ, p.Prime → q < p → N.factorization p = 0) ∧
    (∀ p s : ℕ, p.Prime → s.Prime → p ≤ s → s ≤ q →
      N.factorization s ≤ N.factorization p)

theorem fef_implies_pc {N : ℕ} (hf : FEF N) : PC N := by
  obtain ⟨hN,q,hq,he,habove,hmono⟩ := hf
  refine ⟨q,hq.two_le,?_⟩
  intro p hp
  rw [hp.dvd_iff_one_le_factorization hN]
  constructor
  · intro h
    by_contra hn
    have hz := habove p hp (by omega)
    omega
  · intro h
    have hm := hmono p q hp hq h le_rfl
    omega

/-- A consecutive block is Mathlib's ascending factorial. -/
theorem block_eq_ascFactorial (n k : ℕ) :
    block n k = n.ascFactorial k :=
  (Nat.ascFactorial_eq_prod_range n k).symm

/-- Exact binomial factorization, valid also for zero start or length. -/
theorem block_eq_factorial_mul_choose (n k : ℕ) :
    block n k = k.factorial * (n+k-1).choose k := by
  rw [block_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose']

/-- Exact integer mass prerequisite, prior to taking logarithms.
A prime greater than the block length cannot divide the factorial part. -/
theorem large_prime_divides_choose {n k p : ℕ} (hp : p.Prime)
    (hpk : k < p)
    (hd : p ∣ block n k) : p ∣ (n+k-1).choose k := by
  rw [block_eq_factorial_mul_choose] at hd
  rcases (hp.dvd_mul).mp hd with h | h
  · have := (hp.dvd_factorial).mp h
    omega
  · exact h

/-- Legendre's formula gives antitonicity of factorial exponents on primes.
Use the same finite summation cutoff for the two prime bases. -/
theorem factorial_factorization_antitone (a : ℕ) {p s : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hps : p ≤ s) :
    a.factorial.factorization s ≤ a.factorial.factorization p := by
  let b := max (Nat.log p a) (Nat.log s a) + 1
  have hpLog : Nat.log p a < b := by
    dsimp [b]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  have hsLog : Nat.log s a < b := by
    dsimp [b]
    exact Nat.lt_succ_of_le (le_max_right _ _)
  rw [Nat.factorization_factorial hs hsLog, Nat.factorization_factorial hp hpLog]
  apply Finset.sum_le_sum
  intro i _
  apply (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).2
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hps i)).trans
    (Nat.div_mul_le_self _ _)

/-- A prime in the upper half of a factorial's range occurs exactly once. -/
theorem factorial_factorization_eq_one {a q : ℕ} (hq : q.Prime)
    (hqa : q ≤ a) (haq : a < 2*q) :
    a.factorial.factorization q = 1 := by
  have ha0 : a ≠ 0 := by have := hq.two_le; omega
  have hq2 : 2*q ≤ q^2 := by
    rw [pow_two, Nat.mul_comm 2 q]
    exact Nat.mul_le_mul_left q hq.two_le
  have hlog : Nat.log q a < 2 :=
    Nat.log_lt_of_lt_pow ha0 (haq.trans_le hq2)
  rw [Nat.factorization_factorial hq hlog,
    show Finset.Ico (1 : ℕ) 2 = {1} by decide]
  simp only [Finset.sum_singleton, pow_one]
  have hlo : 1 ≤ a/q :=
    (Nat.le_div_iff_mul_le hq.pos).2 (by simpa using hqa)
  have hhi : a/q < 2 := (Nat.div_lt_iff_lt_mul hq.pos).2 haq
  omega

/-- Every factorial of index at least two is factorial-exponent-form.
Bertrand's postulate places its greatest prime in the upper half,
and Legendre's formula orders all the prime exponents. -/
theorem factorial_fef {a : ℕ} (ha : 2 ≤ a) : FEF a.factorial := by
  obtain ⟨p, hp, hpl, hpu⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (a/2) (by omega)
  let S := (Finset.range (a+1)).filter Nat.Prime
  have hpS : p ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hS : S.Nonempty := ⟨p, hpS⟩
  let q := S.max' hS
  have hqS : q ∈ S := Finset.max'_mem S hS
  have hq : q.Prime := (Finset.mem_filter.mp hqS).2
  have hqa : q ≤ a := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hqS).1
    omega
  have hmax (t : ℕ) (ht : t.Prime) (hta : t ≤ a) : t ≤ q := by
    have htS : t ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩
    exact S.le_max' t htS
  have hpq := hmax p hp (by omega)
  have haq : a < 2*q := by omega
  refine ⟨Nat.factorial_ne_zero a, q, hq,
    factorial_factorization_eq_one hq hqa haq, ?_, ?_⟩
  · intro t ht hqt
    apply Nat.factorization_factorial_eq_zero_of_lt
    by_contra hn
    have := hmax t ht (by omega)
    omega
  · intro t u ht hu htu _
    exact factorial_factorization_antitone a ht hu htu

/-- The former open obligation, now discharged by factorial_fef. -/
def FactorialFEF : Prop := ∀ a : ℕ, 2 ≤ a → FEF a.factorial

theorem factorialFEF_proved : FactorialFEF :=
  fun _ ha => factorial_fef ha

/-- Open structural proof obligations from the historical memo, not axioms. -/
def UniversalFEFPoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → FEF (through n (2*n-2))

def EventualFEF : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, ∀ x : ℕ, t ≤ x → FEF (through n x)

def BasicCompositeRestrictions : Prop :=
  ∀ n k : ℕ, 5 ≤ k → CompositeInterval n (n+k-1) →
    k < n ∧ k < G n (n+k-1) ∧ 2*G n (n+k-1) ≤ n+k-1

#print axioms factorial_factorization_antitone
#print axioms factorial_factorization_eq_one
#print axioms factorial_fef
#print axioms factorialFEF_proved
#print axioms block_eq_factorial_mul_choose
#print axioms large_prime_divides_choose

end PrimeComplete.Track0
