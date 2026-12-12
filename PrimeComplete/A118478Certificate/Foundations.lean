import PrimeComplete.Spine
import Mathlib.Tactic

/-!
# A118478 certification: arithmetic foundations

The fixed-point filter is a necessary condition, never a test of
admissibility by itself. Integer lifts avoid machine overflow and
make the circular interval precise, including wraparound.
-/

namespace PrimeComplete.A118478Certificate

open scoped BigOperators

theorem admissible_iff_prime_allocations {r k : ℕ} :
    admissible r k ↔ 0 < k ∧
      ∀ p ∈ primeSupport r, p ∣ k ∨ p ∣ k+1 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro p hp
    have hd : p ∣ primorial r := Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
    exact (mem_primeSupport.mp hp).2.dvd_mul.mp (hd.trans h.2)
  · rintro ⟨hk,h⟩
    refine ⟨hk, ?_⟩
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_primeSupport.mp hp).2.prime
    · intro p hp
      rcases h p hp with hd | hd
      · exact dvd_mul_of_dvd_left hd _
      · exact dvd_mul_of_dvd_right hd _

/-- The lower bound is what the effective closure theorem consumes. -/
theorem lower_bound_of_exclusion {r K : ℕ}
    (h : ∀ k : ℕ, 0 < k → k < K → ¬ admissible r k) :
    K ≤ A118478 r := by
  by_contra hn
  exact h _ (A118478_is_admissible r).1 (by omega) (A118478_is_admissible r)

theorem exact_of_exclusion {r K : ℕ} (hK : admissible r K)
    (h : ∀ k : ℕ, 0 < k → k < K → ¬ admissible r k) :
    A118478 r = K :=
  le_antisymm (A118478_le_of_admissible hK) (lower_bound_of_exclusion h)

/-- A modular allocation table is checked against every prime, not
trusted merely because a generator emitted it. -/
def AllocationWeights (r : ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ p ∈ primeSupport r, ∀ q ∈ primeSupport r,
    e p % q = if p = q then q-1 else 0

theorem mod_eq_pred_of_dvd_succ {p k : ℕ} (hp : 1 < p)
    (h : p ∣ k+1) : k % p = p-1 := by
  have hm := Nat.mod_lt k (by omega : 0 < p)
  have hz := Nat.dvd_iff_mod_eq_zero.mp h
  rw [Nat.add_mod, Nat.mod_eq_of_lt hp] at hz
  by_cases ht : k % p + 1 < p
  · rw [Nat.mod_eq_of_lt ht] at hz
    omega
  · omega

theorem sum_modEq_of_pointwise {ι : Type*} (s : Finset ι)
    (a b : ι → ℕ) (p : ℕ)
    (h : ∀ i ∈ s, a i ≡ b i [MOD p]) :
    (∑ i ∈ s, a i) ≡ (∑ i ∈ s, b i) [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem modEq_primorial_of_pointwise {r a b : ℕ}
    (h : ∀ p ∈ primeSupport r, a ≡ b [MOD p]) :
    a ≡ b [MOD primorial r] := by
  have aux : ∀ x y : ℕ, x ≤ y →
      (∀ p ∈ primeSupport r, x ≡ y [MOD p]) →
      x ≡ y [MOD primorial r] := by
    intro x y hxy hm
    apply (Nat.modEq_iff_dvd' hxy).2
    unfold primorial
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (mem_primeSupport.mp hp).2.prime
    · intro p hp
      exact (Nat.modEq_iff_dvd' hxy).1 (hm p hp)
  rcases le_total a b with hab | hba
  · exact aux a b hab h
  · exact (aux b a hba (fun p hp => (h p hp).symm)).symm

/-- Completeness of subset allocation given a checked CRT weight table.
Every positive admissible start has the residue of a subset sum. -/
theorem allocation_complete {r k : ℕ} {e : ℕ → ℕ}
    (hw : AllocationWeights r e) (hk : admissible r k) :
    ∃ s : Finset ℕ, s ⊆ primeSupport r ∧
      (∑ p ∈ s, e p) ≡ k [MOD primorial r] := by
  classical
  let s := (primeSupport r).filter (fun p => p ∣ k+1)
  have hs : s ⊆ primeSupport r := Finset.filter_subset _ _
  refine ⟨s,hs,modEq_primorial_of_pointwise ?_⟩
  intro q hq
  have hprime := (mem_primeSupport.mp hq).2
  let b : ℕ → ℕ := fun p => if p = q then q-1 else 0
  have hh := sum_modEq_of_pointwise s e b q (fun p hp => by
    change e p % q = b p % q
    rw [hw p (hs hp) q hq]
    by_cases he : p = q
    · simp [b,he,Nat.mod_eq_of_lt (show q-1 < q by have := hprime.pos; omega)]
    · simp [b,he])
  have hsum : (∑ p ∈ s, b p) = if q ∈ s then q-1 else 0 := by
    simp [b, Finset.sum_ite_eq']
  rw [hsum] at hh
  apply hh.trans
  by_cases hqs : q ∈ s
  · have hd : q ∣ k+1 := (Finset.mem_filter.mp hqs).2
    have hm := mod_eq_pred_of_dvd_succ hprime.one_lt hd
    simp only [if_pos hqs]
    change (q-1) % q = k % q
    rw [hm,Nat.mod_eq_of_lt (show q-1 < q by have := hprime.pos; omega)]
  · have hd : ¬ q ∣ k+1 := fun h => hqs (Finset.mem_filter.mpr ⟨hq,h⟩)
    have hz := ((admissible_iff_prime_allocations.mp hk).2 q hq).resolve_right hd
    simpa [hqs,Nat.ModEq,Nat.dvd_iff_mod_eq_zero.mp hz]

/-- Exact summed rounding error, with a weak upper bound that also
covers the empty subset. P and Q are positive integer scales. -/
theorem sum_rounding_bounds {ι : Type*} (s : Finset ι)
    (P Q : ℤ) (e a : ι → ℤ)
    (h : ∀ i ∈ s, 0 ≤ Q*e i-P*a i ∧ Q*e i-P*a i ≤ P) :
    0 ≤ Q*(∑ i ∈ s, e i)-P*(∑ i ∈ s, a i) ∧
      Q*(∑ i ∈ s, e i)-P*(∑ i ∈ s, a i) ≤ P*(s.card : ℤ) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun i hi => (h i hi).1)
  · calc
      _ ≤ ∑ i ∈ s, P := Finset.sum_le_sum (fun i hi => (h i hi).2)
      _ = _ := by simp [mul_comm]

/-- The circular interval [-r,U] modulo Q, expressed without a
machine-word representation or a choice of signed representative. -/
def InCircularInterval (Q r U A : ℤ) : Prop :=
  ∃ t : ℤ, -r ≤ A-Q*t ∧ A-Q*t ≤ U

/-- No false negatives: if the exact CRT sum is k modulo P and k
is at most K, then its rounded key has a lift in [-r,U].
The upper cutoff U=floor(Q*K/P) is certified by the strict inequality
Q*K < P*(U+1). This avoids trusting any division implementation. -/
theorem circular_filter_complete {P Q r U A E k K t : ℤ}
    (hP : 0 < P) (hQ : 0 < Q)
    (hk : 0 ≤ k) (hK : k ≤ K)
    (hcrt : E = k+P*t)
    (herr0 : 0 ≤ Q*E-P*A)
    (herr1 : Q*E-P*A ≤ P*r)
    (hupper : Q*K < P*(U+1)) :
    InCircularInterval Q r U A := by
  have hidentity : Q*E-P*A = Q*k-P*(A-Q*t) := by rw [hcrt]; ring
  rw [hidentity] at herr0 herr1
  have hqk : 0 ≤ Q*k := mul_nonneg hQ.le hk
  have hqK := mul_le_mul_of_nonneg_left hK hQ.le
  refine ⟨t, ?_, ?_⟩
  · by_contra hn
    have hh : A-Q*t < -r := lt_of_not_ge hn
    have hm := mul_lt_mul_of_pos_left hh hP
    rw [mul_neg] at hm
    linarith
  · by_contra hn
    have hh : U+1 ≤ A-Q*t := by omega
    have hm := mul_le_mul_of_nonneg_left hh hP.le
    linarith

/-- Key reduction modulo Q preserves the circular interval. -/
theorem circular_filter_shift {Q r U A j : ℤ}
    (h : InCircularInterval Q r U A) :
    InCircularInterval Q r U (A+Q*j) := by
  obtain ⟨t,ht1,ht2⟩ := h
  refine ⟨t+j, ?_, ?_⟩
  · convert ht1 using 1 <;> ring
  · convert ht2 using 1 <;> ring

end PrimeComplete.A118478Certificate
