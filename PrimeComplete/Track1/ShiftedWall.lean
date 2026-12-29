import Mathlib

namespace PrimeComplete.ShiftedWall

/-- A whole block of CRT digits must vanish below the old modulus.
    Q can be the product of all primes in the block. -/
theorem block {x P Q a t M : ℕ} (hx : x = a + P*t) (hs : x ≤ M)
    (hm : M < P) (hd : P*Q ∣ x*(x+1)) (hp : 0 < P) :
    t = 0 ∧ x = a ∧ Q ∣ a*(a+1)/P := by
  have ht : t = 0 := by
    by_contra hn
    have hh := Nat.mul_le_mul_left P (show 1 ≤ t by omega)
    rw [Nat.mul_one] at hh
    omega
  have ha : x = a := by simpa [ht] using hx
  refine ⟨ht, ha, ?_⟩
  rw [ha] at hd
  obtain ⟨k,hk⟩ := hd
  exact ⟨k, by rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp]⟩

/-- First failure consumes every intervening floor, including repeated floors. -/
theorem consume {A : ℕ → ℕ} (h : Monotone A) {r s u v : ℕ}
    (old : u < A (r+1)) (fail : A s ≤ v) :
    ∀ i, r < i → i ≤ s → u < A i ∧ A i ≤ v := by
  intro i lo hi
  exact ⟨lt_of_lt_of_le old (h lo), le_trans (h hi) fail⟩

/-- S describes old smoothness. The hypotheses only need smoothness of the
    three factors after deleting a possible new prime. B and C bound old
    starts at gap one and gap two respectively. -/
theorem squareChannel {S : ℕ → Prop} {u p B C : ℕ} (hu : 1 < u)
    (hp : 1 < p)
    (left : ¬ p ∣ u-1 → S (u-1)) (mid : ¬ p ∣ u → S u)
    (right : ¬ p ∣ u+1 → S (u+1))
    (one : ∀ a, 0 < a → S a → S (a+1) → a ≤ B)
    (two : ∀ a, 0 < a → S a → S (a+2) → a ≤ C)
    (oddp : ¬ p ∣ 2) :
    (p ∣ u ∧ u ≤ C+1) ∨ (¬ p ∣ u ∧ u ≤ B+1) := by
  have e : u-1+1 = u := by omega
  have f : u-1+2 = u+1 := by omega
  have np : ¬ p ∣ 1 := fun d => by have := Nat.le_of_dvd (by decide) d; omega
  by_cases h : p ∣ u
  · have l := left (fun d => np (by simpa [show u-(u-1) = 1 by omega] using Nat.dvd_sub h d))
    have r := right (fun d => np (by simpa using Nat.dvd_sub d h))
    have := two (u-1) (by omega) l (by rw [f]; exact r)
    exact Or.inl ⟨h, by omega⟩
  · refine Or.inr ⟨h, ?_⟩
    by_cases d : p ∣ u-1
    · have r := right (fun g => oddp (by simpa [show u+1-(u-1) = 2 by omega] using Nat.dvd_sub g d))
      have := one u (by omega) (mid h) r
      omega
    · have := one (u-1) (by omega) (left d) (by rw [e]; exact mid h)
      omega

/-- A one-multiplier certificate requiring only two adjacent products. -/
theorem oneMultiplier {P M b : ℕ} (hM : M*(M+1) < P*2)
    (hl : b*(b+1) < P) (hr : P < (b+1)*(b+2)) :
    ∀ x : ℕ, 0 < x → x ≤ M → ¬ P ∣ x*(x+1) := by
  rintro x hx h ⟨k,hk⟩
  have up := Nat.mul_le_mul h (Nat.succ_le_succ h)
  have lt : k < 2 := by
    by_contra hn
    have := Nat.mul_le_mul_left P (show 2 ≤ k by omega)
    rw [← hk] at this
    exact (not_le_of_gt hM) (le_trans this up)
  have pos : 0 < x*(x+1) := Nat.mul_pos hx (by omega)
  have eq : k = 1 := by
    by_contra hn
    have z : k = 0 := by omega
    rw [z, Nat.mul_zero] at hk
    omega
  rw [eq, Nat.mul_one] at hk
  by_cases c : x ≤ b
  · have := Nat.mul_le_mul c (Nat.add_le_add_right c 1)
    rw [hk] at this
    exact (not_le_of_gt hl) this
  · have d : b+1 ≤ x := by omega
    have := Nat.mul_le_mul d (Nat.add_le_add_right d 1)
    rw [hk] at this
    exact (not_le_of_gt hr) this

/-- Numerical floor only. No claim here about enumeration of smooth twins. -/
theorem floor29 : ∀ x : ℕ, 0 < x → x ≤ 19316158377073923834000 →
    ¬ 279734996817854936178276161872067809674997230 ∣ x*(x+1) :=
  oneMultiplier (b := 16725280171580233835800) (by decide) (by decide) (by decide)

#print axioms floor29

end PrimeComplete.ShiftedWall
