import Mathlib

/-!
# CRT envelope transitions
For N = m(m+1), g = gcd(P,N), write Q=P/g and c=N/g.
The cost is max Q c. At a fresh prime p the two cases below correspond
to p not dividing N and p dividing N respectively. The transition theorems
take this arithmetic representation as input.
-/
namespace PrimeComplete.CRTEnvelope

def Step (p a b : ℕ) : Prop :=
  ∃ Q c : ℕ, (a = max Q c ∧ b = max (p*Q) c) ∨
    (a = max Q (p*c) ∧ b = max Q c)

theorem ratio {p a b : ℕ} (hp : 1 ≤ p) (h : Step p a b) :
    a ≤ p*b ∧ b ≤ p*a := by
  obtain ⟨Q,c,h⟩ := h
  have hq := Nat.mul_le_mul_right Q hp
  have hc := Nat.mul_le_mul_right c hp
  simp only [one_mul] at hq hc
  have hqq := Nat.mul_le_mul_left p hq
  have hcc := Nat.mul_le_mul_left p hc
  have dist : ∀ x y : ℕ, p * max x y = max (p*x) (p*y) := by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, max_eq_right (Nat.mul_le_mul_left p hxy)]
    · rw [max_eq_left hyx, max_eq_left (Nat.mul_le_mul_left p hyx)]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [dist] <;> omega

theorem dip_iff {ι : Type*} {p B : ℕ} (hp : 1 ≤ p)
    (a b : ι → ℕ) (old : ∀ i, B ≤ a i) (step : ∀ i, Step p (a i) (b i)) :
    (∃ i, b i < B) ↔ ∃ i Q c, a i = max Q (p*c) ∧ b i = max Q c ∧
      Q < B ∧ B ≤ p*c ∧ c < B := by
  constructor
  · rintro ⟨i,hi⟩
    have ha := old i
    obtain ⟨Q,c,h⟩ := step i
    have hq := Nat.mul_le_mul_right Q hp
    rw [one_mul] at hq
    rcases h with ⟨u,v⟩ | ⟨u,v⟩
    · omega
    · exact ⟨i,Q,c,u,v,by omega,by omega,by omega⟩
  · rintro ⟨i,Q,c,_,v,hq,_,hc⟩
    exact ⟨i,by omega⟩

theorem zero_digit {p B D Q c x : ℕ} (hB : 0 < B) (hd : 0 < D)
    (hq : Q < B) (hc : c < B) (floor : p*B^2 ≤ D*Q)
    (hx : x*(x+1) = D*(p*c)) : x < D := by
  have h : p*B*B < D*B := by
    rw [mul_assoc p B B, ← pow_two]
    exact lt_of_le_of_lt floor (Nat.mul_lt_mul_of_pos_left hq hd)
  have h' : p*B < D := by
    by_contra! hn
    exact (not_le_of_gt h) (Nat.mul_le_mul_right B hn)
  have hpc := lt_of_le_of_lt (Nat.mul_le_mul_left p hc.le) h'
  by_contra! hn
  have low := Nat.mul_le_mul hn (show D ≤ x+1 by omega)
  rw [hx] at low
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hpc hd)) low

theorem log_transfer {theta q c u v F : ℝ}
    (identity : theta + c = q + u + v) (hc : 0 ≤ c)
    (hu : u ≤ F) (hv : v ≤ u + Real.log 2) :
    theta ≤ q + 2*F + Real.log 2 := by linarith

end PrimeComplete.CRTEnvelope
