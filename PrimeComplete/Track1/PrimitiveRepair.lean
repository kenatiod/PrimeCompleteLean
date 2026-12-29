import Mathlib

namespace PrimeComplete.PrimitiveRepair

/-- Local order of a candidate root at a predecessor prime. -/
noncomputable def localOrder (u z : ℕ) : ℕ := orderOf (u : ZMod z)

def Needed (d k : ℕ) : Prop := 3 ≤ k ∧ k ∣ d

def Covers (R : Set ℕ) (d u : ℕ) : Prop :=
  ∀ k, Needed d k → ∃ z ∈ R, localOrder u z = k

def Missing (R : Set ℕ) (d u k : ℕ) : Prop :=
  Needed d k ∧ ∀ z ∈ R, localOrder u z ≠ k

/-- Project an order hk for the new root to order k for the old root. -/
theorem project {u z h k : ℕ} (hh : 0 < h) (ho : localOrder u z = h*k) :
    localOrder (u^h) z = k := by
  unfold localOrder at *
  rw [Nat.cast_pow]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, ← ho, pow_orderOf_eq_one]
  · have aux := pow_orderOf_eq_one ((u : ZMod z)^h)
    rw [← pow_mul] at aux
    have hd := orderOf_dvd_of_pow_eq_one aux
    rw [ho] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hh hd

/-- Each old order missed by the projected candidate must use a new prime. -/
theorem new_witness {R T : Set ℕ} {d h u k : ℕ} (hh : 0 < h)
    (hc : Covers T (h*d) u) (hm : Missing R d (u^h) k) :
    ∃ z ∈ T, z ∉ R ∧ localOrder u z = h*k := by
  have hk : Needed (h*d) (h*k) := by
    refine ⟨?_, Nat.mul_dvd_mul_left h hm.1.2⟩
    exact le_trans hm.1.1 (Nat.le_mul_of_pos_left k hh)
  obtain ⟨z, hz, ho⟩ := hc _ hk
  exact ⟨z, hz, fun hr => hm.2 z hr (project hh ho), ho⟩

theorem forced_order {R : Set ℕ} {d h u k p : ℕ} (hh : 0 < h)
    (hc : Covers (insert p R) (h*d) u) (hm : Missing R d (u^h) k) :
    localOrder u p = h*k := by
  obtain ⟨z, hz, hr, ho⟩ := new_witness hh hc hm
  have he : z = p := (Set.mem_insert_iff.mp hz).resolve_right hr
  exact he ▸ ho

/-- One additional prime repairs at most one distinct old order, even when
the forced exponent divisor grows by an arbitrary positive integer h. -/
theorem at_most_one {R : Set ℕ} {d h u k l p : ℕ} (hh : 0 < h)
    (hc : Covers (insert p R) (h*d) u) (hk : Missing R d (u^h) k)
    (hl : Missing R d (u^h) l) : k = l :=
  Nat.eq_of_mul_eq_mul_left hh ((forced_order hh hc hk).symm.trans (forced_order hh hc hl))

/-- A two-order deficit for every admissible projected root blocks any
one-prime repair. A and B encode the old and new admissible roots. -/
theorem persists {R A B : Set ℕ} {d h p : ℕ} (hh : 0 < h)
    (maps : ∀ u ∈ B, u^h ∈ A)
    (gap : ∀ v ∈ A, ∃ k l, k ≠ l ∧ Missing R d v k ∧ Missing R d v l) :
    ∀ u ∈ B, ¬ Covers (insert p R) (h*d) u := by
  intro u hu hc
  obtain ⟨k, l, hn, hk, hl⟩ := gap _ (maps u hu)
  exact hn (at_most_one hh hc hk hl)

end PrimeComplete.PrimitiveRepair
