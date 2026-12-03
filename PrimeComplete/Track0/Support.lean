import PrimeComplete.Brocard
import Mathlib

/-!
# Track 0: prime support and short-block reductions

From Track0 Research Memo v0.3 (2026-12-03). Positive blocks use the
same prime-divisor characterization as Brocard.PairPrimeComplete.
No conjecture is declared as an axiom.
-/
namespace PrimeComplete.Track0

open scoped BigOperators

def PC (N : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ≤ b)

def block (n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i)

def through (n x : ℕ) : ℕ := block n (x + 1 - n)

def Composite (n : ℕ) : Prop := 2 ≤ n ∧ ¬ n.Prime

def CompositeInterval (n x : ℕ) : Prop :=
  ∀ j : ℕ, n ≤ j → j ≤ x → Composite j

theorem pair_pc_iff (n : ℕ) :
    PC (n * (n + 1)) ↔ Brocard.PairPrimeComplete n := Iff.rfl

theorem block_succ (n k : ℕ) :
    block n (k + 1) = block n k * (n + k) := by
  simp [block, Finset.prod_range_succ]

theorem prime_dvd_block_iff {p n k : ℕ} (hp : p.Prime) :
    p ∣ block n k ↔ ∃ i : ℕ, i < k ∧ p ∣ n + i := by
  induction k with
  | zero => simp [block, hp.not_dvd_one]
  | succ k ih =>
    rw [block_succ, hp.dvd_mul, ih]
    constructor
    · rintro (⟨i, hi, hd⟩ | hd)
      · exact ⟨i, by omega, hd⟩
      · exact ⟨k, by omega, hd⟩
    · rintro ⟨i, hi, hd⟩
      by_cases h : i < k
      · exact Or.inl ⟨i, h, hd⟩
      · have he : i = k := by omega
        subst i
        exact Or.inr hd

theorem prime_dvd_through_iff {p n x : ℕ} (hp : p.Prime) :
    p ∣ through n x ↔ ∃ j : ℕ, n ≤ j ∧ j ≤ x ∧ p ∣ j := by
  unfold through
  rw [prime_dvd_block_iff hp]
  constructor
  · rintro ⟨i, hi, hd⟩
    exact ⟨n + i, by omega, by omega, hd⟩
  · rintro ⟨j, hj, hx, hd⟩
    refine ⟨j - n, by omega, ?_⟩
    rwa [show n + (j - n) = j by omega]

theorem support_mono {p n x y : ℕ} (hp : p.Prime) (hxy : x ≤ y)
    (h : p ∣ through n x) : p ∣ through n y := by
  obtain ⟨j, hj, hx, hd⟩ := (prime_dvd_through_iff hp).mp h
  exact (prime_dvd_through_iff hp).mpr ⟨j, hj, le_trans hx hxy, hd⟩

/-- Memo Lemma: support-preserving multiplication, stated as equality
of prime support rather than equality of radicals. -/
theorem support_mul {c N : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ N) :
    ∀ p : ℕ, p.Prime → (p ∣ c * N ↔ p ∣ N) := by
  intro p hp
  rw [hp.dvd_mul]
  exact ⟨fun hd => hd.elim (h p hp) id, Or.inr⟩

theorem pc_congr {N M : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p ∣ N ↔ p ∣ M)) :
    PC N ↔ PC M := by
  constructor <;> rintro ⟨b, hb, H⟩ <;> refine ⟨b, hb, ?_⟩
  · intro p hp
    exact (h p hp).symm.trans (H p hp)
  · intro p hp
    exact (h p hp).trans (H p hp)

theorem pc_factorial {a : ℕ} (ha : 2 ≤ a) : PC a.factorial :=
  ⟨a, ha, fun _ hp => hp.dvd_factorial⟩

/-- Prime divisors of a list of factorials are exactly those below
some list entry. -/
theorem prime_dvd_factorial_list {p : ℕ} (hp : p.Prime) (as : List ℕ) :
    p ∣ (as.map Nat.factorial).prod ↔ ∃ a ∈ as, p ≤ a := by
  induction as with
  | nil => simp [hp.not_dvd_one]
  | cons a as ih =>
    simp [List.map_cons, List.prod_cons, hp.dvd_mul, hp.dvd_factorial, ih]

theorem pc_factorial_list {a : ℕ} {as : List ℕ}
    (ha : 2 ≤ a) (hmax : ∀ b ∈ as, b ≤ a) :
    PC ((a :: as).map Nat.factorial).prod := by
  refine ⟨a, ha, ?_⟩
  intro p hp
  rw [prime_dvd_factorial_list hp]
  constructor
  · rintro ⟨b, hb, hpb⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hpb
    · exact le_trans hpb (hmax b hb)
  · intro h
    exact ⟨a, by simp, h⟩

def W (n : ℕ) : ℕ := n * (n + 2)
def V (n : ℕ) : ℕ := n * (n + 3) / 2

theorem block_two (n : ℕ) : block n 2 = n * (n + 1) := by
  change block n (1+1) = _
  rw [block_succ]
  change block n (0+1) * (n+1) = _
  rw [block_succ]
  simp [block]

theorem block_three (n : ℕ) : block n 3 = n * (n + 1) * (n + 2) := by
  rw [show (3 : ℕ) = 2 + 1 by decide, block_succ, block_two]

theorem block_four (n : ℕ) :
    block n 4 = n * (n + 1) * (n + 2) * (n + 3) := by
  rw [show (4 : ℕ) = 3 + 1 by decide, block_succ, block_three]

theorem m3_identity (n : ℕ) :
    W n * (W n + 1) = (n + 1) * block n 3 := by
  rw [block_three]
  unfold W
  ring

theorem m3_map (n : ℕ) :
    PC (block n 3) ↔ Brocard.PairPrimeComplete (W n) := by
  rw [← pair_pc_iff, m3_identity]
  apply pc_congr
  intro p hp
  symm
  apply support_mul _ p hp
  intro q hq hd
  rw [block_three]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd n) (n + 2)

theorem two_mul_V (n : ℕ) : 2 * V n = n * (n + 3) := by
  have he : 2 ∣ n * (n + 3) := by
    have h := (Nat.even_mul_succ_self n).two_dvd
    rcases h with ⟨a, ha⟩
    refine ⟨a + n, ?_⟩
    nlinarith
  obtain ⟨a, ha⟩ := he
  unfold V
  rw [ha]
  omega

theorem m4_identity (n : ℕ) :
    block n 4 = 4 * (V n * (V n + 1)) := by
  have h := two_mul_V n
  rw [block_four]
  calc
    _ = (n * (n + 3)) * (n * (n + 3) + 2) := by ring
    _ = _ := by rw [← h]; ring

theorem four_pair_support (n p : ℕ) (hp : p.Prime) :
    p ∣ 4 * (n * (n + 1)) ↔ p ∣ n * (n + 1) := by
  apply support_mul _ p hp
  intro q hq hd
  have hpow : q ∣ (2 : ℕ)^2 := by norm_num; exact hd
  have htwo := hq.dvd_of_dvd_pow hpow
  have hq2 : q = 2 :=
    Nat.le_antisymm (Nat.le_of_dvd (by norm_num) htwo) hq.two_le
  subst q
  exact (Nat.even_mul_succ_self n).two_dvd

theorem m4_map (n : ℕ) :
    PC (block n 4) ↔ Brocard.PairPrimeComplete (V n) := by
  rw [← pair_pc_iff, m4_identity]
  exact pc_congr (four_pair_support (V n))

theorem m3_bound (terminal : Brocard.TerminalPairBound) {n : ℕ}
    (h : PC (block n 3)) : n ≤ 794 := by
  have hw : W n ≤ 633555 := by
    by_contra hn
    exact terminal (W n) (by omega) ((m3_map n).mp h)
  unfold W at hw
  by_contra hn
  have hmul : 795 * (795 + 2) ≤ n * (n + 2) := by
    gcongr <;> omega
  omega

theorem m4_bound (terminal : Brocard.TerminalPairBound) {n : ℕ}
    (h : PC (block n 4)) : n ≤ 1124 := by
  have hv : V n ≤ 633555 := by
    by_contra hn
    exact terminal (V n) (by omega) ((m4_map n).mp h)
  have he := two_mul_V n
  by_contra hn
  have hmul : 1125 * (1125 + 3) ≤ n * (n + 3) := by
    gcongr <;> omega
  omega

theorem symmetric_odd_map (n : ℕ) :
    PC ((2*n+1-1)*(2*n+1+1)) ↔ Brocard.PairPrimeComplete n := by
  rw [← pair_pc_iff]
  have he : (2*n+1-1)*(2*n+1+1) = 4*(n*(n+1)) := by
    rw [show 2*n+1-1 = 2*n by omega]
    ring
  rw [he]
  exact pc_congr (four_pair_support n)

theorem symmetric_to_pair {n : ℕ} (h : PC ((n-1)*(n+1))) :
    ∃ m : ℕ, n = 2*m+1 ∧ Brocard.PairPrimeComplete m := by
  obtain ⟨b, hb, hp⟩ := h
  have hd := (hp 2 (by decide)).mpr hb
  rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 2)).mp hd with h₁ | h₂
  · -- n = 0 is impossible since 0 has unbounded prime support.
    by_cases hz : n = 0
    · subst n
      obtain ⟨p, hpb, hprime⟩ := Nat.exists_infinite_primes (b+1)
      have hle := (hp p hprime).mp (by simp)
      omega
    · have he : n = 2*(n/2)+1 := by omega
      exact ⟨n/2, he, (symmetric_odd_map (n/2)).mp (by rw [← he]; exact ⟨b,hb,hp⟩)⟩
  · have he : n = 2*(n/2)+1 := by omega
    exact ⟨n/2, he, (symmetric_odd_map (n/2)).mp (by rw [← he]; exact ⟨b,hb,hp⟩)⟩

theorem symmetric_bound (terminal : Brocard.TerminalPairBound)
    {n : ℕ} (h : PC ((n-1)*(n+1))) : n ≤ 1267111 := by
  obtain ⟨m, hm, hpc⟩ := symmetric_to_pair h
  have hbound : m ≤ 633555 := by
    by_contra hn
    exact terminal m (by omega) hpc
  omega

end PrimeComplete.Track0
