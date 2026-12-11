import PrimeComplete.Core.Brocard

/-! Shared OEIS set, independent of both conjectures and production data. -/
namespace PrimeComplete.OEIS

/-- Positive starts whose consecutive product is prime-complete. -/
def A141399 : Set ℕ := {m | 0 < m ∧ Brocard.PairPrimeComplete m}

theorem A141399_nonempty : A141399.Nonempty := by
  refine ⟨1, by decide, 2, by decide, ?_⟩
  intro p hp
  change p ∣ (2 : ℕ) ↔ p ≤ 2
  constructor
  · exact Nat.le_of_dvd (by decide : 0 < (2 : ℕ))
  · intro h
    have he : p = 2 := le_antisymm h hp.two_le
    subst p
    exact dvd_refl 2

/-- The prime divisors are exactly the primes in a nonempty interval.
Unlike prime-completeness, the interval need not begin at 2. -/
def ConsecutivePrimeDivisors (n : ℕ) : Prop :=
  ∃ lo hi : ℕ, lo.Prime ∧ hi.Prime ∧ lo ≤ hi ∧
    ∀ p : ℕ, p.Prime → (p ∣ n ↔ lo ≤ p ∧ p ≤ hi)

/-- For an even natural number, consecutive prime support is equivalent
to nonempty initial prime support. -/
theorem consecutivePrimeDivisors_iff_isPrimeComplete {n : ℕ} (he : 2 ∣ n) :
    ConsecutivePrimeDivisors n ↔ IsPrimeComplete n := by
  constructor
  · rintro ⟨lo, hi, hlo, hhi, _, hs⟩
    have h2 := (hs 2 Nat.prime_two).mp he
    have hlo2 : lo = 2 := le_antisymm h2.1 hlo.two_le
    refine ⟨hi, hhi.two_le, ?_⟩
    intro p hp
    rw [hs p hp, hlo2]
    exact ⟨fun h => h.2, fun h => ⟨hp.two_le, h⟩⟩
  · intro h
    have hn := isPrimeComplete_ne_zero h
    have hne := Nat.nonempty_primeFactors.mpr (isPrimeComplete_one_lt h)
    let q := n.primeFactors.max' hne
    have hqmem : q ∈ n.primeFactors := Finset.max'_mem _ hne
    have hq := Nat.prime_of_mem_primeFactors hqmem
    have hs := (isPrimeComplete_iff_downward n).mp h
    refine ⟨2, q, Nat.prime_two, hq, hq.two_le, ?_⟩
    intro p hp
    constructor
    · intro hd
      exact ⟨hp.two_le, Finset.le_max' _ _ (hp.mem_primeFactors hd hn)⟩
    · intro hpq
      exact hs.2.2 p q hp hq (Nat.dvd_of_mem_primeFactors hqmem) hpq.2

/-- The OEIS wording of A141399 agrees with the project's definition:
every consecutive product is even. -/
theorem mem_A141399_iff_consecutivePrimeDivisors (m : ℕ) :
    m ∈ A141399 ↔ 0 < m ∧ ConsecutivePrimeDivisors (m * (m + 1)) := by
  change (0 < m ∧ IsPrimeComplete (m * (m + 1))) ↔ _
  rw [consecutivePrimeDivisors_iff_isPrimeComplete
    (Nat.even_mul_succ_self m).two_dvd]

/-- Set-level formulation of the equivalence with the OEIS description. -/
theorem A141399_eq_consecutivePrimeDivisors :
    A141399 = {m : ℕ | 0 < m ∧ ConsecutivePrimeDivisors (m * (m + 1))} := by
  ext m
  exact mem_A141399_iff_consecutivePrimeDivisors m

end PrimeComplete.OEIS
