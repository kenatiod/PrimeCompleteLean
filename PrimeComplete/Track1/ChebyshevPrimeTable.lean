import PrimeComplete.Track1.ExactThreshold

/-! A bounded, kernel-computable prime classifier for the finite Chebyshev
region. Trial division stops at 62, which suffices for every n < 63^2.
Mathlib's general primality decider is not evaluated in the closed tests.
No external primality claims are trusted. -/
namespace PrimeComplete.R17

open scoped BigOperators

def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range 63).all (fun d => decide (d < 2 ∨ n < d*d ∨ ¬ d ∣ n))

theorem smallPrime_iff {n : ℕ} (hn : n < 3969) :
    smallPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d hd2 hds
    have hs : Nat.sqrt n < 63 := Nat.sqrt_lt.mpr (by omega)
    have hd : d < 63 := hds.trans_lt hs
    have hdd : d*d ≤ n := Nat.le_sqrt.mp hds
    rcases h d hd with hlt | hgt | hnd
    · omega
    · omega
    · exact hnd
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d _
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    by_cases hdd : n < d*d
    · exact Or.inr (Or.inl hdd)
    exact Or.inr (Or.inr (h d (by omega) (Nat.le_sqrt.mpr (by omega))))

/-- Transfer small-block counts to Mathlib's actual prime predicate,
without reducing its expensive general decision procedure. -/
theorem prime_count_block_eq {lo len : ℕ} (h : lo+len ≤ 3969) :
    Nat.count (fun i => Nat.Prime (lo+i)) len =
      Nat.count (fun i => smallPrime (lo+i) = true) len := by
  apply le_antisymm
  · apply Nat.count_mono_left
    intro i hi hp
    exact (smallPrime_iff (by omega)).2 hp
  · apply Nat.count_mono_left
    intro i hi hp
    exact (smallPrime_iff (by omega)).1 hp

/-- Transfer products of a bounded block of primes. -/
theorem prime_product_block_eq {lo hi : ℕ} (h : hi ≤ 3969) :
    (∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime, p) =
      (∏ p ∈ (Finset.Ico lo hi).filter (fun p => smallPrime p = true), p) := by
  have he : (Finset.Ico lo hi).filter Nat.Prime =
      (Finset.Ico lo hi).filter (fun p => smallPrime p = true) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨hp,(smallPrime_iff (by omega)).2 hprime⟩
    · rintro ⟨hp,hprime⟩
      exact ⟨hp,(smallPrime_iff (by omega)).1 hprime⟩
  rw [he]

end PrimeComplete.R17
