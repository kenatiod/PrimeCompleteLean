import PrimeComplete.Track2.Deficit
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin

/-! The rank deficit equals the number of missing target primes in a
consecutive product. Smoothness is needed for the lower bound, not the equality. -/
namespace PrimeComplete.Track2.RankSet
open Finset
noncomputable section

variable {D : ℤ} {h : Pell.Solution₁ D} {S : Finset ℕ} {n m : ℕ}

def outside (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => q ≠ 2 ∧ ¬ (q : ℤ) ∣ D

theorem outside_valid (D : ℤ) (hp : ∀ q ∈ S, Nat.Prime q) : Valid D (outside D S) := by
  intro q hq
  exact ⟨hp q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

theorem pair_mod (hx : (h^n).x = 2*(m : ℤ)+1)
    {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) :
    q ∣ m*(m+1) ↔ (q : ℤ) ∣ D ∨ (q : ℤ) ∣ (h^n).y := by
  have he : (4 : ℤ) * ((m*(m+1) : ℕ) : ℤ) = D * (h^n).y^2 := by
    have hu := (h^n).prop
    rw [hx] at hu
    push_cast
    nlinarith only [hu]
  have hq := Nat.prime_iff_prime_int.mp hp
  have h4 : ¬ (q : ℤ) ∣ 4 := by
    intro hd
    have hd' : q ∣ 2^2 := by
      have ht : (q : ℤ) ∣ (2 : ℤ)^2 := by convert hd using 1; norm_num
      exact_mod_cast ht
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd'))
  constructor
  · intro hd
    have hz : (q : ℤ) ∣ ((m*(m+1) : ℕ) : ℤ) := by exact_mod_cast hd
    have hh := dvd_mul_of_dvd_right hz (4 : ℤ)
    rw [he] at hh
    exact (hq.dvd_or_dvd hh).imp_right fun ht => hq.dvd_of_dvd_pow ht
  · intro hd
    have hh : (q : ℤ) ∣ D * (h^n).y^2 := by
      rcases hd with hd | hd
      · exact dvd_mul_of_dvd_left hd _
      · rw [pow_two]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
    rw [← he] at hh
    have ht := (hq.dvd_or_dvd hh).resolve_left h4
    exact_mod_cast ht

/-- An equality of sets, so equal ranks never merge missing primes. -/
theorem missing_eq_sdiff (hp : ∀ q ∈ S, Nat.Prime q) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) :
    missing h (outside D S) n = S \ (m*(m+1)).primeFactors := by
  ext q
  by_cases hq : q ∈ S
  · have hpr := hp q hq
    have hz : m*(m+1) ≠ 0 := by positivity
    by_cases h2 : q = 2
    · subst q
      have he : 2 ∣ m*(m+1) := by
        rcases (show 2 ∣ m ∨ 2 ∣ m+1 by omega) with hd | hd
        · exact dvd_mul_of_dvd_left hd _
        · exact dvd_mul_of_dvd_right hd _
      simp [missing,outside,Nat.mem_primeFactors,he,hz,hpr]
    let : Fact q.Prime := ⟨hpr⟩
    simp only [missing,outside,mem_filter,mem_sdiff,Nat.mem_primeFactors,
      pair_mod hx hpr h2,pell_y_dvd_iff_rank_dvd q h2]
    tauto
  · simp [missing,outside,hq]

theorem pair_smooth (hm : 0 < m) (hx : (h^n).x = 2*(m : ℤ)+1)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    IndexBounds.OddExternalSmooth D (h^n).y (outside D S) := by
  intro q hp h2 hd hy
  exact mem_filter.mpr ⟨hs (hp.mem_primeFactors
    ((pair_mod hx hp h2).2 (Or.inr hy)) (by positivity)),h2,hd⟩

theorem pair_rank_set (hh : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hp : ∀ q ∈ S, Nat.Prime q) (hn : 0 < n) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) (hs : (m*(m+1)).primeFactors = S) :
    ranks h (outside D S) = n.divisors := by
  apply rank_set_eq hh hy ho (outside_valid D hp) hn (pair_smooth hm hx hs.subset)
  intro q hq
  obtain ⟨hS,h2,hd⟩ := mem_filter.mp hq
  have hm' : q ∈ (m*(m+1)).primeFactors := by rwa [hs]
  exact ((pair_mod hx (hp q hS) h2).1 (Nat.dvd_of_mem_primeFactors hm')).resolve_left hd

theorem pair_deficit_floor (hh : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hp : ∀ q ∈ S, Nat.Prime q) (hn : 0 < n) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) (hs : (m*(m+1)).primeFactors ⊆ S) (k : ℕ) :
    deficitFloor (h^k) (outside D S) ≤ S.card - (m*(m+1)).primeFactors.card := by
  have he := witness_floor hh hy ho (outside_valid D hp) hn (pair_smooth hm hx hs) k
  rwa [missing_eq_sdiff hp hm hx,card_sdiff_of_subset hs] at he

end
end PrimeComplete.Track2.RankSet
