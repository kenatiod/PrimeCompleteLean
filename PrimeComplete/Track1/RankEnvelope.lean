import Mathlib

/-!
Pell ranks and the radical of a consecutive product.
All analytic inputs, including any abc inequality, are explicit hypotheses.
The rank bounds take divisibility and the half-order rule as input.
-/
namespace PrimeComplete.RankEnvelope

theorem rank_progression {r h q : ℕ} (hh : h ∣ r)
    (hord : 2*r ∣ q-1 ∨ 2*r ∣ q+1) :
    2*h ∣ q-1 ∨ 2*h ∣ q+1 := by
  have hd := Nat.mul_dvd_mul_left 2 hh
  exact hord.imp (dvd_trans hd) (dvd_trans hd)

theorem new_rank_prime {r d p : ℕ} (hp : p.Prime)
    (hr : r ∣ d*p) (hn : ¬ r ∣ d) : p ∣ r := by
  by_contra h
  have hc : Nat.Coprime r p := (hp.coprime_iff_not_dvd.mpr h).symm
  exact hn (hc.dvd_of_dvd_mul_right hr)

/-- Sum over the chosen lower indices. Shared primes may be overcounted. -/
theorem cover_cost (S : Finset ℕ) (cost : ℕ → ℝ) (L R W j : ℝ)
    (hj : 0 < j) (cover : R ≤ (∑ d ∈ S, cost d) + W)
    (old : ∀ d ∈ S, j * cost d ≤ 2 * L * d) :
    j * R ≤ 2 * L * (∑ d ∈ S, (d : ℝ)) + j * W := by
  have h := mul_le_mul_of_nonneg_left cover hj.le
  rw [mul_add, Finset.mul_sum] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add (Finset.sum_le_sum old) le_rfl)

/-- L is log of the unit power, R the log radical, W the new prime mass,
    a the old cost fraction, E the abc and normalization error together. -/
theorem absorb {L R W a E t : ℝ} (ht : 0 ≤ t)
    (radical : R ≤ a*L + W) (abc : L ≤ t*R + E)
    (gap : 0 < 1 - t*a) :
    L ≤ (t*W + E)/(1-t*a) := by
  apply (le_div_iff₀ gap).mpr
  linarith [mul_le_mul_of_nonneg_left radical ht]

theorem below_boundary {L R W a E t T : ℝ} (ht : 0 ≤ t)
    (radical : R ≤ a*L + W) (abc : L ≤ t*R + E)
    (gap : 0 < 1 - t*a) (budget : 2*(t*W+E) < (1-t*a)*T) :
    2*L < T := by
  have h := (le_div_iff₀ gap).mp (absorb ht radical abc gap)
  apply lt_of_mul_lt_mul_right _ gap.le
  linarith

/-- The numerical density comparison for a prime index divisor p ≥ 5. -/
theorem prime_margin {p : ℝ} (hp : 5 ≤ p) :
    2 * (1 / (p-1)) < 1 - 2/p := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ p-5 by linarith) h'.le]

/-- The two lower indices j/4 and j/9 leave the progression sets
    of combined upper density 1/8, with positive slack. -/
theorem mixed_margin : (2:ℝ) * (1/8) < 1 - 2*(1/4 + 1/9) := by norm_num

end PrimeComplete.RankEnvelope
