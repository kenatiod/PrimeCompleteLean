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

/-- Two residue classes for Pell ranks, with p at least seven. -/
theorem prime_margin {p : ℝ} (hp : 7 ≤ p) :
    2 * (2 / (p-1)) < 1 - 2/p := by
  have h : 0 < p-1 := by linarith
  have h' : 0 < p := by linarith
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ p-7 by linarith) h'.le]

/-- The two lower indices j/4 and j/9 leave the progression sets
    of combined upper density 1/8, with positive slack. -/
theorem mixed_margin : (2:ℝ) * (1/8) < 1 - 2*(1/4 + 1/9) := by norm_num


/-- Log of D Y_a Y_b / Y_g. Write u for log epsilon and H for
    half log D. E bounds the loss in the lower estimate for log Y_g. -/
theorem overlap_cost {u H A B G a b g E : ℝ}
    (small : H ≤ u) (ha : A ≤ a*u - H) (hb : B ≤ b*u - H)
    (hg : g*u - H - E ≤ G) :
    2*H + A + B - G ≤ (a+b-g+1)*u + E := by
  linarith

/-- If a divisor misses the index after division by p, it contains
    every power of p present in the index. -/
theorem full_part {r j p h : ℕ} (hp : p.Prime) (hr : r ∣ j)
    (miss : ¬ r ∣ j/p) (power : h ∣ j)
    (pure : ∀ k : ℕ, ¬ p ∣ k → Nat.Coprime h k) : h ∣ r := by
  obtain ⟨k,rfl⟩ := hr
  have hn : ¬ p ∣ k := by
    rintro ⟨v,rfl⟩
    apply miss
    rw [show r * (p*v) = r*v*p by ring, Nat.mul_div_cancel _ hp.pos]
    exact dvd_mul_right _ _
  exact (pure k hn).dvd_of_dvd_mul_right power

/-- Combining the rank-by-rank geometric mean estimate with abc. -/
theorem square_absorb {L E A : ℝ} (h : L ≤ E + A) (hA : A^2 ≤ E*L)
    (hE : 0 ≤ E) : L ≤ 3*E := by
  by_contra! bad
  have aux := mul_nonneg (show 0 ≤ A-(L-E) by linarith) (show 0 ≤ A+(L-E) by linarith)
  nlinarith [mul_pos (show 0 < L by linarith) (show 0 < L-3*E by linarith),
    sq_nonneg E]

theorem mixed_constants :
    (1/8 : ℝ) = (3/7)*(1-17/24) ∧
    (1/12 : ℝ) = (3/11)*(1-25/36) := by norm_num

/-- Auxiliary classification when 5 is also absent. -/
theorem residual_indices (j : ℕ) (hj : 0 < j)
    (small : ∀ p : ℕ, p.Prime → p ∣ j → p < 5)
    (a : ¬16 ∣ j) (b : ¬27 ∣ j) (c : ¬24 ∣ j) (d : ¬36 ∣ j) :
    j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 12 ∨ j = 18 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases he : j = 1
    · exact Or.inl he
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd he
    have hlt := small p hp hdiv
    have hp2 := hp.two_le
    have hp4 : p ≠ 4 := by
      intro h
      subst p
      exact (by decide : ¬ Nat.Prime 4) hp
    obtain ⟨k,rfl⟩ := hdiv
    have hk : k ∣ p*k := dvd_mul_left _ _
    have pk : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at hj)
    have kl : k < p*k := by nlinarith
    have h := ih k kl pk (fun q hq hd => small q hq (dvd_trans hd hk))
      (fun g => a (dvd_trans g hk)) (fun g => b (dvd_trans g hk))
      (fun g => c (dvd_trans g hk)) (fun g => d (dvd_trans g hk))
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl <;> omega


theorem successor_exponents (j : ℕ) (hj : 0 < j)
    (small : ∀ p : ℕ, p.Prime → p ∣ j → p < 5)
    (a : ¬16 ∣ j) (b : ¬9 ∣ j) (c : ¬24 ∣ j) :
    j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 8 ∨ j = 12 := by
  have h := residual_indices j hj small a (by omega) c (by omega)
  omega

theorem predecessor_exponents (j : ℕ) (hj : 0 < j)
    (small : ∀ p : ℕ, p.Prime → p ∣ j → p < 5)
    (a : ¬4 ∣ j) (b : ¬9 ∣ j) :
    j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 6 := by
  have h := successor_exponents j hj small (by omega) b (by omega)
  omega

theorem cyclotomic_margin {d f : ℝ} (hf : 1 < f) (hd : 0 < d)
    (h : 2*d < f*(f-1)) : 2*(1/f) < 1 - (d-f+1)/d := by
  have hf0 : 0 < f := by linarith
  field_simp
  nlinarith

/-- The two-class Pell calculation at index 7 sets the uniform constant.
The one-class perfect-power calculation has a different density. -/
theorem corrected_constants :
    (1/3 : ℝ) / (1-2/7) = 7/15 ∧
    ((51/50 : ℝ)/3) / (1-(51/50)*(2/7)) = 119/248 ∧
    (119/248 : ℝ) < 1/2 ∧
    (1/2 : ℝ) / (1-2/5) = 5/6 ∧
    (1/4 : ℝ) / (1-1/2) = 1/2 := by norm_num

/-- Allow 5 as a prime factor. The extra cuts at 20, 25 and 45
leave only 5, 10, 15 and 30 among the multiples of 5. -/
theorem pell_residual_indices (j : ℕ) (hj : 0 < j)
    (small : ∀ p : ℕ, p.Prime → p ∣ j → p < 7)
    (a : ¬16 ∣ j) (b : ¬27 ∣ j) (c : ¬24 ∣ j) (d : ¬36 ∣ j)
    (e : ¬20 ∣ j) (f : ¬25 ∣ j) (g : ¬45 ∣ j) :
    j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨
    j = 9 ∨ j = 10 ∨ j = 12 ∨ j = 15 ∨ j = 18 ∨ j = 30 := by
  have aux : ∀ n : ℕ, n ∣ j → ¬ 5 ∣ n →
      ∀ p : ℕ, p.Prime → p ∣ n → p < 5 := by
    intro n hn h5 p hp hd
    have h := small p hp (dvd_trans hd hn)
    have h6 : p ≠ 6 := by
      intro eq
      subst p
      exact (by decide : ¬ Nat.Prime 6) hp
    have hne : p ≠ 5 := by
      intro eq
      subst p
      exact h5 hd
    omega
  by_cases h : 5 ∣ j
  · obtain ⟨k,rfl⟩ := h
    have t := predecessor_exponents k (by omega)
      (aux k (dvd_mul_left _ _) (by omega)) (by omega) (by omega)
    omega
  · have t := residual_indices j hj (aux j (dvd_refl _) h) a b c d
    omega

end PrimeComplete.RankEnvelope
