import PrimeComplete.Track1.DirectExclusion

/-! A lower bound on the prime index of every consecutive product in an
interval. Finite prefix coverage and separation are explicit hypotheses. -/

namespace PrimeComplete.DipDepth

noncomputable def boundary (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

def level (m : ℕ) : ℕ :=
  Nat.count Nat.Prime (_root_.Track1.greatestPrimeFactor (m*(m+1))) + 1

theorem level_prime {m : ℕ} (hm : 0 < m) :
    orderPrime (level m) = _root_.Track1.greatestPrimeFactor (m*(m+1)) := by
  have hp := _root_.Track1.greatestPrimeFactor_prime
    (show 1 < m*(m+1) by nlinarith)
  unfold level orderPrime
  rw [Nat.add_sub_cancel]
  exact Nat.nth_count hp

theorem log_product {m : ℕ} (hm : 0 < m) :
    Real.log ((m*(m+1) : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) + Real.log 2 := by
  have h : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpos : 0 < (m : ℝ) := by positivity
  have hplus : Real.log ((m : ℝ)+1) ≤ Real.log 2 + Real.log (m : ℝ) := by
    calc
      _ ≤ Real.log (2*(m : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) hpos.ne'
  push_cast
  rw [Real.log_mul hpos.ne' (by positivity)]
  linarith

/-- The lower endpoint alone suffices. The index cutoff k may exceed n. -/
theorem interval_floor {R n k m : ℕ} {κ C H : ℝ}
    (hκ : 0 < κ) (hC : 0 ≤ C) (hx : TailEffectiveX1Z R κ C H)
    (hp : 0 < boundary n)
    (hpre : ∀ x : ℕ, 0 < x →
      _root_.Track1.greatestPrimeFactor (x*(x+1)) ≤ orderPrime R →
      x*(x+1) < boundary n)
    (sep : 2*(C*(orderPrime k : ℝ)^(1/κ)+H) + Real.log 2 <
      Real.log (boundary n : ℝ))
    (hm : 0 < m) (lo : boundary n ≤ m*(m+1)) : k < level m := by
  by_contra! h
  have hg : _root_.Track1.greatestPrimeFactor (m*(m+1)) ≤ orderPrime k := by
    rw [← level_prime hm]
    unfold orderPrime
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have ht : orderPrime R < _root_.Track1.greatestPrimeFactor (m*(m+1)) := by
    by_contra! he
    exact (not_lt_of_ge lo) (hpre m hm he)
  have hu := (hx m hm ht).trans (effectiveX1Z_envelope_mono (B := H)
    hκ hC _ (orderPrime k : ℝ) (by positivity) (by exact_mod_cast hg))
  have hl := Real.log_le_log (show 0 < (boundary n : ℝ) by exact_mod_cast hp)
    (show (boundary n : ℝ) ≤ ((m*(m+1) : ℕ) : ℝ) by exact_mod_cast lo)
  linarith [log_product hm]

theorem diagonal_from_30
    {κ C H : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C)
    (hx : TailEffectiveX1Z 36 κ C H)
    (hpre : ∀ x : ℕ, 0 < x →
      _root_.Track1.greatestPrimeFactor (x*(x+1)) ≤ orderPrime 36 →
      x*(x+1) < boundary 30)
    (sep : ∀ k : ℕ, 36 < k →
      2*(C*(orderPrime k : ℝ)^(1/κ)+H) + Real.log 2 <
      Real.log (boundary k : ℝ))
    {n m : ℕ} (hn : 30 ≤ n) (hm : 0 < m)
    (lo : boundary n ≤ m*(m+1)) : n < level m := by
  have hmono : Monotone boundary := by
    apply monotone_nat_of_le_succ
    intro i
    unfold boundary
    rw [Finset.prod_range_succ]
    have hpr : (Nat.nth Nat.Prime i).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    simpa using Nat.mul_le_mul_left (∏ j ∈ Finset.range i, Nat.nth Nat.Prime j)
      hpr.one_le
  have cover : ∀ x : ℕ, 0 < x →
      _root_.Track1.greatestPrimeFactor (x*(x+1)) ≤ orderPrime 36 →
      x*(x+1) < boundary n :=
    fun x h g => lt_of_lt_of_le (hpre x h g) (hmono hn)
  have hp : 0 < boundary n := by
    unfold boundary
    apply Finset.prod_pos
    intro i _
    have hpr : (Nat.nth Nat.Prime i).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    exact hpr.pos
  by_cases h : 36 < n
  · exact interval_floor hκ hC hx hp cover (sep n h) hm lo
  · by_contra! he
    have hg : _root_.Track1.greatestPrimeFactor (m*(m+1)) ≤ orderPrime 36 := by
      rw [← level_prime hm]
      unfold orderPrime
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    exact (not_lt_of_ge lo) (cover m hm hg)

/-- Compatibility of a measured start with a separation test at another prime.
The log data and root values are parameters, so no rounding enters the lemma. -/
theorem slope_constraint {C a b H L T : ℝ}
    (witness : L ≤ C*b + H) (separate : 2*(C*a + H) + Real.log 2 < T) :
    2*L + Real.log 2 - T < 2*C*(b-a) := by
  linarith

/-- Coarse enclosures for the 383-smooth witness and the 157 cutoff
already contradict the unit slope. The numerical inputs are explicit. -/
theorem unit_slope_obstruction {a b H L T : ℝ}
    (ha : 29 ≤ a) (hb : b ≤ 53) (hl : 96 ≤ L) (ht : T ≤ 143)
    (witness : L ≤ b + H) (separate : 2*(a + H) + Real.log 2 < T) :
    False := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end PrimeComplete.DipDepth
