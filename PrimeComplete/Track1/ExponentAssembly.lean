import PrimeComplete.Track1.RankEnvelope

namespace PrimeComplete.RankEnvelope
open Finset

/-- Count *both* signs once, even if the progressions overlap. -/
noncomputable def rankUnion (h y : ℕ) : Finset ℕ :=
  ((range (y+1)).filter (fun q => q.Prime ∧ 2*h ∣ q-1)) ∪
  ((range (y+1)).filter (fun q => q.Prime ∧ 2*h ∣ q+1))

theorem mem_rankUnion {r h q y : ℕ} (hq : q.Prime) (hy : q ≤ y)
    (hh : h ∣ r) (ho : 2*r ∣ q-1 ∨ 2*r ∣ q+1) : q ∈ rankUnion h y := by
  have hm : q ∈ range (y+1) := mem_range.mpr (by omega)
  rcases rank_progression hh ho with a | b
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hm,hq,a⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hm,hq,b⟩))

/-- A progression estimate must be supplied on the actual two-class union. -/
theorem rank_mass_le {h y : ℕ} (S : Finset ℕ) (rank : ℕ → ℕ) (E : ℝ)
    (hr : ∀ q ∈ S, Nat.Prime q ∧ q ≤ y ∧ h ∣ rank q ∧
      (2*rank q ∣ q-1 ∨ 2*rank q ∣ q+1))
    (estimate : (∑ q ∈ rankUnion h y, Real.log (q : ℝ)) ≤
      2 * (y : ℝ) / (Nat.totient (2*h) : ℝ) + E) :
    (∑ q ∈ S, Real.log (q : ℝ)) ≤ 2 * (y : ℝ) / (Nat.totient (2*h) : ℝ) + E := by
  apply le_trans _ estimate
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨a,b,c,d⟩ := hr q hq
    exact mem_rankUnion a b c d
  · intro q hq _
    have hp : Nat.Prime q := by
      rcases mem_union.mp hq with a | a <;> exact (mem_filter.mp a).2.1
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
end PrimeComplete.RankEnvelope

namespace PrimeComplete.ExponentAssembly

/-- Joint modular observations separate exponent vectors from zero.
The observation map can encode several rows at different precisions. -/
theorem forced_power {ι V : Type} [Fintype ι] [Zero V] {l : ℕ}
    (p e : ι → ℕ) (observe : (ι → ZMod l) → V)
    (detect : ∀ v, observe v = 0 → v = 0)
    (rows : observe (fun i => (e i : ZMod l)) = 0) :
    ∃ u : ℕ, (∏ i, p i ^ e i) = u ^ l := by
  have h := detect _ rows
  have hd : ∀ i, l ∣ e i := by
    intro i
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact congrFun h i
  refine ⟨∏ i, p i ^ (e i / l), ?_⟩
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.div_mul_cancel (hd i)]

/-- At odd character order, either sign of a unit gap gives zero. -/
theorem odd_character_zero {l : ℕ} (h : Odd l) (x : ZMod l)
    (hx : x + x = 0) : x = 0 := by
  obtain ⟨k,hk⟩ := h
  have hzero : (l : ZMod l) = 0 := ZMod.natCast_self l
  have he : (l : ZMod l) = 2 * (k : ZMod l) + 1 := by
    exact (congrArg (fun n : ℕ => (n : ZMod l)) hk).trans (by push_cast; rfl)
  have hs : (2 : ZMod l) * x = 0 := by rw [two_mul, hx]
  calc
    x = (l : ZMod l) * x - (k : ZMod l) * (2 * x) := by rw [he]; ring
    _ = 0 := by rw [hzero, hs]; ring

/-- Disjoint sign requirements on one shared exponent class. -/
theorem collision {ι V : Type} (row : ι → V) {a b : V}
    (hne : a ≠ b) : ¬ ∃ e, row e = a ∧ row e = b := by
  rintro ⟨e,ha,hb⟩
  exact hne (ha.symm.trans hb)

/-- A nontrivial cube root of unity detects a multiple of three. -/
theorem cube_period {M : Type} [Monoid M] (z : M)
    (h3 : z^3 = 1) (h1 : z ≠ 1) (h2 : z^2 ≠ 1)
    (a : ℕ) (ha : z^a = 1) : 3 ∣ a := by
  have hm : z^(a%3) = 1 := by
    calc
      _ = z^(a%3 + 3*(a/3)) := by rw [pow_add, pow_mul, h3, one_pow, mul_one]
      _ = 1 := by rw [Nat.mod_add_div, ha]
  rcases (show a%3 = 0 ∨ a%3 = 1 ∨ a%3 = 2 by omega) with h | h | h
  · omega
  · rw [h, pow_one] at hm
    exact (h1 hm).elim
  · rw [h] at hm
    exact (h2 hm).elim

theorem coupled_13_19 (a b : ℕ)
    (h13 : (2 : ZMod 13)^a * 11^b = -1)
    (h19 : (2 : ZMod 19)^a * 11^b = -1) : 3 ∣ a ∧ 3 ∣ b := by
  have ha : 3 ∣ a := by
    apply cube_period (7 : ZMod 19) (by decide) (by decide) (by decide)
    have t := congrArg (fun x : ZMod 19 => x^6) h19
    change ((2 : ZMod 19)^a * 11^b)^6 = (-1)^6 at t
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 6, Nat.mul_comm b 6,
      pow_mul, pow_mul, show (2 : ZMod 19)^6 = 7 by decide,
      show (11 : ZMod 19)^6 = 1 by decide, one_pow, mul_one] at t
    exact t.trans (by decide)
  have hab : 3 ∣ a+b := by
    apply cube_period (3 : ZMod 13) (by decide) (by decide) (by decide)
    have t := congrArg (fun x : ZMod 13 => x^4) h13
    change ((2 : ZMod 13)^a * 11^b)^4 = (-1)^4 at t
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 4, Nat.mul_comm b 4,
      pow_mul, pow_mul, show (2 : ZMod 13)^4 = 3 by decide,
      show (11 : ZMod 13)^4 = 3 by decide, ← pow_add] at t
    exact t.trans (by decide)
  exact ⟨ha, by omega⟩

/-- An exact power residue is necessary for every prime of the other side. -/
theorem residue_root {q d : ℕ} (C U s : ZMod q) (hd : 0 < d)
    (hs : C * U^d = s) : ∃ w : ZMod q, w^d = C^(d-1)*s := by
  refine ⟨C * U, ?_⟩
  rw [mul_pow, ← hs, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]

theorem density_357 :
    (2/3 : ℝ)*(4/5)*(6/7) = 16/35 ∧
    (51/50 : ℝ)*(16/35) < 1/2 := by norm_num


/-- Analytic input W is the log mass of primes admitting the *same*
    signed sixth-power residue. No equidistribution is assumed here. -/
theorem sixth_budget {M R W H B t K : ℝ} (ht : 0 ≤ t)
    (radical : R ≤ M/6 + H - B/6 + W)
    (abc : M ≤ t*R+K) (gap : t < 6) :
    M ≤ (t*(H-B/6+W)+K)/(1-t/6) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-t/6)).mpr
  linarith [mul_le_mul_of_nonneg_left radical ht]

theorem sixth_constants :
    (1/3 : ℝ)/(1-1/6) = 2/5 ∧
    ((51/50 : ℝ)/3)/(1-(51/50)/6) = 34/83 ∧
    (34/83 : ℝ) < 1/2 := by norm_num

end PrimeComplete.ExponentAssembly
