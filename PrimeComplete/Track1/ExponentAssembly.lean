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
  rw [Finset.prod_pow]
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
end PrimeComplete.ExponentAssembly
