import PrimeComplete.Track2.Squeeze
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Full-support signed lattice counting

Ken Clements and ChatGPT, December 2026.

A coordinate is a sign (Bool) and a natural magnitude offset n,
representing magnitude n+1. Thus zero coordinates are excluded and
both orientations are counted. The nested product is a concrete
encoding of the r-dimensional signed exponent lattice.

The weights can be any strictly positive reals; prime logarithms
are the intended specialization. Counting results do not assume
any distribution of the logarithmic linear forms.
-/

namespace PrimeComplete.Track1.LatticeCounting

open scoped BigOperators
open Filter

/-- Full-support signed exponent codes. -/
def Code : ℕ → Type
  | 0 => Unit
  | r+1 => (Bool × ℕ) × Code r

/-- Weighted l1 mass; the sign has no effect on mass. -/
noncomputable def mass : (r : ℕ) → (Fin r → ℝ) → Code r → ℝ
  | 0, _, _ => 0
  | r+1, w, z => ((z.1.2 : ℝ)+1)*w 0 + mass r (fun i => w i.succ) z.2

theorem mass_nonneg {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) (z : Code r) : 0 ≤ mass r w z := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    change 0 ≤ ((z.1.2 : ℝ)+1)*w 0 + mass r (fun i => w i.succ) z.2
    have h := ih (fun i => w i.succ) (fun i => hw i.succ) z.2
    have h0 := hw 0
    positivity

/-- Product of two nonnegative summable families, with exact total. -/
theorem summable_mul_pair {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun z : α × β => f z.1 * g z.2) := by
  apply (summable_prod_of_nonneg (f := fun z : α × β => f z.1*g z.2)
    (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))).2
  refine ⟨fun a => hg.mul_left (f a), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

theorem tsum_mul_pair {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    (∑' z : α × β, f z.1 * g z.2) = (∑' a, f a)*(∑' b, g b) := by
  rw [(summable_mul_pair hf hg hf0 hg0).tsum_prod' (fun a => hg.mul_left (f a))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

/-- Geometric sum for the magnitudes 1,2,... . -/
theorem magnitude_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => Real.exp (-x*((n : ℝ)+1)))
      (1/(Real.exp x-1)) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hq.le hq1).mul_left q
  have he (n : ℕ) : Real.exp (-x*((n : ℝ)+1)) = q*q^n := by
    rw [show -x*((n : ℝ)+1) = -x + (n : ℝ)*(-x) by ring,
      Real.exp_add, Real.exp_nat_mul]
  have hval : q*(1-q)⁻¹ = 1/(Real.exp x-1) := by
    have hpos : 0 < Real.exp x := Real.exp_pos _
    have hgt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    dsimp [q]
    rw [Real.exp_neg]
    field_simp
  rw [← hval]
  rw [show (fun n : ℕ => Real.exp (-x*((n : ℝ)+1))) =
    (fun n : ℕ => q*q^n) from funext he]
  exact h

/-- Two signs for each strictly positive magnitude. -/
theorem coordinate_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : Bool × ℕ => Real.exp (-x*((z.2 : ℝ)+1)))
      (2/(Real.exp x-1)) := by
  have hg := magnitude_hasSum hx
  have hb : (∑' _ : Bool, (1 : ℝ)) = 2 := by rw [tsum_fintype]; simp
  have hf : Summable (fun _ : Bool => (1 : ℝ)) := (hasSum_fintype _).summable
  have h0 : ∀ b : Bool, 0 ≤ (1 : ℝ) := fun _ => zero_le_one
  have hg0 : ∀ n : ℕ, 0 ≤ Real.exp (-x*((n : ℝ)+1)) := fun _ => (Real.exp_pos _).le
  have hm := summable_mul_pair hf hg.summable h0 hg0
  have ht := tsum_mul_pair hf hg.summable h0 hg0
  simp only [one_mul] at hm ht
  rw [hg.tsum_eq, hb] at ht
  have he : (∑' z : Bool × ℕ, Real.exp (-x*((z.2 : ℝ)+1))) =
      2/(Real.exp x-1) := by rw [ht]; ring
  rw [← he]
  exact hm.hasSum

/-- The partition function is an actual convergent series, not just a
formal product. All weights must be strictly positive. -/
theorem generating_hasSum {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) :
    HasSum (fun z : Code r => Real.exp (-s*mass r w z))
      (∏ i : Fin r, 2/(Real.exp (s*w i)-1)) := by
  induction r with
  | zero =>
    change HasSum (fun _ : Unit => Real.exp (-s*0))
      (∏ i : Fin 0, 2/(Real.exp (s*w i)-1))
    simp
  | succ r ih =>
    have hhead := coordinate_hasSum (mul_pos hs (hw 0))
    have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
    let f : Bool × ℕ → ℝ := fun z => Real.exp (-(s*w 0)*((z.2 : ℝ)+1))
    let g : Code r → ℝ := fun z => Real.exp (-s*mass r (fun i => w i.succ) z)
    have hf0 : ∀ z, 0 ≤ f z := fun _ => (Real.exp_pos _).le
    have hg0 : ∀ z, 0 ≤ g z := fun _ => (Real.exp_pos _).le
    have hm := summable_mul_pair hhead.summable htail.summable hf0 hg0
    have ht := tsum_mul_pair hhead.summable htail.summable hf0 hg0
    have he (z : Code (r+1)) :
        Real.exp (-s*mass (r+1) w z) = f z.1*g z.2 := by
      change Real.exp (-s*(((z.1.2 : ℝ)+1)*w 0 +
        mass r (fun i => w i.succ) z.2)) = f z.1*g z.2
      dsimp [f,g]
      rw [← Real.exp_add]
      congr 1
      ring
    have hsum := hm.hasSum
    rw [ht, hhead.tsum_eq, htail.tsum_eq] at hsum
    rw [Fin.prod_univ_succ]
    rw [show (fun z : Code (r+1) => Real.exp (-s*mass (r+1) w z)) =
      (fun z : Code (r+1) => f z.1*g z.2) from funext he]
    exact hsum

noncomputable def partition {r : ℕ} (w : Fin r → ℝ) (s : ℝ) : ℝ :=
  ∑' z : Code r, Real.exp (-s*mass r w z)

theorem generating_function {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) :
    partition w s = ∏ i : Fin r, 2/(Real.exp (s*w i)-1) :=
  (generating_hasSum w hw hs).tsum_eq

/-- Rankin's trick for any finite collection within a mass budget.
No independence/equidistribution assumption is made. -/
theorem rankin_finset {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s T : ℝ} (hs : 0 < s)
    (U : Finset (Code r)) (hU : ∀ z ∈ U, mass r w z ≤ T) :
    (U.card : ℝ) ≤ Real.exp (s*T) *
      (∏ i : Fin r, 2/(Real.exp (s*w i)-1)) := by
  have hsum := generating_hasSum w hw hs
  have hle : (U.card : ℝ)*Real.exp (-s*T) ≤
      ∑ z ∈ U, Real.exp (-s*mass r w z) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro z hz
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left (hU z hz) hs.le
      linarith)
  have h := hle.trans (hsum.summable.sum_le_tsum U
    (fun z _ => (Real.exp_pos _).le))
  rw [hsum.tsum_eq] at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (s*T)).le
  have he : Real.exp (-s*T)*Real.exp (s*T) = 1 := by
    rw [← Real.exp_add, show -s*T+s*T = 0 by ring, Real.exp_zero]
  rw [mul_assoc, he, mul_one] at h'
  exact h'.trans_eq (mul_comm _ _)

/-- Every bounded mass region is finite. Construct a finite containing
box one coordinate at a time, using positivity of every weight. -/
theorem mass_region_finite {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) (T : ℝ) :
    {z : Code r | mass r w z ≤ T}.Finite := by
  classical
  induction r with
  | zero =>
    change {z : Unit | mass 0 w z ≤ T}.Finite
    exact Set.toFinite _
  | succ r ih =>
    have htail := ih (fun i => w i.succ) (fun i => hw i.succ)
    obtain ⟨B,hB⟩ := exists_nat_gt (T / w 0)
    let head : Finset (Bool × ℕ) := (Finset.univ : Finset Bool).product (Finset.range B)
    let box := head.product htail.toFinset
    apply box.finite_toSet.subset
    intro z hz
    change mass (r+1) w z ≤ T at hz
    have h0 := hw 0
    have ht0 := mass_nonneg (fun i => w i.succ) (fun i => hw i.succ) z.2
    change ((z.1.2 : ℝ)+1)*w 0 + mass r (fun i => w i.succ) z.2 ≤ T at hz
    have hh0 : 0 ≤ ((z.1.2 : ℝ)+1)*w 0 := by positivity
    have hhead : (z.1.2 : ℝ) < B := by
      have hle : (z.1.2 : ℝ) ≤ T/w 0 := by
        apply (le_div_iff₀ h0).2
        nlinarith
      exact hle.trans_lt hB
    have htailmem : z.2 ∈ htail.toFinset := by
      apply htail.mem_toFinset.mpr
      change mass r (fun i => w i.succ) z.2 ≤ T
      linarith
    change z ∈ box
    unfold box head
    rw [Finset.product_eq_sprod, Finset.mem_product,
      Finset.product_eq_sprod, Finset.mem_product]
    exact ⟨⟨Finset.mem_univ _, Finset.mem_range.mpr (by exact_mod_cast hhead)⟩, htailmem⟩

/-- Exact count of full-support signed exponent codes with mass ≤ T. -/
noncomputable def count {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) (T : ℝ) : ℕ :=
  (mass_region_finite w hw T).toFinset.card

theorem rankin_inequality {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s T : ℝ} (hs : 0 < s) :
    (count w hw T : ℝ) ≤ Real.exp (s*T) *
      (∏ i : Fin r, 2/(Real.exp (s*w i)-1)) := by
  apply rankin_finset w hw hs
  intro z hz
  exact (mass_region_finite w hw T).mem_toFinset.mp hz

/-- Replace each exponential denominator by its linear lower bound. -/
theorem partition_linear_bound {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s) :
    (∏ i : Fin r, 2/(Real.exp (s*w i)-1)) ≤
      (2/s)^r / (∏ i : Fin r, w i) := by
  have hfac (i : Fin r) : 2/(Real.exp (s*w i)-1) ≤ (2/s)/w i := by
    have hx := mul_pos hs (hw i)
    have he : 1 < Real.exp (s*w i) := Real.one_lt_exp_iff.mpr hx
    have hl : s*w i ≤ Real.exp (s*w i)-1 := by
      linarith [Real.add_one_le_exp (s*w i)]
    rw [div_div]
    exact (div_le_div_iff₀ (sub_pos.mpr he) hx).2 (by linarith)
  calc
    _ ≤ ∏ i : Fin r, (2/s)/w i := by
      apply Finset.prod_le_prod
      · intro i _
        have he := Real.one_lt_exp_iff.mpr (mul_pos hs (hw i))
        positivity
      · intro i _
        exact hfac i
    _ = _ := by rw [Finset.prod_div_distrib]; simp [div_pow]

theorem rankin_linear {r : ℕ} (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {s T : ℝ} (hs : 0 < s) :
    (count w hw T : ℝ) ≤ Real.exp (s*T) *
      ((2/s)^r / (∏ i : Fin r, w i)) :=
  (rankin_inequality w hw hs).trans
    (mul_le_mul_of_nonneg_left (partition_linear_bound w hw hs) (Real.exp_pos _).le)

/-- Evaluate the linear-denominator bound at s=r/T.
This minimizes that simplified bound, not necessarily the exact product. -/
theorem rankin_optimized {r : ℕ} (hr : 0 < r) (w : Fin r → ℝ)
    (hw : ∀ i, 0 < w i) {T : ℝ} (hT : 0 < T) :
    (count w hw T : ℝ) ≤
      (2*Real.exp 1*T/(r : ℝ))^r / (∏ i : Fin r, w i) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have h := rankin_linear w hw (T := T) (show 0 < (r : ℝ)/T by positivity)
  have he : (r : ℝ)/T*T = r := by field_simp
  rw [he] at h
  have hexp : Real.exp (r : ℝ) = (Real.exp 1)^r := by
    simpa using Real.exp_nat_mul 1 r
  rw [hexp] at h
  apply h.trans_eq
  have he2 : Real.exp 1 * (2 / ((r : ℝ)/T)) =
      2*Real.exp 1*T/(r : ℝ) := by field_simp <;> ring
  rw [← mul_div_assoc, ← mul_pow, he2]

/-- The first r primes, indexed from zero internally. -/
noncomputable def primeWeight {r : ℕ} (i : Fin r) : ℝ :=
  Real.log (Nat.nth Nat.Prime i : ℝ)

theorem primeWeight_pos {r : ℕ} (i : Fin r) : 0 < primeWeight i := by
  have hinf : (Set.ofPred Nat.Prime).Infinite :=
    Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
  have hp := Nat.nth_mem_of_infinite hinf (i : ℕ)
  exact Real.log_pos (by exact_mod_cast hp.one_lt)

theorem prime_generating_function (r : ℕ) {s : ℝ} (hs : 0 < s) :
    partition (primeWeight (r := r)) s =
      ∏ i : Fin r, 2/((Nat.nth Nat.Prime i : ℝ)^s-1) := by
  rw [generating_function _ primeWeight_pos hs]
  apply Finset.prod_congr rfl
  intro i _
  have hinf : (Set.ofPred Nat.Prime).Infinite :=
    Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime
  have hp := Nat.nth_mem_of_infinite hinf (i : ℕ)
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
  unfold primeWeight
  rw [mul_comm s]

theorem prime_rankin (r : ℕ) {s T : ℝ} (hs : 0 < s) :
    (count (primeWeight (r := r)) primeWeight_pos T : ℝ) ≤
      Real.exp (s*T) * (∏ i : Fin r, 2/((Nat.nth Nat.Prime i : ℝ)^s-1)) := by
  have h := rankin_inequality (primeWeight (r := r)) primeWeight_pos (T := T) hs
  rw [← generating_function _ primeWeight_pos hs, prime_generating_function r hs] at h
  exact h

#print axioms generating_function
#print axioms rankin_inequality
#print axioms rankin_optimized
#print axioms prime_generating_function
#print axioms prime_rankin

end PrimeComplete.Track1.LatticeCounting
