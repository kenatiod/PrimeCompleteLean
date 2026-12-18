import PrimeComplete.Track2.CombinedCharacterMatrix
import PrimeComplete.Track2.PellIndexBounds

/-!
# Actual Pell ranks of apparition and normalized Lucas primitive divisors

The rank-of-apparition bound is formalized without a split hypothesis.
The remaining primitive-divisor theorem concerns existence, not the local
rank implication. Ordinary Carmichael primitive existence is not assumed
as an axiom in this module.
-/

namespace PrimeComplete.Track2

open Finset

variable {D : ℤ}

/-- Conversely to the earlier scalar-square observation, if the squared
reduced Pell power is one, the y-coordinate vanishes modulo an odd prime.
The norm identity makes the element equal to its conjugate. -/
theorem dvd_y_of_reducePell_pow_two_eq_one (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (f : Pell.Solution₁ D) (n : ℕ)
    (h : (reducePell D q f)^(2*n) = 1) :
    (q : ℤ) ∣ (f^n).y := by
  let z := reducePell D q (f^n)
  have hsq : z*z = 1 := by
    rw [mul_comm 2 n, pow_mul, ← map_pow, pow_two] at h
    exact h
  have hP := congrArg (fun x : ℤ => (x : ZMod q)) (f^n).prop
  push_cast at hP
  have hnorm : z * star z = 1 := by
    apply QuadraticAlgebra.ext
    · simp [z, reducePell, QuadraticAlgebra.re_one] <;> linear_combination hP
    · simp [z, reducePell, QuadraticAlgebra.im_one] <;> ring
  have hstar : z = star z := by
    calc
      z = z*(z*star z) := by rw [hnorm, mul_one]
      _ = (z*z)*star z := by rw [mul_assoc]
      _ = star z := by rw [hsq, one_mul]
  have hi : ((f^n).y : ZMod q) = -((f^n).y : ZMod q) := by
    simpa [z, reducePell] using congrArg (fun w : ModQuad D q => w.im) hstar
  have hqgt : 2 < q := lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq2)
  letI : Fact (2 < q) := ⟨hqgt⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro h0
    apply CharP.neg_one_ne_one (ZMod q) q
    linear_combination -h0
  have hy0 : (2 : ZMod q)*((f^n).y : ZMod q) = 0 := by linear_combination hi
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((mul_eq_zero.mp hy0).resolve_left htwo)

/-- The order of the square of the reduced Pell unit is precisely the
rank of apparition in the actual y-sequence at an odd prime. -/
noncomputable def pellRank (f : Pell.Solution₁ D) (q : ℕ) : ℕ :=
  orderOf ((reducePell D q f)^2)

theorem pell_y_dvd_iff_rank_dvd (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (f : Pell.Solution₁ D) (n : ℕ) :
    (q : ℤ) ∣ (f^n).y ↔ pellRank f q ∣ n := by
  rw [pellRank, orderOf_dvd_iff_pow_eq_one, ← pow_mul]
  exact ⟨reducePell_pow_two_of_dvd_y f n,
    dvd_y_of_reducePell_pow_two_eq_one q hq2 f n⟩

/-- Rank divides half the norm-one period for every odd unramified prime,
with the same proof in the split and nonsplit cases. -/
theorem pell_rank_dvd_half_order (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hD : ¬ ((q : ℤ) ∣ D)) (f : Pell.Solution₁ D) :
    pellRank f q ∣ normOneOrder D q / 2 := by
  have hDJ : jacobiSym D q ≠ 0 := by
    intro hz
    have hL : legendreSym q D = 0 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp
      ((legendreSym.eq_zero_iff q D).mp hL))
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq2
  have hN : 2*(normOneOrder D q / 2) = normOneOrder D q := by
    unfold normOneOrder
    rcases (jacobiSym.trichotomy D q).resolve_left hDJ with hχ | hχ <;>
      rw [hχ] <;> omega
  apply (pell_y_dvd_iff_rank_dvd q hq2 f _).mp
  apply dvd_y_of_reducePell_pow_two_eq_one q hq2
  rw [hN]
  exact reducePell_pow_normOneOrder q hq2 hDJ f

/-- A positive primitive index is exactly the rank, not merely a
multiple of it. -/
theorem pell_rank_eq_of_primitive (f : Pell.Solution₁ D) {d q : ℕ}
    (h : IndexBounds.UnramifiedPrimitive f d q) : pellRank f q = d := by
  obtain ⟨hdpos, hp, hq2, _, hd, he⟩ := h
  letI : Fact q.Prime := ⟨hp⟩
  have hrd := (pell_y_dvd_iff_rank_dvd q hq2 f d).mp hd
  have hrpos : 0 < pellRank f q := by
    by_contra! hr
    have h0 : pellRank f q = 0 := by omega
    rw [h0] at hrd
    simp at hrd
    omega
  have hle := Nat.le_of_dvd hdpos hrd
  have hge : d ≤ pellRank f q := by
    by_contra! hlt
    exact he _ hrpos hlt ((pell_y_dvd_iff_rank_dvd q hq2 f _).mpr (dvd_refl _))
  omega

theorem primitive_rank_dvd_half_order (f : Pell.Solution₁ D) {d q : ℕ}
    (h : IndexBounds.UnramifiedPrimitive f d q) :
    d ∣ normOneOrder D q / 2 := by
  have he := pell_rank_eq_of_primitive f h
  obtain ⟨_, hp, hq2, hD, _, _⟩ := h
  letI : Fact q.Prime := ⟨hp⟩
  rw [← he]
  exact pell_rank_dvd_half_order q hq2 hD f

/-- General divisor matching now has only the primitive-existence input;
the former local-order hypothesis has been discharged. -/
theorem divisor_capacity_matching_of_primitive (f : Pell.Solution₁ D)
    (n : ℕ) (Q : Finset ℕ) (hsmooth : IndexBounds.OddExternalSmooth D (f^n).y Q)
    (hprimitive : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q) :
    ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2 :=
  IndexBounds.divisor_capacity_matching f n Q hsmooth hprimitive
    (fun q => normOneOrder D q / 2) (fun _ _ h => primitive_rank_dvd_half_order f h)

theorem no_smooth_of_no_divisor_matching_of_primitive (f : Pell.Solution₁ D)
    (n : ℕ) (Q : Finset ℕ)
    (hprimitive : ∀ d ∈ IndexBounds.nontrivialDivisors n,
      ∃ q, IndexBounds.UnramifiedPrimitive f d q)
    (hno : ¬ ∃ g : ↥(IndexBounds.nontrivialDivisors n) → ↥Q, Function.Injective g ∧
      ∀ d, d.1 ∣ normOneOrder D (g d).1 / 2) :
    ¬ IndexBounds.OddExternalSmooth D (f^n).y Q := by
  intro hsmooth
  exact hno (divisor_capacity_matching_of_primitive f n Q hsmooth hprimitive)

/-! ## Normalized Lucas/Pell representation

Replace parameter D by x₁²−1 = D y₁², and use the unit (x₁,1).
Its y-coordinate is the normalized Lucas sequence U_n = y_n/y₁.
No division by y₁ is needed in the formal representation.
-/

def normalizedPell (f : Pell.Solution₁ D) : Pell.Solution₁ (f.x^2-1) :=
  Pell.Solution₁.mk f.x 1 (by ring)

def normalizedU (f : Pell.Solution₁ D) (n : ℕ) : ℤ :=
  (normalizedPell f ^ n).y

theorem normalized_pell_coordinates (f : Pell.Solution₁ D) (n : ℕ) :
    (f^n).x = (normalizedPell f ^ n).x ∧ (f^n).y = f.y * normalizedU f n := by
  induction n with
  | zero => simp [normalizedU]
  | succ n ih =>
    rcases ih with ⟨hx, hy⟩
    simp only [normalizedU, pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    change (f^n).x*f.x + D*(f^n).y*f.y =
      (normalizedPell f ^ n).x*f.x + (f.x^2-1)*(normalizedPell f ^ n).y*1 ∧
      (f^n).x*f.y + (f^n).y*f.x =
      f.y*((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x)
    rw [hx, hy]
    unfold normalizedU
    constructor
    · linear_combination -(normalizedPell f ^ n).y * f.prop
    · ring

@[simp] theorem normalizedU_zero (f : Pell.Solution₁ D) : normalizedU f 0 = 0 := by
  simp [normalizedU]

@[simp] theorem normalizedU_one (f : Pell.Solution₁ D) : normalizedU f 1 = 1 := by
  simp [normalizedU, normalizedPell]

/-- This is exactly the Lucas recurrence for L=2x₁, M=1. -/
theorem normalizedU_recurrence (f : Pell.Solution₁ D) (n : ℕ) :
    normalizedU f (n+2) = 2*f.x*normalizedU f (n+1) - normalizedU f n := by
  unfold normalizedU
  change ((normalizedPell f ^ n * normalizedPell f) * normalizedPell f).y =
    2*f.x*(normalizedPell f ^ n * normalizedPell f).y - (normalizedPell f ^ n).y
  simp only [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  change ((normalizedPell f ^ n).x*f.x +
      (f.x^2-1)*(normalizedPell f ^ n).y*1)*1 +
      ((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x)*f.x =
    2*f.x*((normalizedPell f ^ n).x*1+(normalizedPell f ^ n).y*f.x) -
      (normalizedPell f ^ n).y
  ring

/-- Transfer a primitive divisor of the normalized sequence, outside the
discriminant and 2, to an actual unramified Pell primitive divisor. -/
theorem unramified_primitive_of_normalized (f : Pell.Solution₁ D)
    (d q : ℕ) (hdpos : 0 < d) (hp : q.Prime) (hq2 : q ≠ 2)
    (hΔ : ¬ ((q : ℤ) ∣ f.x^2-1))
    (hd : (q : ℤ) ∣ normalizedU f d)
    (he : ∀ n : ℕ, 0 < n → n < d → ¬ ((q : ℤ) ∣ normalizedU f n)) :
    IndexBounds.UnramifiedPrimitive f d q := by
  have heq : f.x^2-1 = D*f.y^2 := by linarith only [f.prop]
  have hD : ¬ ((q : ℤ) ∣ D) := by
    intro h
    apply hΔ
    rw [heq]
    exact dvd_mul_of_dvd_left h _
  have hy : ¬ ((q : ℤ) ∣ f.y) := by
    intro h
    apply hΔ
    rw [heq, pow_two]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
  refine ⟨hdpos, hp, hq2, hD, ?_, ?_⟩
  · rw [(normalized_pell_coordinates f d).2]
    exact dvd_mul_of_dvd_right hd _
  · intro n hn hnd hq
    rw [(normalized_pell_coordinates f n).2] at hq
    letI : Fact q.Prime := ⟨hp⟩
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq
    push_cast at hzero
    have hy0 : (f.y : ZMod q) ≠ 0 :=
      fun hz => hy ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    exact he n hn hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hzero).resolve_left hy0))

#print axioms dvd_y_of_reducePell_pow_two_eq_one
#print axioms pell_y_dvd_iff_rank_dvd
#print axioms pell_rank_dvd_half_order
#print axioms pell_rank_eq_of_primitive
#print axioms primitive_rank_dvd_half_order
#print axioms divisor_capacity_matching_of_primitive
#print axioms no_smooth_of_no_divisor_matching_of_primitive
#print axioms normalized_pell_coordinates
#print axioms normalizedU_recurrence
#print axioms unramified_primitive_of_normalized

end PrimeComplete.Track2
