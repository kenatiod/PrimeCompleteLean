import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Square Root Squeeze and logarithmic unit-gap criterion

Ken Clements and ChatGPT, December 2026.
These exact equivalences and bounds do not assume the termination of
A141399. They do not themselves prove exclusion in unbounded dimension.
-/

namespace PrimeComplete.Track2

open scoped BigOperators

/-- The arithmetic mean of k and k+1. -/
noncomputable def arithmeticMean (k : ℕ) : ℝ := (k : ℝ) + 1/2

/-- The geometric mean of k and k+1. -/
noncomputable def geometricMean (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))

theorem square_discriminant_iff (m k : ℕ) :
    4*m+1 = (2*k+1)^2 ↔ m = k*(k+1) := by
  constructor <;> intro h <;> nlinarith

theorem mean_square_gap (k : ℕ) :
    arithmeticMean k ^ 2 - geometricMean k ^ 2 = 1/4 := by
  unfold arithmeticMean geometricMean
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem geometric_lt_arithmetic (k : ℕ) :
    geometricMean k < arithmeticMean k := by
  have hg : 0 ≤ geometricMean k := Real.sqrt_nonneg _
  have ha : 0 < arithmeticMean k := by unfold arithmeticMean; positivity
  have h := mean_square_gap k
  by_contra hn
  have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
    (show 0 ≤ geometricMean k + arithmeticMean k by linarith)
  nlinarith

theorem mean_gap_exact (k : ℕ) :
    arithmeticMean k - geometricMean k =
      1 / (4 * (arithmeticMean k + geometricMean k)) := by
  have hg : 0 ≤ geometricMean k := Real.sqrt_nonneg _
  have ha : 0 < arithmeticMean k := by unfold arithmeticMean; positivity
  have h := mean_square_gap k
  have hden : 0 < 4 * (arithmeticMean k + geometricMean k) := by positivity
  apply (eq_div_iff (ne_of_gt hden)).2
  nlinarith

theorem geometric_gt_k {k : ℕ} (hk : 0 < k) :
    (k : ℝ) < geometricMean k := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsq : geometricMean k ^ 2 = (k : ℝ) * ((k : ℝ)+1) :=
    Real.sq_sqrt (by positivity)
  have hg : 0 ≤ geometricMean k := Real.sqrt_nonneg _
  by_contra hn
  have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
    (show 0 ≤ (k : ℝ) + geometricMean k by linarith)
  nlinarith

/-- Original squeeze, with strict upper bound on the half-integer deficit. -/
theorem mean_gap_bound {k : ℕ} (hk : 0 < k) :
    0 < arithmeticMean k - geometricMean k ∧
      arithmeticMean k - geometricMean k < 1 / (8 * (k : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨sub_pos.mpr (geometric_lt_arithmetic k), ?_⟩
  rw [mean_gap_exact]
  have ha : 0 < arithmeticMean k := by unfold arithmeticMean; positivity
  have hg : 0 ≤ geometricMean k := Real.sqrt_nonneg _
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  have h := geometric_gt_k hk
  unfold arithmeticMean
  linarith

/-- Exact arithmetic membership in the shrinking interval. -/
theorem sqrt_squeeze_iff {m k : ℕ} (hk : 0 < k) :
    m = k*(k+1) ↔
    (k : ℝ) + 1/2 - 1/(8*(k : ℝ)) < Real.sqrt (m : ℝ) ∧
      Real.sqrt (m : ℝ) < (k : ℝ) + 1/2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hks : 0 < (k : ℝ) := by linarith
  constructor
  · intro hm
    subst m
    push_cast
    have h := mean_gap_bound hk
    unfold arithmeticMean geometricMean at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨hl,hu⟩
    have hs := Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)
    have hs0 := Real.sqrt_nonneg (m : ℝ)
    have hsmall : 0 < 1/(8*(k : ℝ)) := by positivity
    have hsmall' : 1/(8*(k : ℝ)) ≤ 1/8 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)).2
      linarith
    have hlow : 0 < (k : ℝ)+1/2-1/(8*(k : ℝ)) := by linarith
    have h1 := mul_pos (sub_pos.mpr hl)
      (show 0 < Real.sqrt (m : ℝ) + ((k : ℝ)+1/2-1/(8*(k : ℝ))) by linarith)
    have h2 := mul_pos (sub_pos.mpr hu)
      (show 0 < (k : ℝ)+1/2+Real.sqrt (m : ℝ) by linarith)
    have hcross : (k : ℝ)*(1/(8*(k : ℝ))) = 1/8 := by field_simp
    have hmlo : (k : ℝ)*((k : ℝ)+1)-1 < (m : ℝ) := by
      nlinarith [sq_nonneg (1/(8*(k : ℝ)))]
    have hmhi : (m : ℝ) < (k : ℝ)*((k : ℝ)+1)+1 := by nlinarith
    have hml : ((k*(k+1) : ℕ) : ℝ) < (m : ℝ)+1 := by push_cast; linarith
    have hmh : (m : ℝ) < ((k*(k+1)+1 : ℕ) : ℝ) := by push_cast; linarith
    have hml' : k*(k+1) < m+1 := by exact_mod_cast hml
    have hmh' : m < k*(k+1)+1 := by exact_mod_cast hmh
    omega

/-- Logarithms preserve the exact shrinking target, not just an asymptotic. -/
theorem log_sqrt_squeeze_iff {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    m = k*(k+1) ↔
      Real.log ((k : ℝ)+1/2-1/(8*(k : ℝ))) < Real.log (m : ℝ)/2 ∧
        Real.log (m : ℝ)/2 < Real.log ((k : ℝ)+1/2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : 1/(8*(k : ℝ)) ≤ 1/8 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<8)).2
    linarith
  have hl : 0 < (k : ℝ)+1/2-1/(8*(k : ℝ)) := by linarith
  have hu : 0 < (k : ℝ)+1/2 := by positivity
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [← Real.log_sqrt (show 0 ≤ (m : ℝ) by positivity),
    Real.log_lt_log_iff hl hs, Real.log_lt_log_iff hs hu]
  exact sqrt_squeeze_iff hk

/-- Width between log of the two means, exactly. -/
theorem log_mean_gap_exact {k : ℕ} (hk : 0 < k) :
    Real.log (arithmeticMean k) - Real.log (geometricMean k) =
      (1/2) * Real.log (1+1/(4*((k : ℝ)*((k : ℝ)+1)))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ha : 0 < arithmeticMean k := by unfold arithmeticMean; positivity
  have hg : 0 < geometricMean k := by
    exact lt_trans hk' (geometric_gt_k hk)
  have hsq : geometricMean k ^ 2 = (k : ℝ)*((k : ℝ)+1) :=
    Real.sq_sqrt (by positivity)
  have hratio : (arithmeticMean k / geometricMean k)^2 =
      1+1/(4*((k : ℝ)*((k : ℝ)+1))) := by
    rw [div_pow, hsq]
    unfold arithmeticMean
    field_simp
    <;> ring
  rw [← hratio, Real.log_pow, Real.log_div ha.ne' hg.ne']
  ring

theorem log_mean_gap_bound {k : ℕ} (hk : 0 < k) :
    0 < Real.log (arithmeticMean k) - Real.log (geometricMean k) ∧
    Real.log (arithmeticMean k) - Real.log (geometricMean k) <
      1/(8*((k : ℝ)*((k : ℝ)+1))) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hg := lt_trans hk' (geometric_gt_k hk)
  refine ⟨sub_pos.mpr (Real.log_lt_log hg (geometric_lt_arithmetic k)), ?_⟩
  rw [log_mean_gap_exact hk]
  have ht : 0 < 1/(4*((k : ℝ)*((k : ℝ)+1))) := by positivity
  have h := Real.log_lt_sub_one_of_pos
    (show 0 < 1+1/(4*((k : ℝ)*((k : ℝ)+1))) by positivity)
    (show 1+1/(4*((k : ℝ)*((k : ℝ)+1))) ≠ 1 by linarith)
  have he : 1/(8*((k : ℝ)*((k : ℝ)+1))) =
      (1/2)*(1/(4*((k : ℝ)*((k : ℝ)+1)))) := by
    field_simp <;> ring
  rw [he]
  linarith

/-- If a primorial (or any positive divisor) divides the pair product,
the log squeeze is narrower than the reciprocal of eight times it. -/
theorem log_mean_gap_divisor_bound {k P : ℕ} (hk : 0 < k)
    (hP : 0 < P) (hd : P ∣ k*(k+1)) :
    Real.log (arithmeticMean k) - Real.log (geometricMean k) <
      1/(8*(P : ℝ)) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hle : (P : ℝ) ≤ (k : ℝ)*((k : ℝ)+1) := by
    exact_mod_cast Nat.le_of_dvd (show 0 < k*(k+1) by positivity) hd
  apply lt_of_lt_of_le (log_mean_gap_bound hk).2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith

/-- Finite exponent products become linear logarithmic forms. -/
theorem log_exponent_product {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (e : ι → ℕ) (hp : ∀ i ∈ s, 0 < p i) :
    Real.log (∏ i ∈ s, (p i : ℝ) ^ e i) =
      ∑ i ∈ s, (e i : ℝ) * Real.log (p i : ℝ) := by
  rw [Real.log_prod (fun i hi => pow_ne_zero _ (by exact_mod_cast (hp i hi).ne'))]
  exact Finset.sum_congr rfl (fun i _ => Real.log_pow _ _)

/-- Exact positive exponent-lattice target. No prime assumption is needed
for this arithmetic equivalence; the prime-complete specialization uses
the first r primes and strictly positive exponents. -/
theorem exponent_lattice_squeeze_iff {ι : Type*} (s : Finset ι)
    (p e : ι → ℕ) (hp : ∀ i ∈ s, 0 < p i) {k : ℕ} (hk : 0 < k) :
    (∏ i ∈ s, p i ^ e i) = k*(k+1) ↔
      Real.log ((k : ℝ)+1/2-1/(8*(k : ℝ))) <
        (∑ i ∈ s, (e i : ℝ)*Real.log (p i : ℝ))/2 ∧
      (∑ i ∈ s, (e i : ℝ)*Real.log (p i : ℝ))/2 <
        Real.log ((k : ℝ)+1/2) := by
  have hm : 0 < ∏ i ∈ s, p i ^ e i :=
    Finset.prod_pos (fun i hi => pow_pos (hp i hi) _)
  rw [log_sqrt_squeeze_iff hm hk]
  push_cast
  rw [log_exponent_product s p e hp]

/-- Upper log bound sharper than log x < x-1. -/
theorem log_lt_half_sub_inv {x : ℝ} (hx : 1 < x) :
    Real.log x < (x-x⁻¹)/2 := by
  let f : ℝ → ℝ := fun t => (t-t⁻¹)/2 - Real.log t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((1- -(t^2)⁻¹)/2-t⁻¹) t := by
    exact (((hasDerivAt_id t).sub (hasDerivAt_inv ht.ne')).div_const 2).sub
      (Real.hasDerivAt_log ht.ne')
  have hmono : StrictMonoOn f (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro t ht
      exact (hd t (by have : 1 ≤ t := ht; linarith)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : 1 < t := ht
      have ht0 : 0 < t := by linarith
      rw [(hd t ht0).deriv]
      have he : (1- -(t^2)⁻¹)/2-t⁻¹ = (t-1)^2/(2*t^2) := by
        field_simp
        <;> ring
      rw [he]
      exact div_pos (pow_pos (sub_pos.mpr ht') 2) (by positivity)
  have h := hmono (show (1:ℝ) ∈ Set.Ici 1 by simp)
    (show x ∈ Set.Ici 1 from hx.le) hx
  have hf : f 1 = 0 := by norm_num [f]
  rw [hf] at h
  dsimp [f] at h
  linarith

/-- Normalized imbalance with the factors ordered. -/
noncomputable def normalizedGap (a b : ℝ) : ℝ :=
  Real.sqrt (a*b) * Real.log (b/a)

theorem normalizedGap_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    normalizedGap a b < b-a := by
  have hb : 0 < b := lt_trans ha hab
  let s := Real.sqrt (a*b)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2 = a*b := Real.sq_sqrt (by positivity)
  let x := b/s
  have hsb : s < b := by
    by_contra hn
    have hmul := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hn))
      (show 0 ≤ s+b by positivity)
    have hdiff := mul_pos hb (sub_pos.mpr hab)
    nlinarith
  have hx : 1 < x := by
    dsimp [x]
    exact (lt_div_iff₀ hs).2 (by simpa using hsb)
  have hxpos : 0 < x := by linarith
  have hratio : x^2 = b/a := by
    dsimp [x]
    rw [div_pow, hsq]
    field_simp
  have hlog : Real.log (b/a) = 2*Real.log x := by
    rw [← hratio, Real.log_pow]
    norm_num
  have hprod : s*(x-x⁻¹) = b-a := by
    have hxi : x⁻¹ = s/b := by dsimp [x]; rw [inv_div]
    rw [hxi]
    dsimp [x]
    calc
      s*(b/s-s/b) = b-s^2/b := by field_simp <;> ring
      _ = b-a := by rw [hsq]; field_simp
  have h := mul_lt_mul_of_pos_left (log_lt_half_sub_inv hx) (show 0 < 2*s by positivity)
  change s * Real.log (b/a) < b-a
  rw [hlog, ← hprod]
  linarith

/-- A rigorous lower bound sufficient for separating integer gaps. -/
theorem normalizedGap_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    2*Real.sqrt (a*b)*(b-a)/(a+b) ≤ normalizedGap a b := by
  have hb : 0 < b := lt_trans ha hab
  have hd : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have h := Real.le_log_one_add_of_nonneg
    (show 0 ≤ (b-a)/a by positivity)
  have he : 1+(b-a)/a = b/a := by field_simp; ring
  have he' : 2*((b-a)/a)/((b-a)/a+2) = 2*(b-a)/(a+b) := by
    have ht : 0 < (b-a)/a+2 := by positivity
    field_simp
    <;> ring
  rw [he, he'] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (a*b))
  unfold normalizedGap
  calc
    2*Real.sqrt (a*b)*(b-a)/(a+b) =
        Real.sqrt (a*b)*(2*(b-a)/(a+b)) := by ring
    _ ≤ Real.sqrt (a*b)*Real.log (b/a) := hm

/-- If the two positive integers differ by at least two, normalized
logarithmic imbalance is at least sqrt 3. -/
theorem normalizedGap_ge_sqrt_three {a b : ℕ} (ha : 0 < a)
    (hab : a+2 ≤ b) :
    Real.sqrt 3 ≤ normalizedGap (a : ℝ) (b : ℝ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℝ)+2 ≤ b := by exact_mod_cast hab
  have hap : 0 < (a : ℝ) := by linarith
  have hbp : 0 < (b : ℝ) := by linarith
  let s := Real.sqrt ((a : ℝ)*(b : ℝ))
  let d := (b : ℝ)-(a : ℝ)
  let t := Real.sqrt 3
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hsq : s^2 = (a : ℝ)*(b : ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htq : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : 2 ≤ d := by dsimp [d]; linarith
  have hs3 : 3 ≤ s^2 := by
    have hh := mul_nonneg (show 0 ≤ (a : ℝ)-1 by linarith)
      (show 0 ≤ (b : ℝ) by linarith)
    nlinarith
  have hd4 : 4 ≤ d^2 := by nlinarith
  have hh := mul_nonneg (show 0 ≤ 4*s^2-3 by linarith)
    (show 0 ≤ d^2-4 by linarith)
  have hsum : ((a : ℝ)+(b : ℝ))^2 = 4*s^2+d^2 := by
    dsimp [d]
    rw [hsq]
    ring
  have hsqle : (t*((a : ℝ)+(b : ℝ)))^2 ≤ (2*s*d)^2 := by
    rw [mul_pow, htq, hsum]
    nlinarith
  have hle : t*((a : ℝ)+(b : ℝ)) ≤ 2*s*d := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn))
      (show 0 < t*((a : ℝ)+(b : ℝ))+2*s*d by positivity)
    nlinarith
  have hdiv : t ≤ 2*s*d/((a : ℝ)+(b : ℝ)) :=
    (le_div_iff₀ (by positivity)).2 hle
  exact hdiv.trans (normalizedGap_lower hap (by linarith))

theorem logarithmic_unit_gap_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    b = a+1 ↔ normalizedGap (a : ℝ) (b : ℝ) < 1 := by
  constructor
  · intro h
    have hu := normalizedGap_upper
      (show 0 < (a : ℝ) by exact_mod_cast ha)
      (show (a : ℝ) < b by exact_mod_cast hab)
    have hb : (b : ℝ) = (a : ℝ)+1 := by exact_mod_cast h
    linarith
  · intro h
    by_contra hn
    have hg := normalizedGap_ge_sqrt_three ha (show a+2 ≤ b by omega)
    have ht := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have ht0 := Real.sqrt_nonneg 3
    have ht1 : 1 < Real.sqrt 3 := by nlinarith
    linarith

/-- Pure logarithmic form of the signed exponent criterion.
The strict orientation is sufficient; reversing signs exchanges factors. -/
theorem log_energy_unit_gap_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    b = a+1 ↔
    (Real.log (a : ℝ)+Real.log (b : ℝ))/2 +
      Real.log (Real.log (b : ℝ)-Real.log (a : ℝ)) < 0 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hb' := lt_trans ha' hab'
  have hl : 0 < Real.log (b : ℝ)-Real.log (a : ℝ) :=
    sub_pos.mpr (Real.log_lt_log ha' hab')
  have hs : 0 < Real.sqrt ((a : ℝ)*(b : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [logarithmic_unit_gap_iff ha hab]
  unfold normalizedGap
  rw [Real.log_div hb'.ne' ha'.ne']
  have he : Real.log (Real.sqrt ((a : ℝ)*(b : ℝ)) *
      (Real.log (b : ℝ)-Real.log (a : ℝ))) =
      (Real.log (a : ℝ)+Real.log (b : ℝ))/2 +
        Real.log (Real.log (b : ℝ)-Real.log (a : ℝ)) := by
    rw [Real.log_mul hs.ne' hl.ne', Real.log_sqrt (by positivity),
      Real.log_mul ha'.ne' hb'.ne']
  rw [← he, ← Real.log_one]
  exact (Real.log_lt_log_iff (mul_pos hs hl) (by norm_num)).symm

#print axioms sqrt_squeeze_iff
#print axioms log_sqrt_squeeze_iff
#print axioms log_mean_gap_divisor_bound
#print axioms logarithmic_unit_gap_iff
#print axioms log_energy_unit_gap_iff

end PrimeComplete.Track2
