import PrimeComplete.Track1.ChebyshevPrime420
import PrimeComplete.Track1.ChebyshevPrime539
import PrimeComplete.Track1.ChebyshevPrimorial420

/-! Exact finite Chebyshev intervals for the R=17 route.
Use the computable Mathlib cutoff primorial, not the noncomputable
indexed primorial. The endpoint identities are checked separately. -/
namespace PrimeComplete.R17
open ExactThreshold

theorem theta_interval_of_cubeTest {a b pa pb k r : ℕ}
    (ha : a ≤ r) (hb : r ≤ b)
    (hpa : orderPrime a = pa) (hpb : orderPrime b = pb)
    (hcube : CubeTest 67 (-135) pb k)
    (hprod : (2 : ℕ)^(2*k+2) ≤ _root_.primorial pa) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  have hmono := effectiveX1Z_envelope_mono (κ := (3/2 : ℝ))
    (C := (67/20 : ℝ)) (B := (-27/2 : ℝ))
    (by norm_num) (by norm_num) (orderPrime r : ℝ) (orderPrime b : ℝ)
    (by positivity) (by exact_mod_cast orderPrime_mono hb)
  have htop :
      (67/20 : ℝ) * (orderPrime b : ℝ) ^ (1 / (3/2 : ℝ)) +
        (-27/2 : ℝ) < Real.log (((2 : ℕ)^k : ℕ) : ℝ) := by
    convert cubeTest_order_sound hpb hcube using 1 <;> norm_num
  have hlog := Real.log_le_log
    (show 0 < (((2 : ℕ)^(2*k+2) : ℕ) : ℝ) by positivity)
    (show (((2 : ℕ)^(2*k+2) : ℕ) : ℝ) ≤ (_root_.primorial pa : ℝ) by
      exact_mod_cast hprod)
  have htheta : Real.log (_root_.primorial pa : ℝ) ≤
      Chebyshev.theta (orderPrime r : ℝ) := by
    calc
      _ = Chebyshev.theta (pa : ℝ) := by
        rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
      _ ≤ _ := Chebyshev.theta_mono (by rw [← hpa]; exact_mod_cast orderPrime_mono ha)
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_mul] at hlog htop
  linarith

-- The three independent numerical premises are compiled separately.

theorem theta_420_539 {r : ℕ} (ha : 420 ≤ r) (hb : r ≤ 539) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_420 prime_539
    (k := 1176) (by norm_num [CubeTest, delta]) primorial_420_bound

end PrimeComplete.R17
