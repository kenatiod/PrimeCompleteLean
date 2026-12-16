import PrimeComplete.Track1.ChebyshevEndpoints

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

theorem theta_59_59 {r : ℕ} (ha : 59 ≤ r) (hb : r ≤ 59) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_59 prime_59
    (k := 186) (by norm_num [CubeTest, delta]) primorial_59_bound

theorem theta_60_61 {r : ℕ} (ha : 60 ≤ r) (hb : r ≤ 61) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_60 prime_61
    (k := 189) (by norm_num [CubeTest, delta]) primorial_60_bound

theorem theta_62_62 {r : ℕ} (ha : 62 ≤ r) (hb : r ≤ 62) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_62 prime_62
    (k := 194) (by norm_num [CubeTest, delta]) primorial_62_bound

theorem theta_63_63 {r : ℕ} (ha : 63 ≤ r) (hb : r ≤ 63) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_63 prime_63
    (k := 201) (by norm_num [CubeTest, delta]) primorial_63_bound

theorem theta_64_66 {r : ℕ} (ha : 64 ≤ r) (hb : r ≤ 66) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_64 prime_66
    (k := 206) (by norm_num [CubeTest, delta]) primorial_64_bound

theorem theta_67_68 {r : ℕ} (ha : 67 ≤ r) (hb : r ≤ 68) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_67 prime_68
    (k := 215) (by norm_num [CubeTest, delta]) primorial_67_bound

theorem theta_69_72 {r : ℕ} (ha : 69 ≤ r) (hb : r ≤ 72) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_69 prime_72
    (k := 225) (by norm_num [CubeTest, delta]) primorial_69_bound

theorem theta_73_79 {r : ℕ} (ha : 73 ≤ r) (hb : r ≤ 79) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_73 prime_79
    (k := 244) (by norm_num [CubeTest, delta]) primorial_73_bound

theorem theta_80_91 {r : ℕ} (ha : 80 ≤ r) (hb : r ≤ 91) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_80 prime_91
    (k := 272) (by norm_num [CubeTest, delta]) primorial_80_bound

theorem theta_92_110 {r : ℕ} (ha : 92 ≤ r) (hb : r ≤ 110) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_92 prime_110
    (k := 325) (by norm_num [CubeTest, delta]) primorial_92_bound

theorem theta_111_146 {r : ℕ} (ha : 111 ≤ r) (hb : r ≤ 146) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_111 prime_146
    (k := 411) (by norm_num [CubeTest, delta]) primorial_111_bound

theorem theta_147_221 {r : ℕ} (ha : 147 ≤ r) (hb : r ≤ 221) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_147 prime_221
    (k := 580) (by norm_num [CubeTest, delta]) primorial_147_bound

theorem theta_222_419 {r : ℕ} (ha : 222 ≤ r) (hb : r ≤ 419) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_222 prime_419
    (k := 963) (by norm_num [CubeTest, delta]) primorial_222_bound

theorem theta_420_539 {r : ℕ} (ha : 420 ≤ r) (hb : r ≤ 539) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  exact theta_interval_of_cubeTest ha hb prime_420 prime_539
    (k := 1176) (by norm_num [CubeTest, delta]) primorial_420_bound

/-- Exact finite-region premise, with no x1z assumption. -/
theorem theta_59_539 {r : ℕ} (hr : 58 < r) (ht : r < 540) :
    2 * ((67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) + Real.log 2) < Chebyshev.theta (orderPrime r : ℝ) := by
  by_cases h59 : r ≤ 59
  · exact theta_59_59 (by omega) h59
  by_cases h61 : r ≤ 61
  · exact theta_60_61 (by omega) h61
  by_cases h62 : r ≤ 62
  · exact theta_62_62 (by omega) h62
  by_cases h63 : r ≤ 63
  · exact theta_63_63 (by omega) h63
  by_cases h66 : r ≤ 66
  · exact theta_64_66 (by omega) h66
  by_cases h68 : r ≤ 68
  · exact theta_67_68 (by omega) h68
  by_cases h72 : r ≤ 72
  · exact theta_69_72 (by omega) h72
  by_cases h79 : r ≤ 79
  · exact theta_73_79 (by omega) h79
  by_cases h91 : r ≤ 91
  · exact theta_80_91 (by omega) h91
  by_cases h110 : r ≤ 110
  · exact theta_92_110 (by omega) h110
  by_cases h146 : r ≤ 146
  · exact theta_111_146 (by omega) h146
  by_cases h221 : r ≤ 221
  · exact theta_147_221 (by omega) h221
  by_cases h419 : r ≤ 419
  · exact theta_222_419 (by omega) h419
  exact theta_420_539 (by omega) (by omega)

end PrimeComplete.R17
