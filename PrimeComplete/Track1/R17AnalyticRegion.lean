import PrimeComplete.Track1.R17Tail3907

/-! Combined unconditional separation for orders 59 and higher, at the
fixed effective x1z parameter values. Exclusion still requires the
explicit effective x1z hypothesis. -/
namespace PrimeComplete.R17

theorem separation_from_59 {r : ℕ} (hr : 59 ≤ r) :
    (67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) +
      (-27/2 : ℝ) < Real.log (A118478 r : ℝ) := by
  by_cases ht : r < 540
  · apply separation_of_theta
    exact (theta_59_539 (by omega) ht).trans_le
      (Chebyshev.theta_mono (by exact_mod_cast
        orderPrime_le_orderCeiling (r := r) (by omega)))
  · exact separation_from_540 (by omega)

end PrimeComplete.R17
