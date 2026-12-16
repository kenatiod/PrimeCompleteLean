import PrimeComplete.Track1.ExactThreshold

/-! Isolated numerical premise for the largest Chebyshev interval. -/
namespace PrimeComplete.R17
open ExactThreshold

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
theorem primorial_420_bound : (2 : ℕ)^2354 ≤ _root_.primorial 2903 := by
  decide +kernel

end PrimeComplete.R17
