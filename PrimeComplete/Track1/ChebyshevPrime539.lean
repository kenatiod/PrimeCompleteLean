import PrimeComplete.Track1.ExactThreshold

/-! Isolated numerical premise for the largest Chebyshev interval. -/
namespace PrimeComplete.R17
open ExactThreshold

set_option maxRecDepth 32768 in
set_option maxHeartbeats 160000000 in
theorem prime_539 : orderPrime 539 = 3889 :=
  orderPrime_eq_of_count (by decide) (by norm_num) (by decide +kernel)

end PrimeComplete.R17
