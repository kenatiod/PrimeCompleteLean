import PrimeComplete.A118478Certificate.Block22Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem block22_unpartitioned : (2 : ℕ)^73 < A118478 22 := by
  apply exclusion_of_check block22_support (ss := block22Steps)
  · decide +kernel
  · decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
