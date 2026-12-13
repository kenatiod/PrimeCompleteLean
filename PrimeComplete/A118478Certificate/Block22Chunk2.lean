import PrimeComplete.A118478Certificate.Block22Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem block22_chunk2 : IndexChecks block22Primes (2^73) block22Pre block22Post 2 3 := by
  apply indexChecks_singleton
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
