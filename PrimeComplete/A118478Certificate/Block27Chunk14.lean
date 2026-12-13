import PrimeComplete.A118478Certificate.Block27Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem block27_chunk14 : IndexChecks block27Primes (2^91) block27Pre block27Post 28 30 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
