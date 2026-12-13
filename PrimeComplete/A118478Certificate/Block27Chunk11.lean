import PrimeComplete.A118478Certificate.Block27Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem block27_chunk11 : IndexChecks block27Primes (2^91) block27Pre block27Post 22 24 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
