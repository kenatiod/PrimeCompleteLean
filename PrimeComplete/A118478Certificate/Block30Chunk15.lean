import PrimeComplete.A118478Certificate.Block30Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem block30_chunk15 : IndexChecks block30Primes (2^111) block30Pre block30Post 30 32 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
