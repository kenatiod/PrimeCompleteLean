import PrimeComplete.A118478Certificate.Block30Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem block30_chunk21 : IndexChecks block30Primes (2^111) block30Pre block30Post 42 44 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
