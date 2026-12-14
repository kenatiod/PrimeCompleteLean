import PrimeComplete.A118478Certificate.Block30Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem benchmark30_4096 : IndexChecks block30Primes (2^111) block30Pre block30Post 0 1 := by
  apply indexChecks_of_range (len := 1)
  decide +kernel

#print axioms benchmark30_4096

end PrimeComplete.A118478Certificate.ThresholdTree
