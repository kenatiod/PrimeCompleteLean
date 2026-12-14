import PrimeComplete.A118478Certificate.Block30Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 80000000 in
theorem benchmark30_8192 : IndexChecks block30Primes (2^111) block30Pre block30Post 0 2 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

#print axioms benchmark30_8192

end PrimeComplete.A118478Certificate.ThresholdTree
