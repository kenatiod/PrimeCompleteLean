import PrimeComplete.A118478Certificate.Block35Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
theorem block35_memory05 : IndexChecks block35Primes (2^125) block35Pre block35Post 20 24 := by
  apply indexChecks_of_range (len := 4)
  decide +kernel

#print axioms block35_memory05

end PrimeComplete.A118478Certificate.ThresholdTree
