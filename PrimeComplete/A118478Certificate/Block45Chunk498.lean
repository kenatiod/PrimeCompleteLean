import PrimeComplete.A118478Certificate.Block45Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
theorem block45_chunk498 : IndexChecks block45Primes (2^162) block45Pre block45Post 1992 1996 := by
  apply indexChecks_of_range (len := 4)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
