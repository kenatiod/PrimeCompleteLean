import PrimeComplete.A118478Certificate.Block51Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
theorem block51_pilot2048 :
    IndexChecks block51Primes (2^183) block51Pre block51Post 2048 2052 := by
  apply indexChecks_of_range (len := 4)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
