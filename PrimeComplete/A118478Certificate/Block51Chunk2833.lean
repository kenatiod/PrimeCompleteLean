import PrimeComplete.A118478Certificate.Block51Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
theorem block51_chunk2833 : IndexChecks block51Primes (2^183) block51Pre block51Post 5666 5668 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
