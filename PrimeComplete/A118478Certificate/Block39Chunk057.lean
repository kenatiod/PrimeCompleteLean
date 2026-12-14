import PrimeComplete.A118478Certificate.Block39Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 160000000 in
theorem block39_chunk057 : IndexChecks block39Primes (2^142) block39Pre block39Post 228 232 := by
  apply indexChecks_of_range (len := 4)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
