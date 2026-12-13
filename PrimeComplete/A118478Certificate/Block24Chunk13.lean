import PrimeComplete.A118478Certificate.Block24Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem block24_chunk13 : IndexChecks block24Primes (2^86) block24Pre block24Post 26 28 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
