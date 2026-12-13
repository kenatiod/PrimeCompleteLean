import PrimeComplete.A118478Certificate.Block24Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem benchmark24_original : IndexChecks block24Primes (2^86) block24Pre block24Post 0 2 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

#print axioms benchmark24_original

end PrimeComplete.A118478Certificate.ThresholdTree
