import PrimeComplete.A118478Certificate.Block24Data

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block24ReorderedPrimes : List ℕ := [23,19,17,13,11,7,5,3,2,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem benchmark24_reordered : IndexChecks block24ReorderedPrimes (2^86) block24Pre block24Post 0 2 := by
  apply indexChecks_of_range (len := 2)
  decide +kernel

#print axioms benchmark24_reordered

end PrimeComplete.A118478Certificate.ThresholdTree
