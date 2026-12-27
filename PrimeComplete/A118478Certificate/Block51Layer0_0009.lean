import PrimeComplete.A118478Certificate.Block51Chunk0072
import PrimeComplete.A118478Certificate.Block51Chunk0073
import PrimeComplete.A118478Certificate.Block51Chunk0074
import PrimeComplete.A118478Certificate.Block51Chunk0075
import PrimeComplete.A118478Certificate.Block51Chunk0076
import PrimeComplete.A118478Certificate.Block51Chunk0077
import PrimeComplete.A118478Certificate.Block51Chunk0078
import PrimeComplete.A118478Certificate.Block51Chunk0079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0009 : IndexChecks block51Primes (2^183) block51Pre block51Post 144 160 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 144 (144+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0072
  · exact block51_chunk0073
  · exact block51_chunk0074
  · exact block51_chunk0075
  · exact block51_chunk0076
  · exact block51_chunk0077
  · exact block51_chunk0078
  · exact block51_chunk0079

end PrimeComplete.A118478Certificate.ThresholdTree
