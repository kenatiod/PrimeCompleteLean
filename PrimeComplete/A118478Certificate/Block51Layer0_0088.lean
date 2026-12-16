import PrimeComplete.A118478Certificate.Block51Chunk0704
import PrimeComplete.A118478Certificate.Block51Chunk0705
import PrimeComplete.A118478Certificate.Block51Chunk0706
import PrimeComplete.A118478Certificate.Block51Chunk0707
import PrimeComplete.A118478Certificate.Block51Chunk0708
import PrimeComplete.A118478Certificate.Block51Chunk0709
import PrimeComplete.A118478Certificate.Block51Chunk0710
import PrimeComplete.A118478Certificate.Block51Chunk0711

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0088 : IndexChecks block51Primes (2^183) block51Pre block51Post 1408 1424 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1408 (1408+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0704
  · exact block51_chunk0705
  · exact block51_chunk0706
  · exact block51_chunk0707
  · exact block51_chunk0708
  · exact block51_chunk0709
  · exact block51_chunk0710
  · exact block51_chunk0711

end PrimeComplete.A118478Certificate.ThresholdTree
