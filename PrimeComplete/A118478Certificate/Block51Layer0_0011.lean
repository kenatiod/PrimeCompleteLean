import PrimeComplete.A118478Certificate.Block51Chunk0088
import PrimeComplete.A118478Certificate.Block51Chunk0089
import PrimeComplete.A118478Certificate.Block51Chunk0090
import PrimeComplete.A118478Certificate.Block51Chunk0091
import PrimeComplete.A118478Certificate.Block51Chunk0092
import PrimeComplete.A118478Certificate.Block51Chunk0093
import PrimeComplete.A118478Certificate.Block51Chunk0094
import PrimeComplete.A118478Certificate.Block51Chunk0095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0011 : IndexChecks block51Primes (2^183) block51Pre block51Post 176 192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 176 (176+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0088
  · exact block51_chunk0089
  · exact block51_chunk0090
  · exact block51_chunk0091
  · exact block51_chunk0092
  · exact block51_chunk0093
  · exact block51_chunk0094
  · exact block51_chunk0095

end PrimeComplete.A118478Certificate.ThresholdTree
