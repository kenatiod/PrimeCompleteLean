import PrimeComplete.A118478Certificate.Block51Chunk0104
import PrimeComplete.A118478Certificate.Block51Chunk0105
import PrimeComplete.A118478Certificate.Block51Chunk0106
import PrimeComplete.A118478Certificate.Block51Chunk0107
import PrimeComplete.A118478Certificate.Block51Chunk0108
import PrimeComplete.A118478Certificate.Block51Chunk0109
import PrimeComplete.A118478Certificate.Block51Chunk0110
import PrimeComplete.A118478Certificate.Block51Chunk0111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0013 : IndexChecks block51Primes (2^183) block51Pre block51Post 208 224 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 208 (208+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0104
  · exact block51_chunk0105
  · exact block51_chunk0106
  · exact block51_chunk0107
  · exact block51_chunk0108
  · exact block51_chunk0109
  · exact block51_chunk0110
  · exact block51_chunk0111

end PrimeComplete.A118478Certificate.ThresholdTree
