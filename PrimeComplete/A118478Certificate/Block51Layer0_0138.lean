import PrimeComplete.A118478Certificate.Block51Chunk1104
import PrimeComplete.A118478Certificate.Block51Chunk1105
import PrimeComplete.A118478Certificate.Block51Chunk1106
import PrimeComplete.A118478Certificate.Block51Chunk1107
import PrimeComplete.A118478Certificate.Block51Chunk1108
import PrimeComplete.A118478Certificate.Block51Chunk1109
import PrimeComplete.A118478Certificate.Block51Chunk1110
import PrimeComplete.A118478Certificate.Block51Chunk1111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0138 : IndexChecks block51Primes (2^183) block51Pre block51Post 2208 2224 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2208 (2208+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1104
  · exact block51_chunk1105
  · exact block51_chunk1106
  · exact block51_chunk1107
  · exact block51_chunk1108
  · exact block51_chunk1109
  · exact block51_chunk1110
  · exact block51_chunk1111

end PrimeComplete.A118478Certificate.ThresholdTree
