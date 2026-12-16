import PrimeComplete.A118478Certificate.Block51Chunk3104
import PrimeComplete.A118478Certificate.Block51Chunk3105
import PrimeComplete.A118478Certificate.Block51Chunk3106
import PrimeComplete.A118478Certificate.Block51Chunk3107
import PrimeComplete.A118478Certificate.Block51Chunk3108
import PrimeComplete.A118478Certificate.Block51Chunk3109
import PrimeComplete.A118478Certificate.Block51Chunk3110
import PrimeComplete.A118478Certificate.Block51Chunk3111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0388 : IndexChecks block51Primes (2^183) block51Pre block51Post 6208 6224 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6208 (6208+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3104
  · exact block51_chunk3105
  · exact block51_chunk3106
  · exact block51_chunk3107
  · exact block51_chunk3108
  · exact block51_chunk3109
  · exact block51_chunk3110
  · exact block51_chunk3111

end PrimeComplete.A118478Certificate.ThresholdTree
