import PrimeComplete.A118478Certificate.Block51Chunk3096
import PrimeComplete.A118478Certificate.Block51Chunk3097
import PrimeComplete.A118478Certificate.Block51Chunk3098
import PrimeComplete.A118478Certificate.Block51Chunk3099
import PrimeComplete.A118478Certificate.Block51Chunk3100
import PrimeComplete.A118478Certificate.Block51Chunk3101
import PrimeComplete.A118478Certificate.Block51Chunk3102
import PrimeComplete.A118478Certificate.Block51Chunk3103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0387 : IndexChecks block51Primes (2^183) block51Pre block51Post 6192 6208 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6192 (6192+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3096
  · exact block51_chunk3097
  · exact block51_chunk3098
  · exact block51_chunk3099
  · exact block51_chunk3100
  · exact block51_chunk3101
  · exact block51_chunk3102
  · exact block51_chunk3103

end PrimeComplete.A118478Certificate.ThresholdTree
