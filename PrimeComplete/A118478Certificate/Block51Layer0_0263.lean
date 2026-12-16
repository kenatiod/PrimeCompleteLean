import PrimeComplete.A118478Certificate.Block51Chunk2104
import PrimeComplete.A118478Certificate.Block51Chunk2105
import PrimeComplete.A118478Certificate.Block51Chunk2106
import PrimeComplete.A118478Certificate.Block51Chunk2107
import PrimeComplete.A118478Certificate.Block51Chunk2108
import PrimeComplete.A118478Certificate.Block51Chunk2109
import PrimeComplete.A118478Certificate.Block51Chunk2110
import PrimeComplete.A118478Certificate.Block51Chunk2111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0263 : IndexChecks block51Primes (2^183) block51Pre block51Post 4208 4224 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4208 (4208+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2104
  · exact block51_chunk2105
  · exact block51_chunk2106
  · exact block51_chunk2107
  · exact block51_chunk2108
  · exact block51_chunk2109
  · exact block51_chunk2110
  · exact block51_chunk2111

end PrimeComplete.A118478Certificate.ThresholdTree
