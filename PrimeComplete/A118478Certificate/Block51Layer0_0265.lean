import PrimeComplete.A118478Certificate.Block51Chunk2120
import PrimeComplete.A118478Certificate.Block51Chunk2121
import PrimeComplete.A118478Certificate.Block51Chunk2122
import PrimeComplete.A118478Certificate.Block51Chunk2123
import PrimeComplete.A118478Certificate.Block51Chunk2124
import PrimeComplete.A118478Certificate.Block51Chunk2125
import PrimeComplete.A118478Certificate.Block51Chunk2126
import PrimeComplete.A118478Certificate.Block51Chunk2127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0265 : IndexChecks block51Primes (2^183) block51Pre block51Post 4240 4256 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4240 (4240+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2120
  · exact block51_chunk2121
  · exact block51_chunk2122
  · exact block51_chunk2123
  · exact block51_chunk2124
  · exact block51_chunk2125
  · exact block51_chunk2126
  · exact block51_chunk2127

end PrimeComplete.A118478Certificate.ThresholdTree
