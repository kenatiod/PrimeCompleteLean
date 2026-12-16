import PrimeComplete.A118478Certificate.Block51Chunk2128
import PrimeComplete.A118478Certificate.Block51Chunk2129
import PrimeComplete.A118478Certificate.Block51Chunk2130
import PrimeComplete.A118478Certificate.Block51Chunk2131
import PrimeComplete.A118478Certificate.Block51Chunk2132
import PrimeComplete.A118478Certificate.Block51Chunk2133
import PrimeComplete.A118478Certificate.Block51Chunk2134
import PrimeComplete.A118478Certificate.Block51Chunk2135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0266 : IndexChecks block51Primes (2^183) block51Pre block51Post 4256 4272 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4256 (4256+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2128
  · exact block51_chunk2129
  · exact block51_chunk2130
  · exact block51_chunk2131
  · exact block51_chunk2132
  · exact block51_chunk2133
  · exact block51_chunk2134
  · exact block51_chunk2135

end PrimeComplete.A118478Certificate.ThresholdTree
