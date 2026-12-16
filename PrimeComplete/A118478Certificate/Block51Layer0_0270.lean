import PrimeComplete.A118478Certificate.Block51Chunk2160
import PrimeComplete.A118478Certificate.Block51Chunk2161
import PrimeComplete.A118478Certificate.Block51Chunk2162
import PrimeComplete.A118478Certificate.Block51Chunk2163
import PrimeComplete.A118478Certificate.Block51Chunk2164
import PrimeComplete.A118478Certificate.Block51Chunk2165
import PrimeComplete.A118478Certificate.Block51Chunk2166
import PrimeComplete.A118478Certificate.Block51Chunk2167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0270 : IndexChecks block51Primes (2^183) block51Pre block51Post 4320 4336 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4320 (4320+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2160
  · exact block51_chunk2161
  · exact block51_chunk2162
  · exact block51_chunk2163
  · exact block51_chunk2164
  · exact block51_chunk2165
  · exact block51_chunk2166
  · exact block51_chunk2167

end PrimeComplete.A118478Certificate.ThresholdTree
