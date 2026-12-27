import PrimeComplete.A118478Certificate.Block51Chunk2176
import PrimeComplete.A118478Certificate.Block51Chunk2177
import PrimeComplete.A118478Certificate.Block51Chunk2178
import PrimeComplete.A118478Certificate.Block51Chunk2179
import PrimeComplete.A118478Certificate.Block51Chunk2180
import PrimeComplete.A118478Certificate.Block51Chunk2181
import PrimeComplete.A118478Certificate.Block51Chunk2182
import PrimeComplete.A118478Certificate.Block51Chunk2183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0272 : IndexChecks block51Primes (2^183) block51Pre block51Post 4352 4368 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4352 (4352+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2176
  · exact block51_chunk2177
  · exact block51_chunk2178
  · exact block51_chunk2179
  · exact block51_chunk2180
  · exact block51_chunk2181
  · exact block51_chunk2182
  · exact block51_chunk2183

end PrimeComplete.A118478Certificate.ThresholdTree
