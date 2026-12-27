import PrimeComplete.A118478Certificate.Block51Chunk2184
import PrimeComplete.A118478Certificate.Block51Chunk2185
import PrimeComplete.A118478Certificate.Block51Chunk2186
import PrimeComplete.A118478Certificate.Block51Chunk2187
import PrimeComplete.A118478Certificate.Block51Chunk2188
import PrimeComplete.A118478Certificate.Block51Chunk2189
import PrimeComplete.A118478Certificate.Block51Chunk2190
import PrimeComplete.A118478Certificate.Block51Chunk2191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0273 : IndexChecks block51Primes (2^183) block51Pre block51Post 4368 4384 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4368 (4368+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2184
  · exact block51_chunk2185
  · exact block51_chunk2186
  · exact block51_chunk2187
  · exact block51_chunk2188
  · exact block51_chunk2189
  · exact block51_chunk2190
  · exact block51_chunk2191

end PrimeComplete.A118478Certificate.ThresholdTree
