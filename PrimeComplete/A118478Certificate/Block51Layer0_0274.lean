import PrimeComplete.A118478Certificate.Block51Chunk2192
import PrimeComplete.A118478Certificate.Block51Chunk2193
import PrimeComplete.A118478Certificate.Block51Chunk2194
import PrimeComplete.A118478Certificate.Block51Chunk2195
import PrimeComplete.A118478Certificate.Block51Chunk2196
import PrimeComplete.A118478Certificate.Block51Chunk2197
import PrimeComplete.A118478Certificate.Block51Chunk2198
import PrimeComplete.A118478Certificate.Block51Chunk2199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0274 : IndexChecks block51Primes (2^183) block51Pre block51Post 4384 4400 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4384 (4384+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2192
  · exact block51_chunk2193
  · exact block51_chunk2194
  · exact block51_chunk2195
  · exact block51_chunk2196
  · exact block51_chunk2197
  · exact block51_chunk2198
  · exact block51_chunk2199

end PrimeComplete.A118478Certificate.ThresholdTree
