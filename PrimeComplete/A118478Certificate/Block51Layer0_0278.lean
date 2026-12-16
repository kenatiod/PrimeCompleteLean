import PrimeComplete.A118478Certificate.Block51Chunk2224
import PrimeComplete.A118478Certificate.Block51Chunk2225
import PrimeComplete.A118478Certificate.Block51Chunk2226
import PrimeComplete.A118478Certificate.Block51Chunk2227
import PrimeComplete.A118478Certificate.Block51Chunk2228
import PrimeComplete.A118478Certificate.Block51Chunk2229
import PrimeComplete.A118478Certificate.Block51Chunk2230
import PrimeComplete.A118478Certificate.Block51Chunk2231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0278 : IndexChecks block51Primes (2^183) block51Pre block51Post 4448 4464 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4448 (4448+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2224
  · exact block51_chunk2225
  · exact block51_chunk2226
  · exact block51_chunk2227
  · exact block51_chunk2228
  · exact block51_chunk2229
  · exact block51_chunk2230
  · exact block51_chunk2231

end PrimeComplete.A118478Certificate.ThresholdTree
