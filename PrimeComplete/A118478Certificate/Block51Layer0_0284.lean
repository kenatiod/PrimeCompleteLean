import PrimeComplete.A118478Certificate.Block51Chunk2272
import PrimeComplete.A118478Certificate.Block51Chunk2273
import PrimeComplete.A118478Certificate.Block51Chunk2274
import PrimeComplete.A118478Certificate.Block51Chunk2275
import PrimeComplete.A118478Certificate.Block51Chunk2276
import PrimeComplete.A118478Certificate.Block51Chunk2277
import PrimeComplete.A118478Certificate.Block51Chunk2278
import PrimeComplete.A118478Certificate.Block51Chunk2279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0284 : IndexChecks block51Primes (2^183) block51Pre block51Post 4544 4560 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4544 (4544+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2272
  · exact block51_chunk2273
  · exact block51_chunk2274
  · exact block51_chunk2275
  · exact block51_chunk2276
  · exact block51_chunk2277
  · exact block51_chunk2278
  · exact block51_chunk2279

end PrimeComplete.A118478Certificate.ThresholdTree
