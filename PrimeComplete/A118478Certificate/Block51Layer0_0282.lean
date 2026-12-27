import PrimeComplete.A118478Certificate.Block51Chunk2256
import PrimeComplete.A118478Certificate.Block51Chunk2257
import PrimeComplete.A118478Certificate.Block51Chunk2258
import PrimeComplete.A118478Certificate.Block51Chunk2259
import PrimeComplete.A118478Certificate.Block51Chunk2260
import PrimeComplete.A118478Certificate.Block51Chunk2261
import PrimeComplete.A118478Certificate.Block51Chunk2262
import PrimeComplete.A118478Certificate.Block51Chunk2263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0282 : IndexChecks block51Primes (2^183) block51Pre block51Post 4512 4528 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4512 (4512+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2256
  · exact block51_chunk2257
  · exact block51_chunk2258
  · exact block51_chunk2259
  · exact block51_chunk2260
  · exact block51_chunk2261
  · exact block51_chunk2262
  · exact block51_chunk2263

end PrimeComplete.A118478Certificate.ThresholdTree
