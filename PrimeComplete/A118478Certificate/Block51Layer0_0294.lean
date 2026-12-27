import PrimeComplete.A118478Certificate.Block51Chunk2352
import PrimeComplete.A118478Certificate.Block51Chunk2353
import PrimeComplete.A118478Certificate.Block51Chunk2354
import PrimeComplete.A118478Certificate.Block51Chunk2355
import PrimeComplete.A118478Certificate.Block51Chunk2356
import PrimeComplete.A118478Certificate.Block51Chunk2357
import PrimeComplete.A118478Certificate.Block51Chunk2358
import PrimeComplete.A118478Certificate.Block51Chunk2359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0294 : IndexChecks block51Primes (2^183) block51Pre block51Post 4704 4720 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4704 (4704+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2352
  · exact block51_chunk2353
  · exact block51_chunk2354
  · exact block51_chunk2355
  · exact block51_chunk2356
  · exact block51_chunk2357
  · exact block51_chunk2358
  · exact block51_chunk2359

end PrimeComplete.A118478Certificate.ThresholdTree
