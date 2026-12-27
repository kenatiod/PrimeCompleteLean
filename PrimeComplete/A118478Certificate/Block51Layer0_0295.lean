import PrimeComplete.A118478Certificate.Block51Chunk2360
import PrimeComplete.A118478Certificate.Block51Chunk2361
import PrimeComplete.A118478Certificate.Block51Chunk2362
import PrimeComplete.A118478Certificate.Block51Chunk2363
import PrimeComplete.A118478Certificate.Block51Chunk2364
import PrimeComplete.A118478Certificate.Block51Chunk2365
import PrimeComplete.A118478Certificate.Block51Chunk2366
import PrimeComplete.A118478Certificate.Block51Chunk2367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0295 : IndexChecks block51Primes (2^183) block51Pre block51Post 4720 4736 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4720 (4720+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2360
  · exact block51_chunk2361
  · exact block51_chunk2362
  · exact block51_chunk2363
  · exact block51_chunk2364
  · exact block51_chunk2365
  · exact block51_chunk2366
  · exact block51_chunk2367

end PrimeComplete.A118478Certificate.ThresholdTree
