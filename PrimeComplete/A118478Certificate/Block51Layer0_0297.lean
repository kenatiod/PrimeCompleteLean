import PrimeComplete.A118478Certificate.Block51Chunk2376
import PrimeComplete.A118478Certificate.Block51Chunk2377
import PrimeComplete.A118478Certificate.Block51Chunk2378
import PrimeComplete.A118478Certificate.Block51Chunk2379
import PrimeComplete.A118478Certificate.Block51Chunk2380
import PrimeComplete.A118478Certificate.Block51Chunk2381
import PrimeComplete.A118478Certificate.Block51Chunk2382
import PrimeComplete.A118478Certificate.Block51Chunk2383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0297 : IndexChecks block51Primes (2^183) block51Pre block51Post 4752 4768 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4752 (4752+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2376
  · exact block51_chunk2377
  · exact block51_chunk2378
  · exact block51_chunk2379
  · exact block51_chunk2380
  · exact block51_chunk2381
  · exact block51_chunk2382
  · exact block51_chunk2383

end PrimeComplete.A118478Certificate.ThresholdTree
