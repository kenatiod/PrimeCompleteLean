import PrimeComplete.A118478Certificate.Block51Chunk2464
import PrimeComplete.A118478Certificate.Block51Chunk2465
import PrimeComplete.A118478Certificate.Block51Chunk2466
import PrimeComplete.A118478Certificate.Block51Chunk2467
import PrimeComplete.A118478Certificate.Block51Chunk2468
import PrimeComplete.A118478Certificate.Block51Chunk2469
import PrimeComplete.A118478Certificate.Block51Chunk2470
import PrimeComplete.A118478Certificate.Block51Chunk2471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0308 : IndexChecks block51Primes (2^183) block51Pre block51Post 4928 4944 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4928 (4928+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2464
  · exact block51_chunk2465
  · exact block51_chunk2466
  · exact block51_chunk2467
  · exact block51_chunk2468
  · exact block51_chunk2469
  · exact block51_chunk2470
  · exact block51_chunk2471

end PrimeComplete.A118478Certificate.ThresholdTree
