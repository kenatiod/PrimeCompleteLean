import PrimeComplete.A118478Certificate.Block51Chunk2560
import PrimeComplete.A118478Certificate.Block51Chunk2561
import PrimeComplete.A118478Certificate.Block51Chunk2562
import PrimeComplete.A118478Certificate.Block51Chunk2563
import PrimeComplete.A118478Certificate.Block51Chunk2564
import PrimeComplete.A118478Certificate.Block51Chunk2565
import PrimeComplete.A118478Certificate.Block51Chunk2566
import PrimeComplete.A118478Certificate.Block51Chunk2567

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0320 : IndexChecks block51Primes (2^183) block51Pre block51Post 5120 5136 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5120 (5120+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2560
  · exact block51_chunk2561
  · exact block51_chunk2562
  · exact block51_chunk2563
  · exact block51_chunk2564
  · exact block51_chunk2565
  · exact block51_chunk2566
  · exact block51_chunk2567

end PrimeComplete.A118478Certificate.ThresholdTree
