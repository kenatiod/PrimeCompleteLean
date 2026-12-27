import PrimeComplete.A118478Certificate.Block51Chunk2624
import PrimeComplete.A118478Certificate.Block51Chunk2625
import PrimeComplete.A118478Certificate.Block51Chunk2626
import PrimeComplete.A118478Certificate.Block51Chunk2627
import PrimeComplete.A118478Certificate.Block51Chunk2628
import PrimeComplete.A118478Certificate.Block51Chunk2629
import PrimeComplete.A118478Certificate.Block51Chunk2630
import PrimeComplete.A118478Certificate.Block51Chunk2631

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0328 : IndexChecks block51Primes (2^183) block51Pre block51Post 5248 5264 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5248 (5248+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2624
  · exact block51_chunk2625
  · exact block51_chunk2626
  · exact block51_chunk2627
  · exact block51_chunk2628
  · exact block51_chunk2629
  · exact block51_chunk2630
  · exact block51_chunk2631

end PrimeComplete.A118478Certificate.ThresholdTree
