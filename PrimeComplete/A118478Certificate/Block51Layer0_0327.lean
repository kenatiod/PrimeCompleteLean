import PrimeComplete.A118478Certificate.Block51Chunk2616
import PrimeComplete.A118478Certificate.Block51Chunk2617
import PrimeComplete.A118478Certificate.Block51Chunk2618
import PrimeComplete.A118478Certificate.Block51Chunk2619
import PrimeComplete.A118478Certificate.Block51Chunk2620
import PrimeComplete.A118478Certificate.Block51Chunk2621
import PrimeComplete.A118478Certificate.Block51Chunk2622
import PrimeComplete.A118478Certificate.Block51Chunk2623

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0327 : IndexChecks block51Primes (2^183) block51Pre block51Post 5232 5248 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5232 (5232+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2616
  · exact block51_chunk2617
  · exact block51_chunk2618
  · exact block51_chunk2619
  · exact block51_chunk2620
  · exact block51_chunk2621
  · exact block51_chunk2622
  · exact block51_chunk2623

end PrimeComplete.A118478Certificate.ThresholdTree
