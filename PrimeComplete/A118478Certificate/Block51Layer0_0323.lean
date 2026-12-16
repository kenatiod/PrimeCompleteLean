import PrimeComplete.A118478Certificate.Block51Chunk2584
import PrimeComplete.A118478Certificate.Block51Chunk2585
import PrimeComplete.A118478Certificate.Block51Chunk2586
import PrimeComplete.A118478Certificate.Block51Chunk2587
import PrimeComplete.A118478Certificate.Block51Chunk2588
import PrimeComplete.A118478Certificate.Block51Chunk2589
import PrimeComplete.A118478Certificate.Block51Chunk2590
import PrimeComplete.A118478Certificate.Block51Chunk2591

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0323 : IndexChecks block51Primes (2^183) block51Pre block51Post 5168 5184 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5168 (5168+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2584
  · exact block51_chunk2585
  · exact block51_chunk2586
  · exact block51_chunk2587
  · exact block51_chunk2588
  · exact block51_chunk2589
  · exact block51_chunk2590
  · exact block51_chunk2591

end PrimeComplete.A118478Certificate.ThresholdTree
