import PrimeComplete.A118478Certificate.Block51Chunk2656
import PrimeComplete.A118478Certificate.Block51Chunk2657
import PrimeComplete.A118478Certificate.Block51Chunk2658
import PrimeComplete.A118478Certificate.Block51Chunk2659
import PrimeComplete.A118478Certificate.Block51Chunk2660
import PrimeComplete.A118478Certificate.Block51Chunk2661
import PrimeComplete.A118478Certificate.Block51Chunk2662
import PrimeComplete.A118478Certificate.Block51Chunk2663

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0332 : IndexChecks block51Primes (2^183) block51Pre block51Post 5312 5328 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5312 (5312+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2656
  · exact block51_chunk2657
  · exact block51_chunk2658
  · exact block51_chunk2659
  · exact block51_chunk2660
  · exact block51_chunk2661
  · exact block51_chunk2662
  · exact block51_chunk2663

end PrimeComplete.A118478Certificate.ThresholdTree
