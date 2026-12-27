import PrimeComplete.A118478Certificate.Block51Chunk2640
import PrimeComplete.A118478Certificate.Block51Chunk2641
import PrimeComplete.A118478Certificate.Block51Chunk2642
import PrimeComplete.A118478Certificate.Block51Chunk2643
import PrimeComplete.A118478Certificate.Block51Chunk2644
import PrimeComplete.A118478Certificate.Block51Chunk2645
import PrimeComplete.A118478Certificate.Block51Chunk2646
import PrimeComplete.A118478Certificate.Block51Chunk2647

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0330 : IndexChecks block51Primes (2^183) block51Pre block51Post 5280 5296 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5280 (5280+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2640
  · exact block51_chunk2641
  · exact block51_chunk2642
  · exact block51_chunk2643
  · exact block51_chunk2644
  · exact block51_chunk2645
  · exact block51_chunk2646
  · exact block51_chunk2647

end PrimeComplete.A118478Certificate.ThresholdTree
