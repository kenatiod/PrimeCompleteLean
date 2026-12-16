import PrimeComplete.A118478Certificate.Block51Chunk2680
import PrimeComplete.A118478Certificate.Block51Chunk2681
import PrimeComplete.A118478Certificate.Block51Chunk2682
import PrimeComplete.A118478Certificate.Block51Chunk2683
import PrimeComplete.A118478Certificate.Block51Chunk2684
import PrimeComplete.A118478Certificate.Block51Chunk2685
import PrimeComplete.A118478Certificate.Block51Chunk2686
import PrimeComplete.A118478Certificate.Block51Chunk2687

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0335 : IndexChecks block51Primes (2^183) block51Pre block51Post 5360 5376 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5360 (5360+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2680
  · exact block51_chunk2681
  · exact block51_chunk2682
  · exact block51_chunk2683
  · exact block51_chunk2684
  · exact block51_chunk2685
  · exact block51_chunk2686
  · exact block51_chunk2687

end PrimeComplete.A118478Certificate.ThresholdTree
