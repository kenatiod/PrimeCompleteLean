import PrimeComplete.A118478Certificate.Block51Chunk2736
import PrimeComplete.A118478Certificate.Block51Chunk2737
import PrimeComplete.A118478Certificate.Block51Chunk2738
import PrimeComplete.A118478Certificate.Block51Chunk2739
import PrimeComplete.A118478Certificate.Block51Chunk2740
import PrimeComplete.A118478Certificate.Block51Chunk2741
import PrimeComplete.A118478Certificate.Block51Chunk2742
import PrimeComplete.A118478Certificate.Block51Chunk2743

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0342 : IndexChecks block51Primes (2^183) block51Pre block51Post 5472 5488 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5472 (5472+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2736
  · exact block51_chunk2737
  · exact block51_chunk2738
  · exact block51_chunk2739
  · exact block51_chunk2740
  · exact block51_chunk2741
  · exact block51_chunk2742
  · exact block51_chunk2743

end PrimeComplete.A118478Certificate.ThresholdTree
