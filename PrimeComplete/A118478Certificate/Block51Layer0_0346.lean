import PrimeComplete.A118478Certificate.Block51Chunk2768
import PrimeComplete.A118478Certificate.Block51Chunk2769
import PrimeComplete.A118478Certificate.Block51Chunk2770
import PrimeComplete.A118478Certificate.Block51Chunk2771
import PrimeComplete.A118478Certificate.Block51Chunk2772
import PrimeComplete.A118478Certificate.Block51Chunk2773
import PrimeComplete.A118478Certificate.Block51Chunk2774
import PrimeComplete.A118478Certificate.Block51Chunk2775

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0346 : IndexChecks block51Primes (2^183) block51Pre block51Post 5536 5552 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5536 (5536+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2768
  · exact block51_chunk2769
  · exact block51_chunk2770
  · exact block51_chunk2771
  · exact block51_chunk2772
  · exact block51_chunk2773
  · exact block51_chunk2774
  · exact block51_chunk2775

end PrimeComplete.A118478Certificate.ThresholdTree
