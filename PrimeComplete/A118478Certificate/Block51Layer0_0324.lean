import PrimeComplete.A118478Certificate.Block51Chunk2592
import PrimeComplete.A118478Certificate.Block51Chunk2593
import PrimeComplete.A118478Certificate.Block51Chunk2594
import PrimeComplete.A118478Certificate.Block51Chunk2595
import PrimeComplete.A118478Certificate.Block51Chunk2596
import PrimeComplete.A118478Certificate.Block51Chunk2597
import PrimeComplete.A118478Certificate.Block51Chunk2598
import PrimeComplete.A118478Certificate.Block51Chunk2599

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0324 : IndexChecks block51Primes (2^183) block51Pre block51Post 5184 5200 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5184 (5184+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2592
  · exact block51_chunk2593
  · exact block51_chunk2594
  · exact block51_chunk2595
  · exact block51_chunk2596
  · exact block51_chunk2597
  · exact block51_chunk2598
  · exact block51_chunk2599

end PrimeComplete.A118478Certificate.ThresholdTree
