import PrimeComplete.A118478Certificate.Block51Chunk2632
import PrimeComplete.A118478Certificate.Block51Chunk2633
import PrimeComplete.A118478Certificate.Block51Chunk2634
import PrimeComplete.A118478Certificate.Block51Chunk2635
import PrimeComplete.A118478Certificate.Block51Chunk2636
import PrimeComplete.A118478Certificate.Block51Chunk2637
import PrimeComplete.A118478Certificate.Block51Chunk2638
import PrimeComplete.A118478Certificate.Block51Chunk2639

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0329 : IndexChecks block51Primes (2^183) block51Pre block51Post 5264 5280 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5264 (5264+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2632
  · exact block51_chunk2633
  · exact block51_chunk2634
  · exact block51_chunk2635
  · exact block51_chunk2636
  · exact block51_chunk2637
  · exact block51_chunk2638
  · exact block51_chunk2639

end PrimeComplete.A118478Certificate.ThresholdTree
