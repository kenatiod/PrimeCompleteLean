import PrimeComplete.A118478Certificate.Block51Chunk3784
import PrimeComplete.A118478Certificate.Block51Chunk3785
import PrimeComplete.A118478Certificate.Block51Chunk3786
import PrimeComplete.A118478Certificate.Block51Chunk3787
import PrimeComplete.A118478Certificate.Block51Chunk3788
import PrimeComplete.A118478Certificate.Block51Chunk3789
import PrimeComplete.A118478Certificate.Block51Chunk3790
import PrimeComplete.A118478Certificate.Block51Chunk3791

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0473 : IndexChecks block51Primes (2^183) block51Pre block51Post 7568 7584 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7568 (7568+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3784
  · exact block51_chunk3785
  · exact block51_chunk3786
  · exact block51_chunk3787
  · exact block51_chunk3788
  · exact block51_chunk3789
  · exact block51_chunk3790
  · exact block51_chunk3791

end PrimeComplete.A118478Certificate.ThresholdTree
