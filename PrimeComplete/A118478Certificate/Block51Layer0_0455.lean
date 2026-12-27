import PrimeComplete.A118478Certificate.Block51Chunk3640
import PrimeComplete.A118478Certificate.Block51Chunk3641
import PrimeComplete.A118478Certificate.Block51Chunk3642
import PrimeComplete.A118478Certificate.Block51Chunk3643
import PrimeComplete.A118478Certificate.Block51Chunk3644
import PrimeComplete.A118478Certificate.Block51Chunk3645
import PrimeComplete.A118478Certificate.Block51Chunk3646
import PrimeComplete.A118478Certificate.Block51Chunk3647

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0455 : IndexChecks block51Primes (2^183) block51Pre block51Post 7280 7296 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7280 (7280+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3640
  · exact block51_chunk3641
  · exact block51_chunk3642
  · exact block51_chunk3643
  · exact block51_chunk3644
  · exact block51_chunk3645
  · exact block51_chunk3646
  · exact block51_chunk3647

end PrimeComplete.A118478Certificate.ThresholdTree
