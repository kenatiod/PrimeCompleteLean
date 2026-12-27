import PrimeComplete.A118478Certificate.Block51Chunk3632
import PrimeComplete.A118478Certificate.Block51Chunk3633
import PrimeComplete.A118478Certificate.Block51Chunk3634
import PrimeComplete.A118478Certificate.Block51Chunk3635
import PrimeComplete.A118478Certificate.Block51Chunk3636
import PrimeComplete.A118478Certificate.Block51Chunk3637
import PrimeComplete.A118478Certificate.Block51Chunk3638
import PrimeComplete.A118478Certificate.Block51Chunk3639

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0454 : IndexChecks block51Primes (2^183) block51Pre block51Post 7264 7280 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7264 (7264+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3632
  · exact block51_chunk3633
  · exact block51_chunk3634
  · exact block51_chunk3635
  · exact block51_chunk3636
  · exact block51_chunk3637
  · exact block51_chunk3638
  · exact block51_chunk3639

end PrimeComplete.A118478Certificate.ThresholdTree
