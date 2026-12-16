import PrimeComplete.A118478Certificate.Block51Chunk3872
import PrimeComplete.A118478Certificate.Block51Chunk3873
import PrimeComplete.A118478Certificate.Block51Chunk3874
import PrimeComplete.A118478Certificate.Block51Chunk3875
import PrimeComplete.A118478Certificate.Block51Chunk3876
import PrimeComplete.A118478Certificate.Block51Chunk3877
import PrimeComplete.A118478Certificate.Block51Chunk3878
import PrimeComplete.A118478Certificate.Block51Chunk3879

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0484 : IndexChecks block51Primes (2^183) block51Pre block51Post 7744 7760 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7744 (7744+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3872
  · exact block51_chunk3873
  · exact block51_chunk3874
  · exact block51_chunk3875
  · exact block51_chunk3876
  · exact block51_chunk3877
  · exact block51_chunk3878
  · exact block51_chunk3879

end PrimeComplete.A118478Certificate.ThresholdTree
