import PrimeComplete.A118478Certificate.Block51Chunk3752
import PrimeComplete.A118478Certificate.Block51Chunk3753
import PrimeComplete.A118478Certificate.Block51Chunk3754
import PrimeComplete.A118478Certificate.Block51Chunk3755
import PrimeComplete.A118478Certificate.Block51Chunk3756
import PrimeComplete.A118478Certificate.Block51Chunk3757
import PrimeComplete.A118478Certificate.Block51Chunk3758
import PrimeComplete.A118478Certificate.Block51Chunk3759

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0469 : IndexChecks block51Primes (2^183) block51Pre block51Post 7504 7520 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7504 (7504+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3752
  · exact block51_chunk3753
  · exact block51_chunk3754
  · exact block51_chunk3755
  · exact block51_chunk3756
  · exact block51_chunk3757
  · exact block51_chunk3758
  · exact block51_chunk3759

end PrimeComplete.A118478Certificate.ThresholdTree
