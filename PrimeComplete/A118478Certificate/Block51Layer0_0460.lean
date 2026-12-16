import PrimeComplete.A118478Certificate.Block51Chunk3680
import PrimeComplete.A118478Certificate.Block51Chunk3681
import PrimeComplete.A118478Certificate.Block51Chunk3682
import PrimeComplete.A118478Certificate.Block51Chunk3683
import PrimeComplete.A118478Certificate.Block51Chunk3684
import PrimeComplete.A118478Certificate.Block51Chunk3685
import PrimeComplete.A118478Certificate.Block51Chunk3686
import PrimeComplete.A118478Certificate.Block51Chunk3687

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0460 : IndexChecks block51Primes (2^183) block51Pre block51Post 7360 7376 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7360 (7360+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3680
  · exact block51_chunk3681
  · exact block51_chunk3682
  · exact block51_chunk3683
  · exact block51_chunk3684
  · exact block51_chunk3685
  · exact block51_chunk3686
  · exact block51_chunk3687

end PrimeComplete.A118478Certificate.ThresholdTree
