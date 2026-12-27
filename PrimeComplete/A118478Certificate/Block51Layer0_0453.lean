import PrimeComplete.A118478Certificate.Block51Chunk3624
import PrimeComplete.A118478Certificate.Block51Chunk3625
import PrimeComplete.A118478Certificate.Block51Chunk3626
import PrimeComplete.A118478Certificate.Block51Chunk3627
import PrimeComplete.A118478Certificate.Block51Chunk3628
import PrimeComplete.A118478Certificate.Block51Chunk3629
import PrimeComplete.A118478Certificate.Block51Chunk3630
import PrimeComplete.A118478Certificate.Block51Chunk3631

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0453 : IndexChecks block51Primes (2^183) block51Pre block51Post 7248 7264 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7248 (7248+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3624
  · exact block51_chunk3625
  · exact block51_chunk3626
  · exact block51_chunk3627
  · exact block51_chunk3628
  · exact block51_chunk3629
  · exact block51_chunk3630
  · exact block51_chunk3631

end PrimeComplete.A118478Certificate.ThresholdTree
