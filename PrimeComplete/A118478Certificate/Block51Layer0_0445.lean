import PrimeComplete.A118478Certificate.Block51Chunk3560
import PrimeComplete.A118478Certificate.Block51Chunk3561
import PrimeComplete.A118478Certificate.Block51Chunk3562
import PrimeComplete.A118478Certificate.Block51Chunk3563
import PrimeComplete.A118478Certificate.Block51Chunk3564
import PrimeComplete.A118478Certificate.Block51Chunk3565
import PrimeComplete.A118478Certificate.Block51Chunk3566
import PrimeComplete.A118478Certificate.Block51Chunk3567

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0445 : IndexChecks block51Primes (2^183) block51Pre block51Post 7120 7136 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7120 (7120+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3560
  · exact block51_chunk3561
  · exact block51_chunk3562
  · exact block51_chunk3563
  · exact block51_chunk3564
  · exact block51_chunk3565
  · exact block51_chunk3566
  · exact block51_chunk3567

end PrimeComplete.A118478Certificate.ThresholdTree
