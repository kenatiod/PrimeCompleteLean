import PrimeComplete.A118478Certificate.Block51Chunk3552
import PrimeComplete.A118478Certificate.Block51Chunk3553
import PrimeComplete.A118478Certificate.Block51Chunk3554
import PrimeComplete.A118478Certificate.Block51Chunk3555
import PrimeComplete.A118478Certificate.Block51Chunk3556
import PrimeComplete.A118478Certificate.Block51Chunk3557
import PrimeComplete.A118478Certificate.Block51Chunk3558
import PrimeComplete.A118478Certificate.Block51Chunk3559

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0444 : IndexChecks block51Primes (2^183) block51Pre block51Post 7104 7120 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7104 (7104+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3552
  · exact block51_chunk3553
  · exact block51_chunk3554
  · exact block51_chunk3555
  · exact block51_chunk3556
  · exact block51_chunk3557
  · exact block51_chunk3558
  · exact block51_chunk3559

end PrimeComplete.A118478Certificate.ThresholdTree
