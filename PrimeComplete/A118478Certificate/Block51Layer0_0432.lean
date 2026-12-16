import PrimeComplete.A118478Certificate.Block51Chunk3456
import PrimeComplete.A118478Certificate.Block51Chunk3457
import PrimeComplete.A118478Certificate.Block51Chunk3458
import PrimeComplete.A118478Certificate.Block51Chunk3459
import PrimeComplete.A118478Certificate.Block51Chunk3460
import PrimeComplete.A118478Certificate.Block51Chunk3461
import PrimeComplete.A118478Certificate.Block51Chunk3462
import PrimeComplete.A118478Certificate.Block51Chunk3463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0432 : IndexChecks block51Primes (2^183) block51Pre block51Post 6912 6928 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6912 (6912+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3456
  · exact block51_chunk3457
  · exact block51_chunk3458
  · exact block51_chunk3459
  · exact block51_chunk3460
  · exact block51_chunk3461
  · exact block51_chunk3462
  · exact block51_chunk3463

end PrimeComplete.A118478Certificate.ThresholdTree
