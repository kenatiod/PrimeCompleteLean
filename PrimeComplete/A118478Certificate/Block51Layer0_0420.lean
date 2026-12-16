import PrimeComplete.A118478Certificate.Block51Chunk3360
import PrimeComplete.A118478Certificate.Block51Chunk3361
import PrimeComplete.A118478Certificate.Block51Chunk3362
import PrimeComplete.A118478Certificate.Block51Chunk3363
import PrimeComplete.A118478Certificate.Block51Chunk3364
import PrimeComplete.A118478Certificate.Block51Chunk3365
import PrimeComplete.A118478Certificate.Block51Chunk3366
import PrimeComplete.A118478Certificate.Block51Chunk3367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0420 : IndexChecks block51Primes (2^183) block51Pre block51Post 6720 6736 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6720 (6720+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3360
  · exact block51_chunk3361
  · exact block51_chunk3362
  · exact block51_chunk3363
  · exact block51_chunk3364
  · exact block51_chunk3365
  · exact block51_chunk3366
  · exact block51_chunk3367

end PrimeComplete.A118478Certificate.ThresholdTree
