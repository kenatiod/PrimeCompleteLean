import PrimeComplete.A118478Certificate.Block51Chunk3376
import PrimeComplete.A118478Certificate.Block51Chunk3377
import PrimeComplete.A118478Certificate.Block51Chunk3378
import PrimeComplete.A118478Certificate.Block51Chunk3379
import PrimeComplete.A118478Certificate.Block51Chunk3380
import PrimeComplete.A118478Certificate.Block51Chunk3381
import PrimeComplete.A118478Certificate.Block51Chunk3382
import PrimeComplete.A118478Certificate.Block51Chunk3383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0422 : IndexChecks block51Primes (2^183) block51Pre block51Post 6752 6768 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6752 (6752+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3376
  · exact block51_chunk3377
  · exact block51_chunk3378
  · exact block51_chunk3379
  · exact block51_chunk3380
  · exact block51_chunk3381
  · exact block51_chunk3382
  · exact block51_chunk3383

end PrimeComplete.A118478Certificate.ThresholdTree
