import PrimeComplete.A118478Certificate.Block51Chunk3288
import PrimeComplete.A118478Certificate.Block51Chunk3289
import PrimeComplete.A118478Certificate.Block51Chunk3290
import PrimeComplete.A118478Certificate.Block51Chunk3291
import PrimeComplete.A118478Certificate.Block51Chunk3292
import PrimeComplete.A118478Certificate.Block51Chunk3293
import PrimeComplete.A118478Certificate.Block51Chunk3294
import PrimeComplete.A118478Certificate.Block51Chunk3295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0411 : IndexChecks block51Primes (2^183) block51Pre block51Post 6576 6592 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6576 (6576+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3288
  · exact block51_chunk3289
  · exact block51_chunk3290
  · exact block51_chunk3291
  · exact block51_chunk3292
  · exact block51_chunk3293
  · exact block51_chunk3294
  · exact block51_chunk3295

end PrimeComplete.A118478Certificate.ThresholdTree
