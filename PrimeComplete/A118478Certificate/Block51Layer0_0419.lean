import PrimeComplete.A118478Certificate.Block51Chunk3352
import PrimeComplete.A118478Certificate.Block51Chunk3353
import PrimeComplete.A118478Certificate.Block51Chunk3354
import PrimeComplete.A118478Certificate.Block51Chunk3355
import PrimeComplete.A118478Certificate.Block51Chunk3356
import PrimeComplete.A118478Certificate.Block51Chunk3357
import PrimeComplete.A118478Certificate.Block51Chunk3358
import PrimeComplete.A118478Certificate.Block51Chunk3359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0419 : IndexChecks block51Primes (2^183) block51Pre block51Post 6704 6720 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6704 (6704+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3352
  · exact block51_chunk3353
  · exact block51_chunk3354
  · exact block51_chunk3355
  · exact block51_chunk3356
  · exact block51_chunk3357
  · exact block51_chunk3358
  · exact block51_chunk3359

end PrimeComplete.A118478Certificate.ThresholdTree
