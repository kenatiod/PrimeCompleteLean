import PrimeComplete.A118478Certificate.Block51Chunk3320
import PrimeComplete.A118478Certificate.Block51Chunk3321
import PrimeComplete.A118478Certificate.Block51Chunk3322
import PrimeComplete.A118478Certificate.Block51Chunk3323
import PrimeComplete.A118478Certificate.Block51Chunk3324
import PrimeComplete.A118478Certificate.Block51Chunk3325
import PrimeComplete.A118478Certificate.Block51Chunk3326
import PrimeComplete.A118478Certificate.Block51Chunk3327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0415 : IndexChecks block51Primes (2^183) block51Pre block51Post 6640 6656 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6640 (6640+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3320
  · exact block51_chunk3321
  · exact block51_chunk3322
  · exact block51_chunk3323
  · exact block51_chunk3324
  · exact block51_chunk3325
  · exact block51_chunk3326
  · exact block51_chunk3327

end PrimeComplete.A118478Certificate.ThresholdTree
