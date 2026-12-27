import PrimeComplete.A118478Certificate.Block51Chunk3312
import PrimeComplete.A118478Certificate.Block51Chunk3313
import PrimeComplete.A118478Certificate.Block51Chunk3314
import PrimeComplete.A118478Certificate.Block51Chunk3315
import PrimeComplete.A118478Certificate.Block51Chunk3316
import PrimeComplete.A118478Certificate.Block51Chunk3317
import PrimeComplete.A118478Certificate.Block51Chunk3318
import PrimeComplete.A118478Certificate.Block51Chunk3319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0414 : IndexChecks block51Primes (2^183) block51Pre block51Post 6624 6640 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6624 (6624+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3312
  · exact block51_chunk3313
  · exact block51_chunk3314
  · exact block51_chunk3315
  · exact block51_chunk3316
  · exact block51_chunk3317
  · exact block51_chunk3318
  · exact block51_chunk3319

end PrimeComplete.A118478Certificate.ThresholdTree
