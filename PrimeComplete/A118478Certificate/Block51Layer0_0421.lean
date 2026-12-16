import PrimeComplete.A118478Certificate.Block51Chunk3368
import PrimeComplete.A118478Certificate.Block51Chunk3369
import PrimeComplete.A118478Certificate.Block51Chunk3370
import PrimeComplete.A118478Certificate.Block51Chunk3371
import PrimeComplete.A118478Certificate.Block51Chunk3372
import PrimeComplete.A118478Certificate.Block51Chunk3373
import PrimeComplete.A118478Certificate.Block51Chunk3374
import PrimeComplete.A118478Certificate.Block51Chunk3375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0421 : IndexChecks block51Primes (2^183) block51Pre block51Post 6736 6752 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6736 (6736+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3368
  · exact block51_chunk3369
  · exact block51_chunk3370
  · exact block51_chunk3371
  · exact block51_chunk3372
  · exact block51_chunk3373
  · exact block51_chunk3374
  · exact block51_chunk3375

end PrimeComplete.A118478Certificate.ThresholdTree
