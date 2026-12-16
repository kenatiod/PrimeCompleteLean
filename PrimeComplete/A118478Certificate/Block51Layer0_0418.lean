import PrimeComplete.A118478Certificate.Block51Chunk3344
import PrimeComplete.A118478Certificate.Block51Chunk3345
import PrimeComplete.A118478Certificate.Block51Chunk3346
import PrimeComplete.A118478Certificate.Block51Chunk3347
import PrimeComplete.A118478Certificate.Block51Chunk3348
import PrimeComplete.A118478Certificate.Block51Chunk3349
import PrimeComplete.A118478Certificate.Block51Chunk3350
import PrimeComplete.A118478Certificate.Block51Chunk3351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0418 : IndexChecks block51Primes (2^183) block51Pre block51Post 6688 6704 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6688 (6688+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3344
  · exact block51_chunk3345
  · exact block51_chunk3346
  · exact block51_chunk3347
  · exact block51_chunk3348
  · exact block51_chunk3349
  · exact block51_chunk3350
  · exact block51_chunk3351

end PrimeComplete.A118478Certificate.ThresholdTree
