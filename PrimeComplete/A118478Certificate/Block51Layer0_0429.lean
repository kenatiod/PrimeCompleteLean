import PrimeComplete.A118478Certificate.Block51Chunk3432
import PrimeComplete.A118478Certificate.Block51Chunk3433
import PrimeComplete.A118478Certificate.Block51Chunk3434
import PrimeComplete.A118478Certificate.Block51Chunk3435
import PrimeComplete.A118478Certificate.Block51Chunk3436
import PrimeComplete.A118478Certificate.Block51Chunk3437
import PrimeComplete.A118478Certificate.Block51Chunk3438
import PrimeComplete.A118478Certificate.Block51Chunk3439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0429 : IndexChecks block51Primes (2^183) block51Pre block51Post 6864 6880 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6864 (6864+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3432
  · exact block51_chunk3433
  · exact block51_chunk3434
  · exact block51_chunk3435
  · exact block51_chunk3436
  · exact block51_chunk3437
  · exact block51_chunk3438
  · exact block51_chunk3439

end PrimeComplete.A118478Certificate.ThresholdTree
