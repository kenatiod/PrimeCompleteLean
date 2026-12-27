import PrimeComplete.A118478Certificate.Block51Chunk3424
import PrimeComplete.A118478Certificate.Block51Chunk3425
import PrimeComplete.A118478Certificate.Block51Chunk3426
import PrimeComplete.A118478Certificate.Block51Chunk3427
import PrimeComplete.A118478Certificate.Block51Chunk3428
import PrimeComplete.A118478Certificate.Block51Chunk3429
import PrimeComplete.A118478Certificate.Block51Chunk3430
import PrimeComplete.A118478Certificate.Block51Chunk3431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0428 : IndexChecks block51Primes (2^183) block51Pre block51Post 6848 6864 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6848 (6848+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3424
  · exact block51_chunk3425
  · exact block51_chunk3426
  · exact block51_chunk3427
  · exact block51_chunk3428
  · exact block51_chunk3429
  · exact block51_chunk3430
  · exact block51_chunk3431

end PrimeComplete.A118478Certificate.ThresholdTree
