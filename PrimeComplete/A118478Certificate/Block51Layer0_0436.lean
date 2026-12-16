import PrimeComplete.A118478Certificate.Block51Chunk3488
import PrimeComplete.A118478Certificate.Block51Chunk3489
import PrimeComplete.A118478Certificate.Block51Chunk3490
import PrimeComplete.A118478Certificate.Block51Chunk3491
import PrimeComplete.A118478Certificate.Block51Chunk3492
import PrimeComplete.A118478Certificate.Block51Chunk3493
import PrimeComplete.A118478Certificate.Block51Chunk3494
import PrimeComplete.A118478Certificate.Block51Chunk3495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0436 : IndexChecks block51Primes (2^183) block51Pre block51Post 6976 6992 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6976 (6976+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3488
  · exact block51_chunk3489
  · exact block51_chunk3490
  · exact block51_chunk3491
  · exact block51_chunk3492
  · exact block51_chunk3493
  · exact block51_chunk3494
  · exact block51_chunk3495

end PrimeComplete.A118478Certificate.ThresholdTree
