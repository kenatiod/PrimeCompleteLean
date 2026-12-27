import PrimeComplete.A118478Certificate.Block51Chunk3480
import PrimeComplete.A118478Certificate.Block51Chunk3481
import PrimeComplete.A118478Certificate.Block51Chunk3482
import PrimeComplete.A118478Certificate.Block51Chunk3483
import PrimeComplete.A118478Certificate.Block51Chunk3484
import PrimeComplete.A118478Certificate.Block51Chunk3485
import PrimeComplete.A118478Certificate.Block51Chunk3486
import PrimeComplete.A118478Certificate.Block51Chunk3487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0435 : IndexChecks block51Primes (2^183) block51Pre block51Post 6960 6976 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6960 (6960+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3480
  · exact block51_chunk3481
  · exact block51_chunk3482
  · exact block51_chunk3483
  · exact block51_chunk3484
  · exact block51_chunk3485
  · exact block51_chunk3486
  · exact block51_chunk3487

end PrimeComplete.A118478Certificate.ThresholdTree
