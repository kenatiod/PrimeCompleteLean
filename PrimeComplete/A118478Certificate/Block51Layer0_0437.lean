import PrimeComplete.A118478Certificate.Block51Chunk3496
import PrimeComplete.A118478Certificate.Block51Chunk3497
import PrimeComplete.A118478Certificate.Block51Chunk3498
import PrimeComplete.A118478Certificate.Block51Chunk3499
import PrimeComplete.A118478Certificate.Block51Chunk3500
import PrimeComplete.A118478Certificate.Block51Chunk3501
import PrimeComplete.A118478Certificate.Block51Chunk3502
import PrimeComplete.A118478Certificate.Block51Chunk3503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0437 : IndexChecks block51Primes (2^183) block51Pre block51Post 6992 7008 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6992 (6992+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3496
  · exact block51_chunk3497
  · exact block51_chunk3498
  · exact block51_chunk3499
  · exact block51_chunk3500
  · exact block51_chunk3501
  · exact block51_chunk3502
  · exact block51_chunk3503

end PrimeComplete.A118478Certificate.ThresholdTree
