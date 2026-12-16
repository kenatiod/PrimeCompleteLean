import PrimeComplete.A118478Certificate.Block51Chunk2496
import PrimeComplete.A118478Certificate.Block51Chunk2497
import PrimeComplete.A118478Certificate.Block51Chunk2498
import PrimeComplete.A118478Certificate.Block51Chunk2499
import PrimeComplete.A118478Certificate.Block51Chunk2500
import PrimeComplete.A118478Certificate.Block51Chunk2501
import PrimeComplete.A118478Certificate.Block51Chunk2502
import PrimeComplete.A118478Certificate.Block51Chunk2503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0312 : IndexChecks block51Primes (2^183) block51Pre block51Post 4992 5008 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4992 (4992+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2496
  · exact block51_chunk2497
  · exact block51_chunk2498
  · exact block51_chunk2499
  · exact block51_chunk2500
  · exact block51_chunk2501
  · exact block51_chunk2502
  · exact block51_chunk2503

end PrimeComplete.A118478Certificate.ThresholdTree
