import PrimeComplete.A118478Certificate.Block51Chunk2504
import PrimeComplete.A118478Certificate.Block51Chunk2505
import PrimeComplete.A118478Certificate.Block51Chunk2506
import PrimeComplete.A118478Certificate.Block51Chunk2507
import PrimeComplete.A118478Certificate.Block51Chunk2508
import PrimeComplete.A118478Certificate.Block51Chunk2509
import PrimeComplete.A118478Certificate.Block51Chunk2510
import PrimeComplete.A118478Certificate.Block51Chunk2511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0313 : IndexChecks block51Primes (2^183) block51Pre block51Post 5008 5024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5008 (5008+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2504
  · exact block51_chunk2505
  · exact block51_chunk2506
  · exact block51_chunk2507
  · exact block51_chunk2508
  · exact block51_chunk2509
  · exact block51_chunk2510
  · exact block51_chunk2511

end PrimeComplete.A118478Certificate.ThresholdTree
