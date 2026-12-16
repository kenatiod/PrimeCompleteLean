import PrimeComplete.A118478Certificate.Block51Chunk2456
import PrimeComplete.A118478Certificate.Block51Chunk2457
import PrimeComplete.A118478Certificate.Block51Chunk2458
import PrimeComplete.A118478Certificate.Block51Chunk2459
import PrimeComplete.A118478Certificate.Block51Chunk2460
import PrimeComplete.A118478Certificate.Block51Chunk2461
import PrimeComplete.A118478Certificate.Block51Chunk2462
import PrimeComplete.A118478Certificate.Block51Chunk2463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0307 : IndexChecks block51Primes (2^183) block51Pre block51Post 4912 4928 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4912 (4912+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2456
  · exact block51_chunk2457
  · exact block51_chunk2458
  · exact block51_chunk2459
  · exact block51_chunk2460
  · exact block51_chunk2461
  · exact block51_chunk2462
  · exact block51_chunk2463

end PrimeComplete.A118478Certificate.ThresholdTree
