import PrimeComplete.A118478Certificate.Block51Chunk2576
import PrimeComplete.A118478Certificate.Block51Chunk2577
import PrimeComplete.A118478Certificate.Block51Chunk2578
import PrimeComplete.A118478Certificate.Block51Chunk2579
import PrimeComplete.A118478Certificate.Block51Chunk2580
import PrimeComplete.A118478Certificate.Block51Chunk2581
import PrimeComplete.A118478Certificate.Block51Chunk2582
import PrimeComplete.A118478Certificate.Block51Chunk2583

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0322 : IndexChecks block51Primes (2^183) block51Pre block51Post 5152 5168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5152 (5152+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2576
  · exact block51_chunk2577
  · exact block51_chunk2578
  · exact block51_chunk2579
  · exact block51_chunk2580
  · exact block51_chunk2581
  · exact block51_chunk2582
  · exact block51_chunk2583

end PrimeComplete.A118478Certificate.ThresholdTree
