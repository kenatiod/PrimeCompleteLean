import PrimeComplete.A118478Certificate.Block51Chunk1560
import PrimeComplete.A118478Certificate.Block51Chunk1561
import PrimeComplete.A118478Certificate.Block51Chunk1562
import PrimeComplete.A118478Certificate.Block51Chunk1563
import PrimeComplete.A118478Certificate.Block51Chunk1564
import PrimeComplete.A118478Certificate.Block51Chunk1565
import PrimeComplete.A118478Certificate.Block51Chunk1566
import PrimeComplete.A118478Certificate.Block51Chunk1567

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0195 : IndexChecks block51Primes (2^183) block51Pre block51Post 3120 3136 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3120 (3120+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1560
  · exact block51_chunk1561
  · exact block51_chunk1562
  · exact block51_chunk1563
  · exact block51_chunk1564
  · exact block51_chunk1565
  · exact block51_chunk1566
  · exact block51_chunk1567

end PrimeComplete.A118478Certificate.ThresholdTree
