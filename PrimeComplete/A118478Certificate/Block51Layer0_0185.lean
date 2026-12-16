import PrimeComplete.A118478Certificate.Block51Chunk1480
import PrimeComplete.A118478Certificate.Block51Chunk1481
import PrimeComplete.A118478Certificate.Block51Chunk1482
import PrimeComplete.A118478Certificate.Block51Chunk1483
import PrimeComplete.A118478Certificate.Block51Chunk1484
import PrimeComplete.A118478Certificate.Block51Chunk1485
import PrimeComplete.A118478Certificate.Block51Chunk1486
import PrimeComplete.A118478Certificate.Block51Chunk1487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0185 : IndexChecks block51Primes (2^183) block51Pre block51Post 2960 2976 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2960 (2960+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1480
  · exact block51_chunk1481
  · exact block51_chunk1482
  · exact block51_chunk1483
  · exact block51_chunk1484
  · exact block51_chunk1485
  · exact block51_chunk1486
  · exact block51_chunk1487

end PrimeComplete.A118478Certificate.ThresholdTree
