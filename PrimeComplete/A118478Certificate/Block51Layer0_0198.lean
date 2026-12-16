import PrimeComplete.A118478Certificate.Block51Chunk1584
import PrimeComplete.A118478Certificate.Block51Chunk1585
import PrimeComplete.A118478Certificate.Block51Chunk1586
import PrimeComplete.A118478Certificate.Block51Chunk1587
import PrimeComplete.A118478Certificate.Block51Chunk1588
import PrimeComplete.A118478Certificate.Block51Chunk1589
import PrimeComplete.A118478Certificate.Block51Chunk1590
import PrimeComplete.A118478Certificate.Block51Chunk1591

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0198 : IndexChecks block51Primes (2^183) block51Pre block51Post 3168 3184 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3168 (3168+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1584
  · exact block51_chunk1585
  · exact block51_chunk1586
  · exact block51_chunk1587
  · exact block51_chunk1588
  · exact block51_chunk1589
  · exact block51_chunk1590
  · exact block51_chunk1591

end PrimeComplete.A118478Certificate.ThresholdTree
