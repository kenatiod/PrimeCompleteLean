import PrimeComplete.A118478Certificate.Block51Chunk1640
import PrimeComplete.A118478Certificate.Block51Chunk1641
import PrimeComplete.A118478Certificate.Block51Chunk1642
import PrimeComplete.A118478Certificate.Block51Chunk1643
import PrimeComplete.A118478Certificate.Block51Chunk1644
import PrimeComplete.A118478Certificate.Block51Chunk1645
import PrimeComplete.A118478Certificate.Block51Chunk1646
import PrimeComplete.A118478Certificate.Block51Chunk1647

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0205 : IndexChecks block51Primes (2^183) block51Pre block51Post 3280 3296 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3280 (3280+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1640
  · exact block51_chunk1641
  · exact block51_chunk1642
  · exact block51_chunk1643
  · exact block51_chunk1644
  · exact block51_chunk1645
  · exact block51_chunk1646
  · exact block51_chunk1647

end PrimeComplete.A118478Certificate.ThresholdTree
