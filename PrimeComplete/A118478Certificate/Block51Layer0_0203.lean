import PrimeComplete.A118478Certificate.Block51Chunk1624
import PrimeComplete.A118478Certificate.Block51Chunk1625
import PrimeComplete.A118478Certificate.Block51Chunk1626
import PrimeComplete.A118478Certificate.Block51Chunk1627
import PrimeComplete.A118478Certificate.Block51Chunk1628
import PrimeComplete.A118478Certificate.Block51Chunk1629
import PrimeComplete.A118478Certificate.Block51Chunk1630
import PrimeComplete.A118478Certificate.Block51Chunk1631

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0203 : IndexChecks block51Primes (2^183) block51Pre block51Post 3248 3264 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3248 (3248+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1624
  · exact block51_chunk1625
  · exact block51_chunk1626
  · exact block51_chunk1627
  · exact block51_chunk1628
  · exact block51_chunk1629
  · exact block51_chunk1630
  · exact block51_chunk1631

end PrimeComplete.A118478Certificate.ThresholdTree
