import PrimeComplete.A118478Certificate.Block51Chunk1656
import PrimeComplete.A118478Certificate.Block51Chunk1657
import PrimeComplete.A118478Certificate.Block51Chunk1658
import PrimeComplete.A118478Certificate.Block51Chunk1659
import PrimeComplete.A118478Certificate.Block51Chunk1660
import PrimeComplete.A118478Certificate.Block51Chunk1661
import PrimeComplete.A118478Certificate.Block51Chunk1662
import PrimeComplete.A118478Certificate.Block51Chunk1663

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0207 : IndexChecks block51Primes (2^183) block51Pre block51Post 3312 3328 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3312 (3312+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1656
  · exact block51_chunk1657
  · exact block51_chunk1658
  · exact block51_chunk1659
  · exact block51_chunk1660
  · exact block51_chunk1661
  · exact block51_chunk1662
  · exact block51_chunk1663

end PrimeComplete.A118478Certificate.ThresholdTree
