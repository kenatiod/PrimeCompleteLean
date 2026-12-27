import PrimeComplete.A118478Certificate.Block51Chunk1664
import PrimeComplete.A118478Certificate.Block51Chunk1665
import PrimeComplete.A118478Certificate.Block51Chunk1666
import PrimeComplete.A118478Certificate.Block51Chunk1667
import PrimeComplete.A118478Certificate.Block51Chunk1668
import PrimeComplete.A118478Certificate.Block51Chunk1669
import PrimeComplete.A118478Certificate.Block51Chunk1670
import PrimeComplete.A118478Certificate.Block51Chunk1671

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0208 : IndexChecks block51Primes (2^183) block51Pre block51Post 3328 3344 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3328 (3328+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1664
  · exact block51_chunk1665
  · exact block51_chunk1666
  · exact block51_chunk1667
  · exact block51_chunk1668
  · exact block51_chunk1669
  · exact block51_chunk1670
  · exact block51_chunk1671

end PrimeComplete.A118478Certificate.ThresholdTree
