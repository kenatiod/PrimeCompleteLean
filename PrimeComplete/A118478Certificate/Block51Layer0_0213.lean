import PrimeComplete.A118478Certificate.Block51Chunk1704
import PrimeComplete.A118478Certificate.Block51Chunk1705
import PrimeComplete.A118478Certificate.Block51Chunk1706
import PrimeComplete.A118478Certificate.Block51Chunk1707
import PrimeComplete.A118478Certificate.Block51Chunk1708
import PrimeComplete.A118478Certificate.Block51Chunk1709
import PrimeComplete.A118478Certificate.Block51Chunk1710
import PrimeComplete.A118478Certificate.Block51Chunk1711

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0213 : IndexChecks block51Primes (2^183) block51Pre block51Post 3408 3424 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3408 (3408+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1704
  · exact block51_chunk1705
  · exact block51_chunk1706
  · exact block51_chunk1707
  · exact block51_chunk1708
  · exact block51_chunk1709
  · exact block51_chunk1710
  · exact block51_chunk1711

end PrimeComplete.A118478Certificate.ThresholdTree
