import PrimeComplete.A118478Certificate.Block51Chunk1736
import PrimeComplete.A118478Certificate.Block51Chunk1737
import PrimeComplete.A118478Certificate.Block51Chunk1738
import PrimeComplete.A118478Certificate.Block51Chunk1739
import PrimeComplete.A118478Certificate.Block51Chunk1740
import PrimeComplete.A118478Certificate.Block51Chunk1741
import PrimeComplete.A118478Certificate.Block51Chunk1742
import PrimeComplete.A118478Certificate.Block51Chunk1743

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0217 : IndexChecks block51Primes (2^183) block51Pre block51Post 3472 3488 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3472 (3472+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1736
  · exact block51_chunk1737
  · exact block51_chunk1738
  · exact block51_chunk1739
  · exact block51_chunk1740
  · exact block51_chunk1741
  · exact block51_chunk1742
  · exact block51_chunk1743

end PrimeComplete.A118478Certificate.ThresholdTree
