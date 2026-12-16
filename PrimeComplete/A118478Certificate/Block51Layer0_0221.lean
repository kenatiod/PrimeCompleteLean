import PrimeComplete.A118478Certificate.Block51Chunk1768
import PrimeComplete.A118478Certificate.Block51Chunk1769
import PrimeComplete.A118478Certificate.Block51Chunk1770
import PrimeComplete.A118478Certificate.Block51Chunk1771
import PrimeComplete.A118478Certificate.Block51Chunk1772
import PrimeComplete.A118478Certificate.Block51Chunk1773
import PrimeComplete.A118478Certificate.Block51Chunk1774
import PrimeComplete.A118478Certificate.Block51Chunk1775

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0221 : IndexChecks block51Primes (2^183) block51Pre block51Post 3536 3552 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3536 (3536+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1768
  · exact block51_chunk1769
  · exact block51_chunk1770
  · exact block51_chunk1771
  · exact block51_chunk1772
  · exact block51_chunk1773
  · exact block51_chunk1774
  · exact block51_chunk1775

end PrimeComplete.A118478Certificate.ThresholdTree
