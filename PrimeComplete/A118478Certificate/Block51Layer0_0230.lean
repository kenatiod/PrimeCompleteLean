import PrimeComplete.A118478Certificate.Block51Chunk1840
import PrimeComplete.A118478Certificate.Block51Chunk1841
import PrimeComplete.A118478Certificate.Block51Chunk1842
import PrimeComplete.A118478Certificate.Block51Chunk1843
import PrimeComplete.A118478Certificate.Block51Chunk1844
import PrimeComplete.A118478Certificate.Block51Chunk1845
import PrimeComplete.A118478Certificate.Block51Chunk1846
import PrimeComplete.A118478Certificate.Block51Chunk1847

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0230 : IndexChecks block51Primes (2^183) block51Pre block51Post 3680 3696 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3680 (3680+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1840
  · exact block51_chunk1841
  · exact block51_chunk1842
  · exact block51_chunk1843
  · exact block51_chunk1844
  · exact block51_chunk1845
  · exact block51_chunk1846
  · exact block51_chunk1847

end PrimeComplete.A118478Certificate.ThresholdTree
