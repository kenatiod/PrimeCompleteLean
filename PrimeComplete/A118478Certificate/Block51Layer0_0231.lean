import PrimeComplete.A118478Certificate.Block51Chunk1848
import PrimeComplete.A118478Certificate.Block51Chunk1849
import PrimeComplete.A118478Certificate.Block51Chunk1850
import PrimeComplete.A118478Certificate.Block51Chunk1851
import PrimeComplete.A118478Certificate.Block51Chunk1852
import PrimeComplete.A118478Certificate.Block51Chunk1853
import PrimeComplete.A118478Certificate.Block51Chunk1854
import PrimeComplete.A118478Certificate.Block51Chunk1855

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0231 : IndexChecks block51Primes (2^183) block51Pre block51Post 3696 3712 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3696 (3696+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1848
  · exact block51_chunk1849
  · exact block51_chunk1850
  · exact block51_chunk1851
  · exact block51_chunk1852
  · exact block51_chunk1853
  · exact block51_chunk1854
  · exact block51_chunk1855

end PrimeComplete.A118478Certificate.ThresholdTree
