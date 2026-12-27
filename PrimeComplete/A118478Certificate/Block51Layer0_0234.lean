import PrimeComplete.A118478Certificate.Block51Chunk1872
import PrimeComplete.A118478Certificate.Block51Chunk1873
import PrimeComplete.A118478Certificate.Block51Chunk1874
import PrimeComplete.A118478Certificate.Block51Chunk1875
import PrimeComplete.A118478Certificate.Block51Chunk1876
import PrimeComplete.A118478Certificate.Block51Chunk1877
import PrimeComplete.A118478Certificate.Block51Chunk1878
import PrimeComplete.A118478Certificate.Block51Chunk1879

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0234 : IndexChecks block51Primes (2^183) block51Pre block51Post 3744 3760 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3744 (3744+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1872
  · exact block51_chunk1873
  · exact block51_chunk1874
  · exact block51_chunk1875
  · exact block51_chunk1876
  · exact block51_chunk1877
  · exact block51_chunk1878
  · exact block51_chunk1879

end PrimeComplete.A118478Certificate.ThresholdTree
