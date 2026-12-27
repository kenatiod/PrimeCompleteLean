import PrimeComplete.A118478Certificate.Block51Chunk1888
import PrimeComplete.A118478Certificate.Block51Chunk1889
import PrimeComplete.A118478Certificate.Block51Chunk1890
import PrimeComplete.A118478Certificate.Block51Chunk1891
import PrimeComplete.A118478Certificate.Block51Chunk1892
import PrimeComplete.A118478Certificate.Block51Chunk1893
import PrimeComplete.A118478Certificate.Block51Chunk1894
import PrimeComplete.A118478Certificate.Block51Chunk1895

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0236 : IndexChecks block51Primes (2^183) block51Pre block51Post 3776 3792 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3776 (3776+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1888
  · exact block51_chunk1889
  · exact block51_chunk1890
  · exact block51_chunk1891
  · exact block51_chunk1892
  · exact block51_chunk1893
  · exact block51_chunk1894
  · exact block51_chunk1895

end PrimeComplete.A118478Certificate.ThresholdTree
