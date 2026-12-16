import PrimeComplete.A118478Certificate.Block51Chunk1896
import PrimeComplete.A118478Certificate.Block51Chunk1897
import PrimeComplete.A118478Certificate.Block51Chunk1898
import PrimeComplete.A118478Certificate.Block51Chunk1899
import PrimeComplete.A118478Certificate.Block51Chunk1900
import PrimeComplete.A118478Certificate.Block51Chunk1901
import PrimeComplete.A118478Certificate.Block51Chunk1902
import PrimeComplete.A118478Certificate.Block51Chunk1903

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0237 : IndexChecks block51Primes (2^183) block51Pre block51Post 3792 3808 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3792 (3792+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1896
  · exact block51_chunk1897
  · exact block51_chunk1898
  · exact block51_chunk1899
  · exact block51_chunk1900
  · exact block51_chunk1901
  · exact block51_chunk1902
  · exact block51_chunk1903

end PrimeComplete.A118478Certificate.ThresholdTree
