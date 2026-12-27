import PrimeComplete.A118478Certificate.Block51Chunk1856
import PrimeComplete.A118478Certificate.Block51Chunk1857
import PrimeComplete.A118478Certificate.Block51Chunk1858
import PrimeComplete.A118478Certificate.Block51Chunk1859
import PrimeComplete.A118478Certificate.Block51Chunk1860
import PrimeComplete.A118478Certificate.Block51Chunk1861
import PrimeComplete.A118478Certificate.Block51Chunk1862
import PrimeComplete.A118478Certificate.Block51Chunk1863

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0232 : IndexChecks block51Primes (2^183) block51Pre block51Post 3712 3728 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3712 (3712+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1856
  · exact block51_chunk1857
  · exact block51_chunk1858
  · exact block51_chunk1859
  · exact block51_chunk1860
  · exact block51_chunk1861
  · exact block51_chunk1862
  · exact block51_chunk1863

end PrimeComplete.A118478Certificate.ThresholdTree
