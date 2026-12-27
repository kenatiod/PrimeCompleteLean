import PrimeComplete.A118478Certificate.Block51Chunk1880
import PrimeComplete.A118478Certificate.Block51Chunk1881
import PrimeComplete.A118478Certificate.Block51Chunk1882
import PrimeComplete.A118478Certificate.Block51Chunk1883
import PrimeComplete.A118478Certificate.Block51Chunk1884
import PrimeComplete.A118478Certificate.Block51Chunk1885
import PrimeComplete.A118478Certificate.Block51Chunk1886
import PrimeComplete.A118478Certificate.Block51Chunk1887

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0235 : IndexChecks block51Primes (2^183) block51Pre block51Post 3760 3776 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3760 (3760+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1880
  · exact block51_chunk1881
  · exact block51_chunk1882
  · exact block51_chunk1883
  · exact block51_chunk1884
  · exact block51_chunk1885
  · exact block51_chunk1886
  · exact block51_chunk1887

end PrimeComplete.A118478Certificate.ThresholdTree
