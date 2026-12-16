import PrimeComplete.A118478Certificate.Block51Chunk1904
import PrimeComplete.A118478Certificate.Block51Chunk1905
import PrimeComplete.A118478Certificate.Block51Chunk1906
import PrimeComplete.A118478Certificate.Block51Chunk1907
import PrimeComplete.A118478Certificate.Block51Chunk1908
import PrimeComplete.A118478Certificate.Block51Chunk1909
import PrimeComplete.A118478Certificate.Block51Chunk1910
import PrimeComplete.A118478Certificate.Block51Chunk1911

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0238 : IndexChecks block51Primes (2^183) block51Pre block51Post 3808 3824 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3808 (3808+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1904
  · exact block51_chunk1905
  · exact block51_chunk1906
  · exact block51_chunk1907
  · exact block51_chunk1908
  · exact block51_chunk1909
  · exact block51_chunk1910
  · exact block51_chunk1911

end PrimeComplete.A118478Certificate.ThresholdTree
