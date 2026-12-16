import PrimeComplete.A118478Certificate.Block51Chunk2040
import PrimeComplete.A118478Certificate.Block51Chunk2041
import PrimeComplete.A118478Certificate.Block51Chunk2042
import PrimeComplete.A118478Certificate.Block51Chunk2043
import PrimeComplete.A118478Certificate.Block51Chunk2044
import PrimeComplete.A118478Certificate.Block51Chunk2045
import PrimeComplete.A118478Certificate.Block51Chunk2046
import PrimeComplete.A118478Certificate.Block51Chunk2047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0255 : IndexChecks block51Primes (2^183) block51Pre block51Post 4080 4096 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4080 (4080+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2040
  · exact block51_chunk2041
  · exact block51_chunk2042
  · exact block51_chunk2043
  · exact block51_chunk2044
  · exact block51_chunk2045
  · exact block51_chunk2046
  · exact block51_chunk2047

end PrimeComplete.A118478Certificate.ThresholdTree
