import PrimeComplete.A118478Certificate.Block51Chunk2928
import PrimeComplete.A118478Certificate.Block51Chunk2929
import PrimeComplete.A118478Certificate.Block51Chunk2930
import PrimeComplete.A118478Certificate.Block51Chunk2931
import PrimeComplete.A118478Certificate.Block51Chunk2932
import PrimeComplete.A118478Certificate.Block51Chunk2933
import PrimeComplete.A118478Certificate.Block51Chunk2934
import PrimeComplete.A118478Certificate.Block51Chunk2935

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0366 : IndexChecks block51Primes (2^183) block51Pre block51Post 5856 5872 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5856 (5856+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2928
  · exact block51_chunk2929
  · exact block51_chunk2930
  · exact block51_chunk2931
  · exact block51_chunk2932
  · exact block51_chunk2933
  · exact block51_chunk2934
  · exact block51_chunk2935

end PrimeComplete.A118478Certificate.ThresholdTree
