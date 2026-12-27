import PrimeComplete.A118478Certificate.Block51Chunk2944
import PrimeComplete.A118478Certificate.Block51Chunk2945
import PrimeComplete.A118478Certificate.Block51Chunk2946
import PrimeComplete.A118478Certificate.Block51Chunk2947
import PrimeComplete.A118478Certificate.Block51Chunk2948
import PrimeComplete.A118478Certificate.Block51Chunk2949
import PrimeComplete.A118478Certificate.Block51Chunk2950
import PrimeComplete.A118478Certificate.Block51Chunk2951

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0368 : IndexChecks block51Primes (2^183) block51Pre block51Post 5888 5904 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5888 (5888+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2944
  · exact block51_chunk2945
  · exact block51_chunk2946
  · exact block51_chunk2947
  · exact block51_chunk2948
  · exact block51_chunk2949
  · exact block51_chunk2950
  · exact block51_chunk2951

end PrimeComplete.A118478Certificate.ThresholdTree
