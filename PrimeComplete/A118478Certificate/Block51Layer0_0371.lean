import PrimeComplete.A118478Certificate.Block51Chunk2968
import PrimeComplete.A118478Certificate.Block51Chunk2969
import PrimeComplete.A118478Certificate.Block51Chunk2970
import PrimeComplete.A118478Certificate.Block51Chunk2971
import PrimeComplete.A118478Certificate.Block51Chunk2972
import PrimeComplete.A118478Certificate.Block51Chunk2973
import PrimeComplete.A118478Certificate.Block51Chunk2974
import PrimeComplete.A118478Certificate.Block51Chunk2975

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0371 : IndexChecks block51Primes (2^183) block51Pre block51Post 5936 5952 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5936 (5936+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2968
  · exact block51_chunk2969
  · exact block51_chunk2970
  · exact block51_chunk2971
  · exact block51_chunk2972
  · exact block51_chunk2973
  · exact block51_chunk2974
  · exact block51_chunk2975

end PrimeComplete.A118478Certificate.ThresholdTree
