import PrimeComplete.A118478Certificate.Block51Chunk2912
import PrimeComplete.A118478Certificate.Block51Chunk2913
import PrimeComplete.A118478Certificate.Block51Chunk2914
import PrimeComplete.A118478Certificate.Block51Chunk2915
import PrimeComplete.A118478Certificate.Block51Chunk2916
import PrimeComplete.A118478Certificate.Block51Chunk2917
import PrimeComplete.A118478Certificate.Block51Chunk2918
import PrimeComplete.A118478Certificate.Block51Chunk2919

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0364 : IndexChecks block51Primes (2^183) block51Pre block51Post 5824 5840 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5824 (5824+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2912
  · exact block51_chunk2913
  · exact block51_chunk2914
  · exact block51_chunk2915
  · exact block51_chunk2916
  · exact block51_chunk2917
  · exact block51_chunk2918
  · exact block51_chunk2919

end PrimeComplete.A118478Certificate.ThresholdTree
