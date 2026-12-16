import PrimeComplete.A118478Certificate.Block51Chunk2976
import PrimeComplete.A118478Certificate.Block51Chunk2977
import PrimeComplete.A118478Certificate.Block51Chunk2978
import PrimeComplete.A118478Certificate.Block51Chunk2979
import PrimeComplete.A118478Certificate.Block51Chunk2980
import PrimeComplete.A118478Certificate.Block51Chunk2981
import PrimeComplete.A118478Certificate.Block51Chunk2982
import PrimeComplete.A118478Certificate.Block51Chunk2983

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0372 : IndexChecks block51Primes (2^183) block51Pre block51Post 5952 5968 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5952 (5952+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2976
  · exact block51_chunk2977
  · exact block51_chunk2978
  · exact block51_chunk2979
  · exact block51_chunk2980
  · exact block51_chunk2981
  · exact block51_chunk2982
  · exact block51_chunk2983

end PrimeComplete.A118478Certificate.ThresholdTree
