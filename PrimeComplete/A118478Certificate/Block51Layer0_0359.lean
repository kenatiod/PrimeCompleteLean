import PrimeComplete.A118478Certificate.Block51Chunk2872
import PrimeComplete.A118478Certificate.Block51Chunk2873
import PrimeComplete.A118478Certificate.Block51Chunk2874
import PrimeComplete.A118478Certificate.Block51Chunk2875
import PrimeComplete.A118478Certificate.Block51Chunk2876
import PrimeComplete.A118478Certificate.Block51Chunk2877
import PrimeComplete.A118478Certificate.Block51Chunk2878
import PrimeComplete.A118478Certificate.Block51Chunk2879

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0359 : IndexChecks block51Primes (2^183) block51Pre block51Post 5744 5760 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5744 (5744+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2872
  · exact block51_chunk2873
  · exact block51_chunk2874
  · exact block51_chunk2875
  · exact block51_chunk2876
  · exact block51_chunk2877
  · exact block51_chunk2878
  · exact block51_chunk2879

end PrimeComplete.A118478Certificate.ThresholdTree
