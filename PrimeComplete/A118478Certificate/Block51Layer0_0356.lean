import PrimeComplete.A118478Certificate.Block51Chunk2848
import PrimeComplete.A118478Certificate.Block51Chunk2849
import PrimeComplete.A118478Certificate.Block51Chunk2850
import PrimeComplete.A118478Certificate.Block51Chunk2851
import PrimeComplete.A118478Certificate.Block51Chunk2852
import PrimeComplete.A118478Certificate.Block51Chunk2853
import PrimeComplete.A118478Certificate.Block51Chunk2854
import PrimeComplete.A118478Certificate.Block51Chunk2855

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0356 : IndexChecks block51Primes (2^183) block51Pre block51Post 5696 5712 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5696 (5696+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2848
  · exact block51_chunk2849
  · exact block51_chunk2850
  · exact block51_chunk2851
  · exact block51_chunk2852
  · exact block51_chunk2853
  · exact block51_chunk2854
  · exact block51_chunk2855

end PrimeComplete.A118478Certificate.ThresholdTree
