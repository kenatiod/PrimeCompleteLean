import PrimeComplete.A118478Certificate.Block51Chunk2696
import PrimeComplete.A118478Certificate.Block51Chunk2697
import PrimeComplete.A118478Certificate.Block51Chunk2698
import PrimeComplete.A118478Certificate.Block51Chunk2699
import PrimeComplete.A118478Certificate.Block51Chunk2700
import PrimeComplete.A118478Certificate.Block51Chunk2701
import PrimeComplete.A118478Certificate.Block51Chunk2702
import PrimeComplete.A118478Certificate.Block51Chunk2703

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0337 : IndexChecks block51Primes (2^183) block51Pre block51Post 5392 5408 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5392 (5392+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2696
  · exact block51_chunk2697
  · exact block51_chunk2698
  · exact block51_chunk2699
  · exact block51_chunk2700
  · exact block51_chunk2701
  · exact block51_chunk2702
  · exact block51_chunk2703

end PrimeComplete.A118478Certificate.ThresholdTree
