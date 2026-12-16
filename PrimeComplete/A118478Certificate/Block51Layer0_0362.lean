import PrimeComplete.A118478Certificate.Block51Chunk2896
import PrimeComplete.A118478Certificate.Block51Chunk2897
import PrimeComplete.A118478Certificate.Block51Chunk2898
import PrimeComplete.A118478Certificate.Block51Chunk2899
import PrimeComplete.A118478Certificate.Block51Chunk2900
import PrimeComplete.A118478Certificate.Block51Chunk2901
import PrimeComplete.A118478Certificate.Block51Chunk2902
import PrimeComplete.A118478Certificate.Block51Chunk2903

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0362 : IndexChecks block51Primes (2^183) block51Pre block51Post 5792 5808 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5792 (5792+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2896
  · exact block51_chunk2897
  · exact block51_chunk2898
  · exact block51_chunk2899
  · exact block51_chunk2900
  · exact block51_chunk2901
  · exact block51_chunk2902
  · exact block51_chunk2903

end PrimeComplete.A118478Certificate.ThresholdTree
