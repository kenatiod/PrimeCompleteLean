import PrimeComplete.A118478Certificate.Block51Chunk2936
import PrimeComplete.A118478Certificate.Block51Chunk2937
import PrimeComplete.A118478Certificate.Block51Chunk2938
import PrimeComplete.A118478Certificate.Block51Chunk2939
import PrimeComplete.A118478Certificate.Block51Chunk2940
import PrimeComplete.A118478Certificate.Block51Chunk2941
import PrimeComplete.A118478Certificate.Block51Chunk2942
import PrimeComplete.A118478Certificate.Block51Chunk2943

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0367 : IndexChecks block51Primes (2^183) block51Pre block51Post 5872 5888 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5872 (5872+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2936
  · exact block51_chunk2937
  · exact block51_chunk2938
  · exact block51_chunk2939
  · exact block51_chunk2940
  · exact block51_chunk2941
  · exact block51_chunk2942
  · exact block51_chunk2943

end PrimeComplete.A118478Certificate.ThresholdTree
