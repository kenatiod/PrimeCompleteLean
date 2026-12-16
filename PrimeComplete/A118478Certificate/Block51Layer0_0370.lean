import PrimeComplete.A118478Certificate.Block51Chunk2960
import PrimeComplete.A118478Certificate.Block51Chunk2961
import PrimeComplete.A118478Certificate.Block51Chunk2962
import PrimeComplete.A118478Certificate.Block51Chunk2963
import PrimeComplete.A118478Certificate.Block51Chunk2964
import PrimeComplete.A118478Certificate.Block51Chunk2965
import PrimeComplete.A118478Certificate.Block51Chunk2966
import PrimeComplete.A118478Certificate.Block51Chunk2967

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0370 : IndexChecks block51Primes (2^183) block51Pre block51Post 5920 5936 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5920 (5920+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2960
  · exact block51_chunk2961
  · exact block51_chunk2962
  · exact block51_chunk2963
  · exact block51_chunk2964
  · exact block51_chunk2965
  · exact block51_chunk2966
  · exact block51_chunk2967

end PrimeComplete.A118478Certificate.ThresholdTree
