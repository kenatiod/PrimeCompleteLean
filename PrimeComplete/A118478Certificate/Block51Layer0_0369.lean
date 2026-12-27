import PrimeComplete.A118478Certificate.Block51Chunk2952
import PrimeComplete.A118478Certificate.Block51Chunk2953
import PrimeComplete.A118478Certificate.Block51Chunk2954
import PrimeComplete.A118478Certificate.Block51Chunk2955
import PrimeComplete.A118478Certificate.Block51Chunk2956
import PrimeComplete.A118478Certificate.Block51Chunk2957
import PrimeComplete.A118478Certificate.Block51Chunk2958
import PrimeComplete.A118478Certificate.Block51Chunk2959

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0369 : IndexChecks block51Primes (2^183) block51Pre block51Post 5904 5920 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5904 (5904+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2952
  · exact block51_chunk2953
  · exact block51_chunk2954
  · exact block51_chunk2955
  · exact block51_chunk2956
  · exact block51_chunk2957
  · exact block51_chunk2958
  · exact block51_chunk2959

end PrimeComplete.A118478Certificate.ThresholdTree
