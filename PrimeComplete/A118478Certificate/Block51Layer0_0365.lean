import PrimeComplete.A118478Certificate.Block51Chunk2920
import PrimeComplete.A118478Certificate.Block51Chunk2921
import PrimeComplete.A118478Certificate.Block51Chunk2922
import PrimeComplete.A118478Certificate.Block51Chunk2923
import PrimeComplete.A118478Certificate.Block51Chunk2924
import PrimeComplete.A118478Certificate.Block51Chunk2925
import PrimeComplete.A118478Certificate.Block51Chunk2926
import PrimeComplete.A118478Certificate.Block51Chunk2927

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0365 : IndexChecks block51Primes (2^183) block51Pre block51Post 5840 5856 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5840 (5840+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2920
  · exact block51_chunk2921
  · exact block51_chunk2922
  · exact block51_chunk2923
  · exact block51_chunk2924
  · exact block51_chunk2925
  · exact block51_chunk2926
  · exact block51_chunk2927

end PrimeComplete.A118478Certificate.ThresholdTree
