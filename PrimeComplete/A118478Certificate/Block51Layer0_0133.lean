import PrimeComplete.A118478Certificate.Block51Chunk1064
import PrimeComplete.A118478Certificate.Block51Chunk1065
import PrimeComplete.A118478Certificate.Block51Chunk1066
import PrimeComplete.A118478Certificate.Block51Chunk1067
import PrimeComplete.A118478Certificate.Block51Chunk1068
import PrimeComplete.A118478Certificate.Block51Chunk1069
import PrimeComplete.A118478Certificate.Block51Chunk1070
import PrimeComplete.A118478Certificate.Block51Chunk1071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0133 : IndexChecks block51Primes (2^183) block51Pre block51Post 2128 2144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2128 (2128+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1064
  · exact block51_chunk1065
  · exact block51_chunk1066
  · exact block51_chunk1067
  · exact block51_chunk1068
  · exact block51_chunk1069
  · exact block51_chunk1070
  · exact block51_chunk1071

end PrimeComplete.A118478Certificate.ThresholdTree
