import PrimeComplete.A118478Certificate.Block51Chunk1072
import PrimeComplete.A118478Certificate.Block51Chunk1073
import PrimeComplete.A118478Certificate.Block51Chunk1074
import PrimeComplete.A118478Certificate.Block51Chunk1075
import PrimeComplete.A118478Certificate.Block51Chunk1076
import PrimeComplete.A118478Certificate.Block51Chunk1077
import PrimeComplete.A118478Certificate.Block51Chunk1078
import PrimeComplete.A118478Certificate.Block51Chunk1079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0134 : IndexChecks block51Primes (2^183) block51Pre block51Post 2144 2160 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2144 (2144+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1072
  · exact block51_chunk1073
  · exact block51_chunk1074
  · exact block51_chunk1075
  · exact block51_chunk1076
  · exact block51_chunk1077
  · exact block51_chunk1078
  · exact block51_chunk1079

end PrimeComplete.A118478Certificate.ThresholdTree
