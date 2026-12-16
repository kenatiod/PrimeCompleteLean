import PrimeComplete.A118478Certificate.Block51Chunk4072
import PrimeComplete.A118478Certificate.Block51Chunk4073
import PrimeComplete.A118478Certificate.Block51Chunk4074
import PrimeComplete.A118478Certificate.Block51Chunk4075
import PrimeComplete.A118478Certificate.Block51Chunk4076
import PrimeComplete.A118478Certificate.Block51Chunk4077
import PrimeComplete.A118478Certificate.Block51Chunk4078
import PrimeComplete.A118478Certificate.Block51Chunk4079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0509 : IndexChecks block51Primes (2^183) block51Pre block51Post 8144 8160 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8144 (8144+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4072
  · exact block51_chunk4073
  · exact block51_chunk4074
  · exact block51_chunk4075
  · exact block51_chunk4076
  · exact block51_chunk4077
  · exact block51_chunk4078
  · exact block51_chunk4079

end PrimeComplete.A118478Certificate.ThresholdTree
