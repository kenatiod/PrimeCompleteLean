import PrimeComplete.A118478Certificate.Block51Chunk4008
import PrimeComplete.A118478Certificate.Block51Chunk4009
import PrimeComplete.A118478Certificate.Block51Chunk4010
import PrimeComplete.A118478Certificate.Block51Chunk4011
import PrimeComplete.A118478Certificate.Block51Chunk4012
import PrimeComplete.A118478Certificate.Block51Chunk4013
import PrimeComplete.A118478Certificate.Block51Chunk4014
import PrimeComplete.A118478Certificate.Block51Chunk4015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0501 : IndexChecks block51Primes (2^183) block51Pre block51Post 8016 8032 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8016 (8016+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4008
  · exact block51_chunk4009
  · exact block51_chunk4010
  · exact block51_chunk4011
  · exact block51_chunk4012
  · exact block51_chunk4013
  · exact block51_chunk4014
  · exact block51_chunk4015

end PrimeComplete.A118478Certificate.ThresholdTree
