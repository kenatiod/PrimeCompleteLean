import PrimeComplete.A118478Certificate.Block51Chunk4000
import PrimeComplete.A118478Certificate.Block51Chunk4001
import PrimeComplete.A118478Certificate.Block51Chunk4002
import PrimeComplete.A118478Certificate.Block51Chunk4003
import PrimeComplete.A118478Certificate.Block51Chunk4004
import PrimeComplete.A118478Certificate.Block51Chunk4005
import PrimeComplete.A118478Certificate.Block51Chunk4006
import PrimeComplete.A118478Certificate.Block51Chunk4007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0500 : IndexChecks block51Primes (2^183) block51Pre block51Post 8000 8016 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8000 (8000+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4000
  · exact block51_chunk4001
  · exact block51_chunk4002
  · exact block51_chunk4003
  · exact block51_chunk4004
  · exact block51_chunk4005
  · exact block51_chunk4006
  · exact block51_chunk4007

end PrimeComplete.A118478Certificate.ThresholdTree
