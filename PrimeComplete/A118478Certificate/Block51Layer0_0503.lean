import PrimeComplete.A118478Certificate.Block51Chunk4024
import PrimeComplete.A118478Certificate.Block51Chunk4025
import PrimeComplete.A118478Certificate.Block51Chunk4026
import PrimeComplete.A118478Certificate.Block51Chunk4027
import PrimeComplete.A118478Certificate.Block51Chunk4028
import PrimeComplete.A118478Certificate.Block51Chunk4029
import PrimeComplete.A118478Certificate.Block51Chunk4030
import PrimeComplete.A118478Certificate.Block51Chunk4031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0503 : IndexChecks block51Primes (2^183) block51Pre block51Post 8048 8064 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8048 (8048+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4024
  · exact block51_chunk4025
  · exact block51_chunk4026
  · exact block51_chunk4027
  · exact block51_chunk4028
  · exact block51_chunk4029
  · exact block51_chunk4030
  · exact block51_chunk4031

end PrimeComplete.A118478Certificate.ThresholdTree
