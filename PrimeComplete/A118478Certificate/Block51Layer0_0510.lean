import PrimeComplete.A118478Certificate.Block51Chunk4080
import PrimeComplete.A118478Certificate.Block51Chunk4081
import PrimeComplete.A118478Certificate.Block51Chunk4082
import PrimeComplete.A118478Certificate.Block51Chunk4083
import PrimeComplete.A118478Certificate.Block51Chunk4084
import PrimeComplete.A118478Certificate.Block51Chunk4085
import PrimeComplete.A118478Certificate.Block51Chunk4086
import PrimeComplete.A118478Certificate.Block51Chunk4087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0510 : IndexChecks block51Primes (2^183) block51Pre block51Post 8160 8176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8160 (8160+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4080
  · exact block51_chunk4081
  · exact block51_chunk4082
  · exact block51_chunk4083
  · exact block51_chunk4084
  · exact block51_chunk4085
  · exact block51_chunk4086
  · exact block51_chunk4087

end PrimeComplete.A118478Certificate.ThresholdTree
