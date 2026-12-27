import PrimeComplete.A118478Certificate.Block51Chunk0024
import PrimeComplete.A118478Certificate.Block51Chunk0025
import PrimeComplete.A118478Certificate.Block51Chunk0026
import PrimeComplete.A118478Certificate.Block51Chunk0027
import PrimeComplete.A118478Certificate.Block51Chunk0028
import PrimeComplete.A118478Certificate.Block51Chunk0029
import PrimeComplete.A118478Certificate.Block51Chunk0030
import PrimeComplete.A118478Certificate.Block51Chunk0031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0003 : IndexChecks block51Primes (2^183) block51Pre block51Post 48 64 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 48 (48+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0024
  · exact block51_chunk0025
  · exact block51_chunk0026
  · exact block51_chunk0027
  · exact block51_chunk0028
  · exact block51_chunk0029
  · exact block51_chunk0030
  · exact block51_chunk0031

end PrimeComplete.A118478Certificate.ThresholdTree
