import PrimeComplete.A118478Certificate.Block51Chunk0616
import PrimeComplete.A118478Certificate.Block51Chunk0617
import PrimeComplete.A118478Certificate.Block51Chunk0618
import PrimeComplete.A118478Certificate.Block51Chunk0619
import PrimeComplete.A118478Certificate.Block51Chunk0620
import PrimeComplete.A118478Certificate.Block51Chunk0621
import PrimeComplete.A118478Certificate.Block51Chunk0622
import PrimeComplete.A118478Certificate.Block51Chunk0623

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0077 : IndexChecks block51Primes (2^183) block51Pre block51Post 1232 1248 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1232 (1232+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0616
  · exact block51_chunk0617
  · exact block51_chunk0618
  · exact block51_chunk0619
  · exact block51_chunk0620
  · exact block51_chunk0621
  · exact block51_chunk0622
  · exact block51_chunk0623

end PrimeComplete.A118478Certificate.ThresholdTree
