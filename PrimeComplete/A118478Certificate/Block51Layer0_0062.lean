import PrimeComplete.A118478Certificate.Block51Chunk0496
import PrimeComplete.A118478Certificate.Block51Chunk0497
import PrimeComplete.A118478Certificate.Block51Chunk0498
import PrimeComplete.A118478Certificate.Block51Chunk0499
import PrimeComplete.A118478Certificate.Block51Chunk0500
import PrimeComplete.A118478Certificate.Block51Chunk0501
import PrimeComplete.A118478Certificate.Block51Chunk0502
import PrimeComplete.A118478Certificate.Block51Chunk0503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0062 : IndexChecks block51Primes (2^183) block51Pre block51Post 992 1008 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 992 (992+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0496
  · exact block51_chunk0497
  · exact block51_chunk0498
  · exact block51_chunk0499
  · exact block51_chunk0500
  · exact block51_chunk0501
  · exact block51_chunk0502
  · exact block51_chunk0503

end PrimeComplete.A118478Certificate.ThresholdTree
