import PrimeComplete.A118478Certificate.Block51Chunk0432
import PrimeComplete.A118478Certificate.Block51Chunk0433
import PrimeComplete.A118478Certificate.Block51Chunk0434
import PrimeComplete.A118478Certificate.Block51Chunk0435
import PrimeComplete.A118478Certificate.Block51Chunk0436
import PrimeComplete.A118478Certificate.Block51Chunk0437
import PrimeComplete.A118478Certificate.Block51Chunk0438
import PrimeComplete.A118478Certificate.Block51Chunk0439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0054 : IndexChecks block51Primes (2^183) block51Pre block51Post 864 880 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 864 (864+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0432
  · exact block51_chunk0433
  · exact block51_chunk0434
  · exact block51_chunk0435
  · exact block51_chunk0436
  · exact block51_chunk0437
  · exact block51_chunk0438
  · exact block51_chunk0439

end PrimeComplete.A118478Certificate.ThresholdTree
