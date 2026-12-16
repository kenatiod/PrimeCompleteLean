import PrimeComplete.A118478Certificate.Block51Chunk0424
import PrimeComplete.A118478Certificate.Block51Chunk0425
import PrimeComplete.A118478Certificate.Block51Chunk0426
import PrimeComplete.A118478Certificate.Block51Chunk0427
import PrimeComplete.A118478Certificate.Block51Chunk0428
import PrimeComplete.A118478Certificate.Block51Chunk0429
import PrimeComplete.A118478Certificate.Block51Chunk0430
import PrimeComplete.A118478Certificate.Block51Chunk0431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0053 : IndexChecks block51Primes (2^183) block51Pre block51Post 848 864 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 848 (848+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0424
  · exact block51_chunk0425
  · exact block51_chunk0426
  · exact block51_chunk0427
  · exact block51_chunk0428
  · exact block51_chunk0429
  · exact block51_chunk0430
  · exact block51_chunk0431

end PrimeComplete.A118478Certificate.ThresholdTree
