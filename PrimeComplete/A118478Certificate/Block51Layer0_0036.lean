import PrimeComplete.A118478Certificate.Block51Chunk0288
import PrimeComplete.A118478Certificate.Block51Chunk0289
import PrimeComplete.A118478Certificate.Block51Chunk0290
import PrimeComplete.A118478Certificate.Block51Chunk0291
import PrimeComplete.A118478Certificate.Block51Chunk0292
import PrimeComplete.A118478Certificate.Block51Chunk0293
import PrimeComplete.A118478Certificate.Block51Chunk0294
import PrimeComplete.A118478Certificate.Block51Chunk0295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0036 : IndexChecks block51Primes (2^183) block51Pre block51Post 576 592 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 576 (576+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0288
  · exact block51_chunk0289
  · exact block51_chunk0290
  · exact block51_chunk0291
  · exact block51_chunk0292
  · exact block51_chunk0293
  · exact block51_chunk0294
  · exact block51_chunk0295

end PrimeComplete.A118478Certificate.ThresholdTree
