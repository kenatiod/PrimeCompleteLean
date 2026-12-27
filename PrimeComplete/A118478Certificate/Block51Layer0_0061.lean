import PrimeComplete.A118478Certificate.Block51Chunk0488
import PrimeComplete.A118478Certificate.Block51Chunk0489
import PrimeComplete.A118478Certificate.Block51Chunk0490
import PrimeComplete.A118478Certificate.Block51Chunk0491
import PrimeComplete.A118478Certificate.Block51Chunk0492
import PrimeComplete.A118478Certificate.Block51Chunk0493
import PrimeComplete.A118478Certificate.Block51Chunk0494
import PrimeComplete.A118478Certificate.Block51Chunk0495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0061 : IndexChecks block51Primes (2^183) block51Pre block51Post 976 992 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 976 (976+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0488
  · exact block51_chunk0489
  · exact block51_chunk0490
  · exact block51_chunk0491
  · exact block51_chunk0492
  · exact block51_chunk0493
  · exact block51_chunk0494
  · exact block51_chunk0495

end PrimeComplete.A118478Certificate.ThresholdTree
