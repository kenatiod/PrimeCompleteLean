import PrimeComplete.A118478Certificate.Block51Chunk0360
import PrimeComplete.A118478Certificate.Block51Chunk0361
import PrimeComplete.A118478Certificate.Block51Chunk0362
import PrimeComplete.A118478Certificate.Block51Chunk0363
import PrimeComplete.A118478Certificate.Block51Chunk0364
import PrimeComplete.A118478Certificate.Block51Chunk0365
import PrimeComplete.A118478Certificate.Block51Chunk0366
import PrimeComplete.A118478Certificate.Block51Chunk0367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0045 : IndexChecks block51Primes (2^183) block51Pre block51Post 720 736 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 720 (720+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0360
  · exact block51_chunk0361
  · exact block51_chunk0362
  · exact block51_chunk0363
  · exact block51_chunk0364
  · exact block51_chunk0365
  · exact block51_chunk0366
  · exact block51_chunk0367

end PrimeComplete.A118478Certificate.ThresholdTree
