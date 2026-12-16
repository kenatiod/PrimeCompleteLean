import PrimeComplete.A118478Certificate.Block51Chunk0408
import PrimeComplete.A118478Certificate.Block51Chunk0409
import PrimeComplete.A118478Certificate.Block51Chunk0410
import PrimeComplete.A118478Certificate.Block51Chunk0411
import PrimeComplete.A118478Certificate.Block51Chunk0412
import PrimeComplete.A118478Certificate.Block51Chunk0413
import PrimeComplete.A118478Certificate.Block51Chunk0414
import PrimeComplete.A118478Certificate.Block51Chunk0415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0051 : IndexChecks block51Primes (2^183) block51Pre block51Post 816 832 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 816 (816+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0408
  · exact block51_chunk0409
  · exact block51_chunk0410
  · exact block51_chunk0411
  · exact block51_chunk0412
  · exact block51_chunk0413
  · exact block51_chunk0414
  · exact block51_chunk0415

end PrimeComplete.A118478Certificate.ThresholdTree
