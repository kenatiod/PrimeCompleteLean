import PrimeComplete.A118478Certificate.Block51Chunk0400
import PrimeComplete.A118478Certificate.Block51Chunk0401
import PrimeComplete.A118478Certificate.Block51Chunk0402
import PrimeComplete.A118478Certificate.Block51Chunk0403
import PrimeComplete.A118478Certificate.Block51Chunk0404
import PrimeComplete.A118478Certificate.Block51Chunk0405
import PrimeComplete.A118478Certificate.Block51Chunk0406
import PrimeComplete.A118478Certificate.Block51Chunk0407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0050 : IndexChecks block51Primes (2^183) block51Pre block51Post 800 816 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 800 (800+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0400
  · exact block51_chunk0401
  · exact block51_chunk0402
  · exact block51_chunk0403
  · exact block51_chunk0404
  · exact block51_chunk0405
  · exact block51_chunk0406
  · exact block51_chunk0407

end PrimeComplete.A118478Certificate.ThresholdTree
