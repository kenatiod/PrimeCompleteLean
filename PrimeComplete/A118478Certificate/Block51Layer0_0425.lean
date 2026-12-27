import PrimeComplete.A118478Certificate.Block51Chunk3400
import PrimeComplete.A118478Certificate.Block51Chunk3401
import PrimeComplete.A118478Certificate.Block51Chunk3402
import PrimeComplete.A118478Certificate.Block51Chunk3403
import PrimeComplete.A118478Certificate.Block51Chunk3404
import PrimeComplete.A118478Certificate.Block51Chunk3405
import PrimeComplete.A118478Certificate.Block51Chunk3406
import PrimeComplete.A118478Certificate.Block51Chunk3407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0425 : IndexChecks block51Primes (2^183) block51Pre block51Post 6800 6816 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6800 (6800+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3400
  · exact block51_chunk3401
  · exact block51_chunk3402
  · exact block51_chunk3403
  · exact block51_chunk3404
  · exact block51_chunk3405
  · exact block51_chunk3406
  · exact block51_chunk3407

end PrimeComplete.A118478Certificate.ThresholdTree
