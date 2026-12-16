import PrimeComplete.A118478Certificate.Block51Chunk1400
import PrimeComplete.A118478Certificate.Block51Chunk1401
import PrimeComplete.A118478Certificate.Block51Chunk1402
import PrimeComplete.A118478Certificate.Block51Chunk1403
import PrimeComplete.A118478Certificate.Block51Chunk1404
import PrimeComplete.A118478Certificate.Block51Chunk1405
import PrimeComplete.A118478Certificate.Block51Chunk1406
import PrimeComplete.A118478Certificate.Block51Chunk1407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0175 : IndexChecks block51Primes (2^183) block51Pre block51Post 2800 2816 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2800 (2800+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1400
  · exact block51_chunk1401
  · exact block51_chunk1402
  · exact block51_chunk1403
  · exact block51_chunk1404
  · exact block51_chunk1405
  · exact block51_chunk1406
  · exact block51_chunk1407

end PrimeComplete.A118478Certificate.ThresholdTree
