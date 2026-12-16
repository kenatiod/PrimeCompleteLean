import PrimeComplete.A118478Certificate.Block51Chunk2400
import PrimeComplete.A118478Certificate.Block51Chunk2401
import PrimeComplete.A118478Certificate.Block51Chunk2402
import PrimeComplete.A118478Certificate.Block51Chunk2403
import PrimeComplete.A118478Certificate.Block51Chunk2404
import PrimeComplete.A118478Certificate.Block51Chunk2405
import PrimeComplete.A118478Certificate.Block51Chunk2406
import PrimeComplete.A118478Certificate.Block51Chunk2407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0300 : IndexChecks block51Primes (2^183) block51Pre block51Post 4800 4816 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4800 (4800+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2400
  · exact block51_chunk2401
  · exact block51_chunk2402
  · exact block51_chunk2403
  · exact block51_chunk2404
  · exact block51_chunk2405
  · exact block51_chunk2406
  · exact block51_chunk2407

end PrimeComplete.A118478Certificate.ThresholdTree
