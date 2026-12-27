import PrimeComplete.A118478Certificate.Block51Chunk2480
import PrimeComplete.A118478Certificate.Block51Chunk2481
import PrimeComplete.A118478Certificate.Block51Chunk2482
import PrimeComplete.A118478Certificate.Block51Chunk2483
import PrimeComplete.A118478Certificate.Block51Chunk2484
import PrimeComplete.A118478Certificate.Block51Chunk2485
import PrimeComplete.A118478Certificate.Block51Chunk2486
import PrimeComplete.A118478Certificate.Block51Chunk2487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0310 : IndexChecks block51Primes (2^183) block51Pre block51Post 4960 4976 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4960 (4960+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2480
  · exact block51_chunk2481
  · exact block51_chunk2482
  · exact block51_chunk2483
  · exact block51_chunk2484
  · exact block51_chunk2485
  · exact block51_chunk2486
  · exact block51_chunk2487

end PrimeComplete.A118478Certificate.ThresholdTree
