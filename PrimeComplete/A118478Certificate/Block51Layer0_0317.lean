import PrimeComplete.A118478Certificate.Block51Chunk2536
import PrimeComplete.A118478Certificate.Block51Chunk2537
import PrimeComplete.A118478Certificate.Block51Chunk2538
import PrimeComplete.A118478Certificate.Block51Chunk2539
import PrimeComplete.A118478Certificate.Block51Chunk2540
import PrimeComplete.A118478Certificate.Block51Chunk2541
import PrimeComplete.A118478Certificate.Block51Chunk2542
import PrimeComplete.A118478Certificate.Block51Chunk2543

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0317 : IndexChecks block51Primes (2^183) block51Pre block51Post 5072 5088 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5072 (5072+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2536
  · exact block51_chunk2537
  · exact block51_chunk2538
  · exact block51_chunk2539
  · exact block51_chunk2540
  · exact block51_chunk2541
  · exact block51_chunk2542
  · exact block51_chunk2543

end PrimeComplete.A118478Certificate.ThresholdTree
