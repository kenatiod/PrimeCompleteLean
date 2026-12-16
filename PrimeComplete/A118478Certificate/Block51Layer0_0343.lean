import PrimeComplete.A118478Certificate.Block51Chunk2744
import PrimeComplete.A118478Certificate.Block51Chunk2745
import PrimeComplete.A118478Certificate.Block51Chunk2746
import PrimeComplete.A118478Certificate.Block51Chunk2747
import PrimeComplete.A118478Certificate.Block51Chunk2748
import PrimeComplete.A118478Certificate.Block51Chunk2749
import PrimeComplete.A118478Certificate.Block51Chunk2750
import PrimeComplete.A118478Certificate.Block51Chunk2751

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0343 : IndexChecks block51Primes (2^183) block51Pre block51Post 5488 5504 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5488 (5488+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2744
  · exact block51_chunk2745
  · exact block51_chunk2746
  · exact block51_chunk2747
  · exact block51_chunk2748
  · exact block51_chunk2749
  · exact block51_chunk2750
  · exact block51_chunk2751

end PrimeComplete.A118478Certificate.ThresholdTree
