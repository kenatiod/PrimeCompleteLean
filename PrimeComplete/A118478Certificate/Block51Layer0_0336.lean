import PrimeComplete.A118478Certificate.Block51Chunk2688
import PrimeComplete.A118478Certificate.Block51Chunk2689
import PrimeComplete.A118478Certificate.Block51Chunk2690
import PrimeComplete.A118478Certificate.Block51Chunk2691
import PrimeComplete.A118478Certificate.Block51Chunk2692
import PrimeComplete.A118478Certificate.Block51Chunk2693
import PrimeComplete.A118478Certificate.Block51Chunk2694
import PrimeComplete.A118478Certificate.Block51Chunk2695

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0336 : IndexChecks block51Primes (2^183) block51Pre block51Post 5376 5392 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5376 (5376+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2688
  · exact block51_chunk2689
  · exact block51_chunk2690
  · exact block51_chunk2691
  · exact block51_chunk2692
  · exact block51_chunk2693
  · exact block51_chunk2694
  · exact block51_chunk2695

end PrimeComplete.A118478Certificate.ThresholdTree
