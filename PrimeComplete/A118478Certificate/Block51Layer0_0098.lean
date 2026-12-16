import PrimeComplete.A118478Certificate.Block51Chunk0784
import PrimeComplete.A118478Certificate.Block51Chunk0785
import PrimeComplete.A118478Certificate.Block51Chunk0786
import PrimeComplete.A118478Certificate.Block51Chunk0787
import PrimeComplete.A118478Certificate.Block51Chunk0788
import PrimeComplete.A118478Certificate.Block51Chunk0789
import PrimeComplete.A118478Certificate.Block51Chunk0790
import PrimeComplete.A118478Certificate.Block51Chunk0791

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0098 : IndexChecks block51Primes (2^183) block51Pre block51Post 1568 1584 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1568 (1568+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0784
  · exact block51_chunk0785
  · exact block51_chunk0786
  · exact block51_chunk0787
  · exact block51_chunk0788
  · exact block51_chunk0789
  · exact block51_chunk0790
  · exact block51_chunk0791

end PrimeComplete.A118478Certificate.ThresholdTree
