import PrimeComplete.A118478Certificate.Block51Chunk0672
import PrimeComplete.A118478Certificate.Block51Chunk0673
import PrimeComplete.A118478Certificate.Block51Chunk0674
import PrimeComplete.A118478Certificate.Block51Chunk0675
import PrimeComplete.A118478Certificate.Block51Chunk0676
import PrimeComplete.A118478Certificate.Block51Chunk0677
import PrimeComplete.A118478Certificate.Block51Chunk0678
import PrimeComplete.A118478Certificate.Block51Chunk0679

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0084 : IndexChecks block51Primes (2^183) block51Pre block51Post 1344 1360 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1344 (1344+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0672
  · exact block51_chunk0673
  · exact block51_chunk0674
  · exact block51_chunk0675
  · exact block51_chunk0676
  · exact block51_chunk0677
  · exact block51_chunk0678
  · exact block51_chunk0679

end PrimeComplete.A118478Certificate.ThresholdTree
