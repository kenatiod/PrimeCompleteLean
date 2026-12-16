import PrimeComplete.A118478Certificate.Block51Chunk0752
import PrimeComplete.A118478Certificate.Block51Chunk0753
import PrimeComplete.A118478Certificate.Block51Chunk0754
import PrimeComplete.A118478Certificate.Block51Chunk0755
import PrimeComplete.A118478Certificate.Block51Chunk0756
import PrimeComplete.A118478Certificate.Block51Chunk0757
import PrimeComplete.A118478Certificate.Block51Chunk0758
import PrimeComplete.A118478Certificate.Block51Chunk0759

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0094 : IndexChecks block51Primes (2^183) block51Pre block51Post 1504 1520 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1504 (1504+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0752
  · exact block51_chunk0753
  · exact block51_chunk0754
  · exact block51_chunk0755
  · exact block51_chunk0756
  · exact block51_chunk0757
  · exact block51_chunk0758
  · exact block51_chunk0759

end PrimeComplete.A118478Certificate.ThresholdTree
