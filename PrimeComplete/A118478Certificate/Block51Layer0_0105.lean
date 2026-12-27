import PrimeComplete.A118478Certificate.Block51Chunk0840
import PrimeComplete.A118478Certificate.Block51Chunk0841
import PrimeComplete.A118478Certificate.Block51Chunk0842
import PrimeComplete.A118478Certificate.Block51Chunk0843
import PrimeComplete.A118478Certificate.Block51Chunk0844
import PrimeComplete.A118478Certificate.Block51Chunk0845
import PrimeComplete.A118478Certificate.Block51Chunk0846
import PrimeComplete.A118478Certificate.Block51Chunk0847

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0105 : IndexChecks block51Primes (2^183) block51Pre block51Post 1680 1696 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1680 (1680+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0840
  · exact block51_chunk0841
  · exact block51_chunk0842
  · exact block51_chunk0843
  · exact block51_chunk0844
  · exact block51_chunk0845
  · exact block51_chunk0846
  · exact block51_chunk0847

end PrimeComplete.A118478Certificate.ThresholdTree
