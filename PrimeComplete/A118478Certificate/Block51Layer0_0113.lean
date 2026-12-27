import PrimeComplete.A118478Certificate.Block51Chunk0904
import PrimeComplete.A118478Certificate.Block51Chunk0905
import PrimeComplete.A118478Certificate.Block51Chunk0906
import PrimeComplete.A118478Certificate.Block51Chunk0907
import PrimeComplete.A118478Certificate.Block51Chunk0908
import PrimeComplete.A118478Certificate.Block51Chunk0909
import PrimeComplete.A118478Certificate.Block51Chunk0910
import PrimeComplete.A118478Certificate.Block51Chunk0911

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0113 : IndexChecks block51Primes (2^183) block51Pre block51Post 1808 1824 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1808 (1808+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0904
  · exact block51_chunk0905
  · exact block51_chunk0906
  · exact block51_chunk0907
  · exact block51_chunk0908
  · exact block51_chunk0909
  · exact block51_chunk0910
  · exact block51_chunk0911

end PrimeComplete.A118478Certificate.ThresholdTree
