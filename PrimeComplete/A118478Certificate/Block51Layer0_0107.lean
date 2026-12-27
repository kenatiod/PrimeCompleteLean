import PrimeComplete.A118478Certificate.Block51Chunk0856
import PrimeComplete.A118478Certificate.Block51Chunk0857
import PrimeComplete.A118478Certificate.Block51Chunk0858
import PrimeComplete.A118478Certificate.Block51Chunk0859
import PrimeComplete.A118478Certificate.Block51Chunk0860
import PrimeComplete.A118478Certificate.Block51Chunk0861
import PrimeComplete.A118478Certificate.Block51Chunk0862
import PrimeComplete.A118478Certificate.Block51Chunk0863

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0107 : IndexChecks block51Primes (2^183) block51Pre block51Post 1712 1728 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1712 (1712+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0856
  · exact block51_chunk0857
  · exact block51_chunk0858
  · exact block51_chunk0859
  · exact block51_chunk0860
  · exact block51_chunk0861
  · exact block51_chunk0862
  · exact block51_chunk0863

end PrimeComplete.A118478Certificate.ThresholdTree
