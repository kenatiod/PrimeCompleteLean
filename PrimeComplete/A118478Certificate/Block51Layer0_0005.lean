import PrimeComplete.A118478Certificate.Block51Chunk0040
import PrimeComplete.A118478Certificate.Block51Chunk0041
import PrimeComplete.A118478Certificate.Block51Chunk0042
import PrimeComplete.A118478Certificate.Block51Chunk0043
import PrimeComplete.A118478Certificate.Block51Chunk0044
import PrimeComplete.A118478Certificate.Block51Chunk0045
import PrimeComplete.A118478Certificate.Block51Chunk0046
import PrimeComplete.A118478Certificate.Block51Chunk0047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0005 : IndexChecks block51Primes (2^183) block51Pre block51Post 80 96 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 80 (80+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0040
  · exact block51_chunk0041
  · exact block51_chunk0042
  · exact block51_chunk0043
  · exact block51_chunk0044
  · exact block51_chunk0045
  · exact block51_chunk0046
  · exact block51_chunk0047

end PrimeComplete.A118478Certificate.ThresholdTree
