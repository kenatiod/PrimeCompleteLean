import PrimeComplete.A118478Certificate.Block51Chunk0128
import PrimeComplete.A118478Certificate.Block51Chunk0129
import PrimeComplete.A118478Certificate.Block51Chunk0130
import PrimeComplete.A118478Certificate.Block51Chunk0131
import PrimeComplete.A118478Certificate.Block51Chunk0132
import PrimeComplete.A118478Certificate.Block51Chunk0133
import PrimeComplete.A118478Certificate.Block51Chunk0134
import PrimeComplete.A118478Certificate.Block51Chunk0135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0016 : IndexChecks block51Primes (2^183) block51Pre block51Post 256 272 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 256 (256+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0128
  · exact block51_chunk0129
  · exact block51_chunk0130
  · exact block51_chunk0131
  · exact block51_chunk0132
  · exact block51_chunk0133
  · exact block51_chunk0134
  · exact block51_chunk0135

end PrimeComplete.A118478Certificate.ThresholdTree
