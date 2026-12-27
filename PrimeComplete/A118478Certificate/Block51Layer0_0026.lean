import PrimeComplete.A118478Certificate.Block51Chunk0208
import PrimeComplete.A118478Certificate.Block51Chunk0209
import PrimeComplete.A118478Certificate.Block51Chunk0210
import PrimeComplete.A118478Certificate.Block51Chunk0211
import PrimeComplete.A118478Certificate.Block51Chunk0212
import PrimeComplete.A118478Certificate.Block51Chunk0213
import PrimeComplete.A118478Certificate.Block51Chunk0214
import PrimeComplete.A118478Certificate.Block51Chunk0215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0026 : IndexChecks block51Primes (2^183) block51Pre block51Post 416 432 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 416 (416+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0208
  · exact block51_chunk0209
  · exact block51_chunk0210
  · exact block51_chunk0211
  · exact block51_chunk0212
  · exact block51_chunk0213
  · exact block51_chunk0214
  · exact block51_chunk0215

end PrimeComplete.A118478Certificate.ThresholdTree
