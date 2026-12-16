import PrimeComplete.A118478Certificate.Block51Chunk0248
import PrimeComplete.A118478Certificate.Block51Chunk0249
import PrimeComplete.A118478Certificate.Block51Chunk0250
import PrimeComplete.A118478Certificate.Block51Chunk0251
import PrimeComplete.A118478Certificate.Block51Chunk0252
import PrimeComplete.A118478Certificate.Block51Chunk0253
import PrimeComplete.A118478Certificate.Block51Chunk0254
import PrimeComplete.A118478Certificate.Block51Chunk0255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0031 : IndexChecks block51Primes (2^183) block51Pre block51Post 496 512 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 496 (496+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0248
  · exact block51_chunk0249
  · exact block51_chunk0250
  · exact block51_chunk0251
  · exact block51_chunk0252
  · exact block51_chunk0253
  · exact block51_chunk0254
  · exact block51_chunk0255

end PrimeComplete.A118478Certificate.ThresholdTree
