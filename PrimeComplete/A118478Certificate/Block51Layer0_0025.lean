import PrimeComplete.A118478Certificate.Block51Chunk0200
import PrimeComplete.A118478Certificate.Block51Chunk0201
import PrimeComplete.A118478Certificate.Block51Chunk0202
import PrimeComplete.A118478Certificate.Block51Chunk0203
import PrimeComplete.A118478Certificate.Block51Chunk0204
import PrimeComplete.A118478Certificate.Block51Chunk0205
import PrimeComplete.A118478Certificate.Block51Chunk0206
import PrimeComplete.A118478Certificate.Block51Chunk0207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0025 : IndexChecks block51Primes (2^183) block51Pre block51Post 400 416 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 400 (400+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0200
  · exact block51_chunk0201
  · exact block51_chunk0202
  · exact block51_chunk0203
  · exact block51_chunk0204
  · exact block51_chunk0205
  · exact block51_chunk0206
  · exact block51_chunk0207

end PrimeComplete.A118478Certificate.ThresholdTree
