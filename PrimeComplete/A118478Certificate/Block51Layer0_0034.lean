import PrimeComplete.A118478Certificate.Block51Chunk0272
import PrimeComplete.A118478Certificate.Block51Chunk0273
import PrimeComplete.A118478Certificate.Block51Chunk0274
import PrimeComplete.A118478Certificate.Block51Chunk0275
import PrimeComplete.A118478Certificate.Block51Chunk0276
import PrimeComplete.A118478Certificate.Block51Chunk0277
import PrimeComplete.A118478Certificate.Block51Chunk0278
import PrimeComplete.A118478Certificate.Block51Chunk0279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0034 : IndexChecks block51Primes (2^183) block51Pre block51Post 544 560 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 544 (544+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0272
  · exact block51_chunk0273
  · exact block51_chunk0274
  · exact block51_chunk0275
  · exact block51_chunk0276
  · exact block51_chunk0277
  · exact block51_chunk0278
  · exact block51_chunk0279

end PrimeComplete.A118478Certificate.ThresholdTree
