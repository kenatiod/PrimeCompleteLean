import PrimeComplete.A118478Certificate.Block51Chunk0280
import PrimeComplete.A118478Certificate.Block51Chunk0281
import PrimeComplete.A118478Certificate.Block51Chunk0282
import PrimeComplete.A118478Certificate.Block51Chunk0283
import PrimeComplete.A118478Certificate.Block51Chunk0284
import PrimeComplete.A118478Certificate.Block51Chunk0285
import PrimeComplete.A118478Certificate.Block51Chunk0286
import PrimeComplete.A118478Certificate.Block51Chunk0287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0035 : IndexChecks block51Primes (2^183) block51Pre block51Post 560 576 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 560 (560+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0280
  · exact block51_chunk0281
  · exact block51_chunk0282
  · exact block51_chunk0283
  · exact block51_chunk0284
  · exact block51_chunk0285
  · exact block51_chunk0286
  · exact block51_chunk0287

end PrimeComplete.A118478Certificate.ThresholdTree
