import PrimeComplete.A118478Certificate.Block51Chunk3280
import PrimeComplete.A118478Certificate.Block51Chunk3281
import PrimeComplete.A118478Certificate.Block51Chunk3282
import PrimeComplete.A118478Certificate.Block51Chunk3283
import PrimeComplete.A118478Certificate.Block51Chunk3284
import PrimeComplete.A118478Certificate.Block51Chunk3285
import PrimeComplete.A118478Certificate.Block51Chunk3286
import PrimeComplete.A118478Certificate.Block51Chunk3287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0410 : IndexChecks block51Primes (2^183) block51Pre block51Post 6560 6576 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6560 (6560+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3280
  · exact block51_chunk3281
  · exact block51_chunk3282
  · exact block51_chunk3283
  · exact block51_chunk3284
  · exact block51_chunk3285
  · exact block51_chunk3286
  · exact block51_chunk3287

end PrimeComplete.A118478Certificate.ThresholdTree
