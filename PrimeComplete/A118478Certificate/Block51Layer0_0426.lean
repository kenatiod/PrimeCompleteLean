import PrimeComplete.A118478Certificate.Block51Chunk3408
import PrimeComplete.A118478Certificate.Block51Chunk3409
import PrimeComplete.A118478Certificate.Block51Chunk3410
import PrimeComplete.A118478Certificate.Block51Chunk3411
import PrimeComplete.A118478Certificate.Block51Chunk3412
import PrimeComplete.A118478Certificate.Block51Chunk3413
import PrimeComplete.A118478Certificate.Block51Chunk3414
import PrimeComplete.A118478Certificate.Block51Chunk3415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0426 : IndexChecks block51Primes (2^183) block51Pre block51Post 6816 6832 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6816 (6816+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3408
  · exact block51_chunk3409
  · exact block51_chunk3410
  · exact block51_chunk3411
  · exact block51_chunk3412
  · exact block51_chunk3413
  · exact block51_chunk3414
  · exact block51_chunk3415

end PrimeComplete.A118478Certificate.ThresholdTree
