import PrimeComplete.A118478Certificate.Block51Chunk3440
import PrimeComplete.A118478Certificate.Block51Chunk3441
import PrimeComplete.A118478Certificate.Block51Chunk3442
import PrimeComplete.A118478Certificate.Block51Chunk3443
import PrimeComplete.A118478Certificate.Block51Chunk3444
import PrimeComplete.A118478Certificate.Block51Chunk3445
import PrimeComplete.A118478Certificate.Block51Chunk3446
import PrimeComplete.A118478Certificate.Block51Chunk3447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0430 : IndexChecks block51Primes (2^183) block51Pre block51Post 6880 6896 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6880 (6880+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3440
  · exact block51_chunk3441
  · exact block51_chunk3442
  · exact block51_chunk3443
  · exact block51_chunk3444
  · exact block51_chunk3445
  · exact block51_chunk3446
  · exact block51_chunk3447

end PrimeComplete.A118478Certificate.ThresholdTree
