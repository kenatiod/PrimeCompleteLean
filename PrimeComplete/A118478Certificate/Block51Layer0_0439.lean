import PrimeComplete.A118478Certificate.Block51Chunk3512
import PrimeComplete.A118478Certificate.Block51Chunk3513
import PrimeComplete.A118478Certificate.Block51Chunk3514
import PrimeComplete.A118478Certificate.Block51Chunk3515
import PrimeComplete.A118478Certificate.Block51Chunk3516
import PrimeComplete.A118478Certificate.Block51Chunk3517
import PrimeComplete.A118478Certificate.Block51Chunk3518
import PrimeComplete.A118478Certificate.Block51Chunk3519

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0439 : IndexChecks block51Primes (2^183) block51Pre block51Post 7024 7040 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7024 (7024+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3512
  · exact block51_chunk3513
  · exact block51_chunk3514
  · exact block51_chunk3515
  · exact block51_chunk3516
  · exact block51_chunk3517
  · exact block51_chunk3518
  · exact block51_chunk3519

end PrimeComplete.A118478Certificate.ThresholdTree
