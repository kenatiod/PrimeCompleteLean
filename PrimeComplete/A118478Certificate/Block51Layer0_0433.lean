import PrimeComplete.A118478Certificate.Block51Chunk3464
import PrimeComplete.A118478Certificate.Block51Chunk3465
import PrimeComplete.A118478Certificate.Block51Chunk3466
import PrimeComplete.A118478Certificate.Block51Chunk3467
import PrimeComplete.A118478Certificate.Block51Chunk3468
import PrimeComplete.A118478Certificate.Block51Chunk3469
import PrimeComplete.A118478Certificate.Block51Chunk3470
import PrimeComplete.A118478Certificate.Block51Chunk3471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0433 : IndexChecks block51Primes (2^183) block51Pre block51Post 6928 6944 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6928 (6928+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3464
  · exact block51_chunk3465
  · exact block51_chunk3466
  · exact block51_chunk3467
  · exact block51_chunk3468
  · exact block51_chunk3469
  · exact block51_chunk3470
  · exact block51_chunk3471

end PrimeComplete.A118478Certificate.ThresholdTree
