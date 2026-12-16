import PrimeComplete.A118478Certificate.Block51Chunk3592
import PrimeComplete.A118478Certificate.Block51Chunk3593
import PrimeComplete.A118478Certificate.Block51Chunk3594
import PrimeComplete.A118478Certificate.Block51Chunk3595
import PrimeComplete.A118478Certificate.Block51Chunk3596
import PrimeComplete.A118478Certificate.Block51Chunk3597
import PrimeComplete.A118478Certificate.Block51Chunk3598
import PrimeComplete.A118478Certificate.Block51Chunk3599

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0449 : IndexChecks block51Primes (2^183) block51Pre block51Post 7184 7200 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7184 (7184+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3592
  · exact block51_chunk3593
  · exact block51_chunk3594
  · exact block51_chunk3595
  · exact block51_chunk3596
  · exact block51_chunk3597
  · exact block51_chunk3598
  · exact block51_chunk3599

end PrimeComplete.A118478Certificate.ThresholdTree
