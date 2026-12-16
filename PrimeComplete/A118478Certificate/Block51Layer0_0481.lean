import PrimeComplete.A118478Certificate.Block51Chunk3848
import PrimeComplete.A118478Certificate.Block51Chunk3849
import PrimeComplete.A118478Certificate.Block51Chunk3850
import PrimeComplete.A118478Certificate.Block51Chunk3851
import PrimeComplete.A118478Certificate.Block51Chunk3852
import PrimeComplete.A118478Certificate.Block51Chunk3853
import PrimeComplete.A118478Certificate.Block51Chunk3854
import PrimeComplete.A118478Certificate.Block51Chunk3855

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0481 : IndexChecks block51Primes (2^183) block51Pre block51Post 7696 7712 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7696 (7696+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3848
  · exact block51_chunk3849
  · exact block51_chunk3850
  · exact block51_chunk3851
  · exact block51_chunk3852
  · exact block51_chunk3853
  · exact block51_chunk3854
  · exact block51_chunk3855

end PrimeComplete.A118478Certificate.ThresholdTree
