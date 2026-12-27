import PrimeComplete.A118478Certificate.Block51Chunk3880
import PrimeComplete.A118478Certificate.Block51Chunk3881
import PrimeComplete.A118478Certificate.Block51Chunk3882
import PrimeComplete.A118478Certificate.Block51Chunk3883
import PrimeComplete.A118478Certificate.Block51Chunk3884
import PrimeComplete.A118478Certificate.Block51Chunk3885
import PrimeComplete.A118478Certificate.Block51Chunk3886
import PrimeComplete.A118478Certificate.Block51Chunk3887

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0485 : IndexChecks block51Primes (2^183) block51Pre block51Post 7760 7776 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7760 (7760+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3880
  · exact block51_chunk3881
  · exact block51_chunk3882
  · exact block51_chunk3883
  · exact block51_chunk3884
  · exact block51_chunk3885
  · exact block51_chunk3886
  · exact block51_chunk3887

end PrimeComplete.A118478Certificate.ThresholdTree
