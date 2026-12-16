import PrimeComplete.A118478Certificate.Block51Chunk3616
import PrimeComplete.A118478Certificate.Block51Chunk3617
import PrimeComplete.A118478Certificate.Block51Chunk3618
import PrimeComplete.A118478Certificate.Block51Chunk3619
import PrimeComplete.A118478Certificate.Block51Chunk3620
import PrimeComplete.A118478Certificate.Block51Chunk3621
import PrimeComplete.A118478Certificate.Block51Chunk3622
import PrimeComplete.A118478Certificate.Block51Chunk3623

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0452 : IndexChecks block51Primes (2^183) block51Pre block51Post 7232 7248 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7232 (7232+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3616
  · exact block51_chunk3617
  · exact block51_chunk3618
  · exact block51_chunk3619
  · exact block51_chunk3620
  · exact block51_chunk3621
  · exact block51_chunk3622
  · exact block51_chunk3623

end PrimeComplete.A118478Certificate.ThresholdTree
