import PrimeComplete.A118478Certificate.Block51Chunk3648
import PrimeComplete.A118478Certificate.Block51Chunk3649
import PrimeComplete.A118478Certificate.Block51Chunk3650
import PrimeComplete.A118478Certificate.Block51Chunk3651
import PrimeComplete.A118478Certificate.Block51Chunk3652
import PrimeComplete.A118478Certificate.Block51Chunk3653
import PrimeComplete.A118478Certificate.Block51Chunk3654
import PrimeComplete.A118478Certificate.Block51Chunk3655

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0456 : IndexChecks block51Primes (2^183) block51Pre block51Post 7296 7312 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7296 (7296+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3648
  · exact block51_chunk3649
  · exact block51_chunk3650
  · exact block51_chunk3651
  · exact block51_chunk3652
  · exact block51_chunk3653
  · exact block51_chunk3654
  · exact block51_chunk3655

end PrimeComplete.A118478Certificate.ThresholdTree
