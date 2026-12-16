import PrimeComplete.A118478Certificate.Block51Chunk3696
import PrimeComplete.A118478Certificate.Block51Chunk3697
import PrimeComplete.A118478Certificate.Block51Chunk3698
import PrimeComplete.A118478Certificate.Block51Chunk3699
import PrimeComplete.A118478Certificate.Block51Chunk3700
import PrimeComplete.A118478Certificate.Block51Chunk3701
import PrimeComplete.A118478Certificate.Block51Chunk3702
import PrimeComplete.A118478Certificate.Block51Chunk3703

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0462 : IndexChecks block51Primes (2^183) block51Pre block51Post 7392 7408 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7392 (7392+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3696
  · exact block51_chunk3697
  · exact block51_chunk3698
  · exact block51_chunk3699
  · exact block51_chunk3700
  · exact block51_chunk3701
  · exact block51_chunk3702
  · exact block51_chunk3703

end PrimeComplete.A118478Certificate.ThresholdTree
