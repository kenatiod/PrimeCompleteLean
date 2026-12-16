import PrimeComplete.A118478Certificate.Block51Chunk3568
import PrimeComplete.A118478Certificate.Block51Chunk3569
import PrimeComplete.A118478Certificate.Block51Chunk3570
import PrimeComplete.A118478Certificate.Block51Chunk3571
import PrimeComplete.A118478Certificate.Block51Chunk3572
import PrimeComplete.A118478Certificate.Block51Chunk3573
import PrimeComplete.A118478Certificate.Block51Chunk3574
import PrimeComplete.A118478Certificate.Block51Chunk3575

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0446 : IndexChecks block51Primes (2^183) block51Pre block51Post 7136 7152 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7136 (7136+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3568
  · exact block51_chunk3569
  · exact block51_chunk3570
  · exact block51_chunk3571
  · exact block51_chunk3572
  · exact block51_chunk3573
  · exact block51_chunk3574
  · exact block51_chunk3575

end PrimeComplete.A118478Certificate.ThresholdTree
