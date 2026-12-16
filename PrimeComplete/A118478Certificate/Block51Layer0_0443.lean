import PrimeComplete.A118478Certificate.Block51Chunk3544
import PrimeComplete.A118478Certificate.Block51Chunk3545
import PrimeComplete.A118478Certificate.Block51Chunk3546
import PrimeComplete.A118478Certificate.Block51Chunk3547
import PrimeComplete.A118478Certificate.Block51Chunk3548
import PrimeComplete.A118478Certificate.Block51Chunk3549
import PrimeComplete.A118478Certificate.Block51Chunk3550
import PrimeComplete.A118478Certificate.Block51Chunk3551

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0443 : IndexChecks block51Primes (2^183) block51Pre block51Post 7088 7104 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7088 (7088+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3544
  · exact block51_chunk3545
  · exact block51_chunk3546
  · exact block51_chunk3547
  · exact block51_chunk3548
  · exact block51_chunk3549
  · exact block51_chunk3550
  · exact block51_chunk3551

end PrimeComplete.A118478Certificate.ThresholdTree
