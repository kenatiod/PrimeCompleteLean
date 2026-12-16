import PrimeComplete.A118478Certificate.Block51Chunk3608
import PrimeComplete.A118478Certificate.Block51Chunk3609
import PrimeComplete.A118478Certificate.Block51Chunk3610
import PrimeComplete.A118478Certificate.Block51Chunk3611
import PrimeComplete.A118478Certificate.Block51Chunk3612
import PrimeComplete.A118478Certificate.Block51Chunk3613
import PrimeComplete.A118478Certificate.Block51Chunk3614
import PrimeComplete.A118478Certificate.Block51Chunk3615

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0451 : IndexChecks block51Primes (2^183) block51Pre block51Post 7216 7232 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7216 (7216+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3608
  · exact block51_chunk3609
  · exact block51_chunk3610
  · exact block51_chunk3611
  · exact block51_chunk3612
  · exact block51_chunk3613
  · exact block51_chunk3614
  · exact block51_chunk3615

end PrimeComplete.A118478Certificate.ThresholdTree
