import PrimeComplete.A118478Certificate.Block51Chunk0568
import PrimeComplete.A118478Certificate.Block51Chunk0569
import PrimeComplete.A118478Certificate.Block51Chunk0570
import PrimeComplete.A118478Certificate.Block51Chunk0571
import PrimeComplete.A118478Certificate.Block51Chunk0572
import PrimeComplete.A118478Certificate.Block51Chunk0573
import PrimeComplete.A118478Certificate.Block51Chunk0574
import PrimeComplete.A118478Certificate.Block51Chunk0575

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0071 : IndexChecks block51Primes (2^183) block51Pre block51Post 1136 1152 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1136 (1136+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0568
  · exact block51_chunk0569
  · exact block51_chunk0570
  · exact block51_chunk0571
  · exact block51_chunk0572
  · exact block51_chunk0573
  · exact block51_chunk0574
  · exact block51_chunk0575

end PrimeComplete.A118478Certificate.ThresholdTree
