import PrimeComplete.A118478Certificate.Block51Chunk0576
import PrimeComplete.A118478Certificate.Block51Chunk0577
import PrimeComplete.A118478Certificate.Block51Chunk0578
import PrimeComplete.A118478Certificate.Block51Chunk0579
import PrimeComplete.A118478Certificate.Block51Chunk0580
import PrimeComplete.A118478Certificate.Block51Chunk0581
import PrimeComplete.A118478Certificate.Block51Chunk0582
import PrimeComplete.A118478Certificate.Block51Chunk0583

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0072 : IndexChecks block51Primes (2^183) block51Pre block51Post 1152 1168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1152 (1152+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0576
  · exact block51_chunk0577
  · exact block51_chunk0578
  · exact block51_chunk0579
  · exact block51_chunk0580
  · exact block51_chunk0581
  · exact block51_chunk0582
  · exact block51_chunk0583

end PrimeComplete.A118478Certificate.ThresholdTree
