import PrimeComplete.A118478Certificate.Block51Chunk0552
import PrimeComplete.A118478Certificate.Block51Chunk0553
import PrimeComplete.A118478Certificate.Block51Chunk0554
import PrimeComplete.A118478Certificate.Block51Chunk0555
import PrimeComplete.A118478Certificate.Block51Chunk0556
import PrimeComplete.A118478Certificate.Block51Chunk0557
import PrimeComplete.A118478Certificate.Block51Chunk0558
import PrimeComplete.A118478Certificate.Block51Chunk0559

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0069 : IndexChecks block51Primes (2^183) block51Pre block51Post 1104 1120 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1104 (1104+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0552
  · exact block51_chunk0553
  · exact block51_chunk0554
  · exact block51_chunk0555
  · exact block51_chunk0556
  · exact block51_chunk0557
  · exact block51_chunk0558
  · exact block51_chunk0559

end PrimeComplete.A118478Certificate.ThresholdTree
