import PrimeComplete.A118478Certificate.Block51Chunk0512
import PrimeComplete.A118478Certificate.Block51Chunk0513
import PrimeComplete.A118478Certificate.Block51Chunk0514
import PrimeComplete.A118478Certificate.Block51Chunk0515
import PrimeComplete.A118478Certificate.Block51Chunk0516
import PrimeComplete.A118478Certificate.Block51Chunk0517
import PrimeComplete.A118478Certificate.Block51Chunk0518
import PrimeComplete.A118478Certificate.Block51Chunk0519

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0064 : IndexChecks block51Primes (2^183) block51Pre block51Post 1024 1040 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1024 (1024+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0512
  · exact block51_chunk0513
  · exact block51_chunk0514
  · exact block51_chunk0515
  · exact block51_chunk0516
  · exact block51_chunk0517
  · exact block51_chunk0518
  · exact block51_chunk0519

end PrimeComplete.A118478Certificate.ThresholdTree
