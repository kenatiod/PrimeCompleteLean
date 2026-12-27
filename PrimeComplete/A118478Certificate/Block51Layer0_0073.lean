import PrimeComplete.A118478Certificate.Block51Chunk0584
import PrimeComplete.A118478Certificate.Block51Chunk0585
import PrimeComplete.A118478Certificate.Block51Chunk0586
import PrimeComplete.A118478Certificate.Block51Chunk0587
import PrimeComplete.A118478Certificate.Block51Chunk0588
import PrimeComplete.A118478Certificate.Block51Chunk0589
import PrimeComplete.A118478Certificate.Block51Chunk0590
import PrimeComplete.A118478Certificate.Block51Chunk0591

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0073 : IndexChecks block51Primes (2^183) block51Pre block51Post 1168 1184 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1168 (1168+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0584
  · exact block51_chunk0585
  · exact block51_chunk0586
  · exact block51_chunk0587
  · exact block51_chunk0588
  · exact block51_chunk0589
  · exact block51_chunk0590
  · exact block51_chunk0591

end PrimeComplete.A118478Certificate.ThresholdTree
