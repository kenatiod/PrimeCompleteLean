import PrimeComplete.A118478Certificate.Block51Chunk0456
import PrimeComplete.A118478Certificate.Block51Chunk0457
import PrimeComplete.A118478Certificate.Block51Chunk0458
import PrimeComplete.A118478Certificate.Block51Chunk0459
import PrimeComplete.A118478Certificate.Block51Chunk0460
import PrimeComplete.A118478Certificate.Block51Chunk0461
import PrimeComplete.A118478Certificate.Block51Chunk0462
import PrimeComplete.A118478Certificate.Block51Chunk0463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0057 : IndexChecks block51Primes (2^183) block51Pre block51Post 912 928 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 912 (912+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0456
  · exact block51_chunk0457
  · exact block51_chunk0458
  · exact block51_chunk0459
  · exact block51_chunk0460
  · exact block51_chunk0461
  · exact block51_chunk0462
  · exact block51_chunk0463

end PrimeComplete.A118478Certificate.ThresholdTree
