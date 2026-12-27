import PrimeComplete.A118478Certificate.Block51Chunk0464
import PrimeComplete.A118478Certificate.Block51Chunk0465
import PrimeComplete.A118478Certificate.Block51Chunk0466
import PrimeComplete.A118478Certificate.Block51Chunk0467
import PrimeComplete.A118478Certificate.Block51Chunk0468
import PrimeComplete.A118478Certificate.Block51Chunk0469
import PrimeComplete.A118478Certificate.Block51Chunk0470
import PrimeComplete.A118478Certificate.Block51Chunk0471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0058 : IndexChecks block51Primes (2^183) block51Pre block51Post 928 944 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 928 (928+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0464
  · exact block51_chunk0465
  · exact block51_chunk0466
  · exact block51_chunk0467
  · exact block51_chunk0468
  · exact block51_chunk0469
  · exact block51_chunk0470
  · exact block51_chunk0471

end PrimeComplete.A118478Certificate.ThresholdTree
