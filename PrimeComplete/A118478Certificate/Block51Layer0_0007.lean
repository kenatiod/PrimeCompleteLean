import PrimeComplete.A118478Certificate.Block51Chunk0056
import PrimeComplete.A118478Certificate.Block51Chunk0057
import PrimeComplete.A118478Certificate.Block51Chunk0058
import PrimeComplete.A118478Certificate.Block51Chunk0059
import PrimeComplete.A118478Certificate.Block51Chunk0060
import PrimeComplete.A118478Certificate.Block51Chunk0061
import PrimeComplete.A118478Certificate.Block51Chunk0062
import PrimeComplete.A118478Certificate.Block51Chunk0063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0007 : IndexChecks block51Primes (2^183) block51Pre block51Post 112 128 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 112 (112+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0056
  · exact block51_chunk0057
  · exact block51_chunk0058
  · exact block51_chunk0059
  · exact block51_chunk0060
  · exact block51_chunk0061
  · exact block51_chunk0062
  · exact block51_chunk0063

end PrimeComplete.A118478Certificate.ThresholdTree
