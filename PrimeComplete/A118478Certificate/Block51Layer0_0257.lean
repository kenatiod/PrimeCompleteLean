import PrimeComplete.A118478Certificate.Block51Chunk2056
import PrimeComplete.A118478Certificate.Block51Chunk2057
import PrimeComplete.A118478Certificate.Block51Chunk2058
import PrimeComplete.A118478Certificate.Block51Chunk2059
import PrimeComplete.A118478Certificate.Block51Chunk2060
import PrimeComplete.A118478Certificate.Block51Chunk2061
import PrimeComplete.A118478Certificate.Block51Chunk2062
import PrimeComplete.A118478Certificate.Block51Chunk2063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0257 : IndexChecks block51Primes (2^183) block51Pre block51Post 4112 4128 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4112 (4112+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2056
  · exact block51_chunk2057
  · exact block51_chunk2058
  · exact block51_chunk2059
  · exact block51_chunk2060
  · exact block51_chunk2061
  · exact block51_chunk2062
  · exact block51_chunk2063

end PrimeComplete.A118478Certificate.ThresholdTree
