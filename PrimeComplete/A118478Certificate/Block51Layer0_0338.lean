import PrimeComplete.A118478Certificate.Block51Chunk2704
import PrimeComplete.A118478Certificate.Block51Chunk2705
import PrimeComplete.A118478Certificate.Block51Chunk2706
import PrimeComplete.A118478Certificate.Block51Chunk2707
import PrimeComplete.A118478Certificate.Block51Chunk2708
import PrimeComplete.A118478Certificate.Block51Chunk2709
import PrimeComplete.A118478Certificate.Block51Chunk2710
import PrimeComplete.A118478Certificate.Block51Chunk2711

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0338 : IndexChecks block51Primes (2^183) block51Pre block51Post 5408 5424 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5408 (5408+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2704
  · exact block51_chunk2705
  · exact block51_chunk2706
  · exact block51_chunk2707
  · exact block51_chunk2708
  · exact block51_chunk2709
  · exact block51_chunk2710
  · exact block51_chunk2711

end PrimeComplete.A118478Certificate.ThresholdTree
