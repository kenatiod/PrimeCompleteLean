import PrimeComplete.A118478Certificate.Block51Chunk2048
import PrimeComplete.A118478Certificate.Block51Chunk2049
import PrimeComplete.A118478Certificate.Block51Chunk2050
import PrimeComplete.A118478Certificate.Block51Chunk2051
import PrimeComplete.A118478Certificate.Block51Chunk2052
import PrimeComplete.A118478Certificate.Block51Chunk2053
import PrimeComplete.A118478Certificate.Block51Chunk2054
import PrimeComplete.A118478Certificate.Block51Chunk2055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0256 : IndexChecks block51Primes (2^183) block51Pre block51Post 4096 4112 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4096 (4096+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2048
  · exact block51_chunk2049
  · exact block51_chunk2050
  · exact block51_chunk2051
  · exact block51_chunk2052
  · exact block51_chunk2053
  · exact block51_chunk2054
  · exact block51_chunk2055

end PrimeComplete.A118478Certificate.ThresholdTree
