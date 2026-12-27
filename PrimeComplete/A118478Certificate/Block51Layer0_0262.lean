import PrimeComplete.A118478Certificate.Block51Chunk2096
import PrimeComplete.A118478Certificate.Block51Chunk2097
import PrimeComplete.A118478Certificate.Block51Chunk2098
import PrimeComplete.A118478Certificate.Block51Chunk2099
import PrimeComplete.A118478Certificate.Block51Chunk2100
import PrimeComplete.A118478Certificate.Block51Chunk2101
import PrimeComplete.A118478Certificate.Block51Chunk2102
import PrimeComplete.A118478Certificate.Block51Chunk2103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0262 : IndexChecks block51Primes (2^183) block51Pre block51Post 4192 4208 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4192 (4192+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2096
  · exact block51_chunk2097
  · exact block51_chunk2098
  · exact block51_chunk2099
  · exact block51_chunk2100
  · exact block51_chunk2101
  · exact block51_chunk2102
  · exact block51_chunk2103

end PrimeComplete.A118478Certificate.ThresholdTree
