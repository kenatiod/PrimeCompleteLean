import PrimeComplete.A118478Certificate.Block51Chunk2144
import PrimeComplete.A118478Certificate.Block51Chunk2145
import PrimeComplete.A118478Certificate.Block51Chunk2146
import PrimeComplete.A118478Certificate.Block51Chunk2147
import PrimeComplete.A118478Certificate.Block51Chunk2148
import PrimeComplete.A118478Certificate.Block51Chunk2149
import PrimeComplete.A118478Certificate.Block51Chunk2150
import PrimeComplete.A118478Certificate.Block51Chunk2151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0268 : IndexChecks block51Primes (2^183) block51Pre block51Post 4288 4304 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4288 (4288+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2144
  · exact block51_chunk2145
  · exact block51_chunk2146
  · exact block51_chunk2147
  · exact block51_chunk2148
  · exact block51_chunk2149
  · exact block51_chunk2150
  · exact block51_chunk2151

end PrimeComplete.A118478Certificate.ThresholdTree
