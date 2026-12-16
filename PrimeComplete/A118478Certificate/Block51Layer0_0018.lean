import PrimeComplete.A118478Certificate.Block51Chunk0144
import PrimeComplete.A118478Certificate.Block51Chunk0145
import PrimeComplete.A118478Certificate.Block51Chunk0146
import PrimeComplete.A118478Certificate.Block51Chunk0147
import PrimeComplete.A118478Certificate.Block51Chunk0148
import PrimeComplete.A118478Certificate.Block51Chunk0149
import PrimeComplete.A118478Certificate.Block51Chunk0150
import PrimeComplete.A118478Certificate.Block51Chunk0151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0018 : IndexChecks block51Primes (2^183) block51Pre block51Post 288 304 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 288 (288+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0144
  · exact block51_chunk0145
  · exact block51_chunk0146
  · exact block51_chunk0147
  · exact block51_chunk0148
  · exact block51_chunk0149
  · exact block51_chunk0150
  · exact block51_chunk0151

end PrimeComplete.A118478Certificate.ThresholdTree
