import PrimeComplete.A118478Certificate.Block51Chunk0136
import PrimeComplete.A118478Certificate.Block51Chunk0137
import PrimeComplete.A118478Certificate.Block51Chunk0138
import PrimeComplete.A118478Certificate.Block51Chunk0139
import PrimeComplete.A118478Certificate.Block51Chunk0140
import PrimeComplete.A118478Certificate.Block51Chunk0141
import PrimeComplete.A118478Certificate.Block51Chunk0142
import PrimeComplete.A118478Certificate.Block51Chunk0143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0017 : IndexChecks block51Primes (2^183) block51Pre block51Post 272 288 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 272 (272+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0136
  · exact block51_chunk0137
  · exact block51_chunk0138
  · exact block51_chunk0139
  · exact block51_chunk0140
  · exact block51_chunk0141
  · exact block51_chunk0142
  · exact block51_chunk0143

end PrimeComplete.A118478Certificate.ThresholdTree
