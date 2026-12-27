import PrimeComplete.A118478Certificate.Block51Chunk0112
import PrimeComplete.A118478Certificate.Block51Chunk0113
import PrimeComplete.A118478Certificate.Block51Chunk0114
import PrimeComplete.A118478Certificate.Block51Chunk0115
import PrimeComplete.A118478Certificate.Block51Chunk0116
import PrimeComplete.A118478Certificate.Block51Chunk0117
import PrimeComplete.A118478Certificate.Block51Chunk0118
import PrimeComplete.A118478Certificate.Block51Chunk0119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0014 : IndexChecks block51Primes (2^183) block51Pre block51Post 224 240 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 224 (224+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0112
  · exact block51_chunk0113
  · exact block51_chunk0114
  · exact block51_chunk0115
  · exact block51_chunk0116
  · exact block51_chunk0117
  · exact block51_chunk0118
  · exact block51_chunk0119

end PrimeComplete.A118478Certificate.ThresholdTree
