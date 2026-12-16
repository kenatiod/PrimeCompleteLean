import PrimeComplete.A118478Certificate.Block51Chunk1168
import PrimeComplete.A118478Certificate.Block51Chunk1169
import PrimeComplete.A118478Certificate.Block51Chunk1170
import PrimeComplete.A118478Certificate.Block51Chunk1171
import PrimeComplete.A118478Certificate.Block51Chunk1172
import PrimeComplete.A118478Certificate.Block51Chunk1173
import PrimeComplete.A118478Certificate.Block51Chunk1174
import PrimeComplete.A118478Certificate.Block51Chunk1175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0146 : IndexChecks block51Primes (2^183) block51Pre block51Post 2336 2352 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2336 (2336+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1168
  · exact block51_chunk1169
  · exact block51_chunk1170
  · exact block51_chunk1171
  · exact block51_chunk1172
  · exact block51_chunk1173
  · exact block51_chunk1174
  · exact block51_chunk1175

end PrimeComplete.A118478Certificate.ThresholdTree
