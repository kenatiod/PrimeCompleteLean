import PrimeComplete.A118478Certificate.Block51Chunk3208
import PrimeComplete.A118478Certificate.Block51Chunk3209
import PrimeComplete.A118478Certificate.Block51Chunk3210
import PrimeComplete.A118478Certificate.Block51Chunk3211
import PrimeComplete.A118478Certificate.Block51Chunk3212
import PrimeComplete.A118478Certificate.Block51Chunk3213
import PrimeComplete.A118478Certificate.Block51Chunk3214
import PrimeComplete.A118478Certificate.Block51Chunk3215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0401 : IndexChecks block51Primes (2^183) block51Pre block51Post 6416 6432 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6416 (6416+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3208
  · exact block51_chunk3209
  · exact block51_chunk3210
  · exact block51_chunk3211
  · exact block51_chunk3212
  · exact block51_chunk3213
  · exact block51_chunk3214
  · exact block51_chunk3215

end PrimeComplete.A118478Certificate.ThresholdTree
