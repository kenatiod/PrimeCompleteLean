import PrimeComplete.A118478Certificate.Block51Chunk1208
import PrimeComplete.A118478Certificate.Block51Chunk1209
import PrimeComplete.A118478Certificate.Block51Chunk1210
import PrimeComplete.A118478Certificate.Block51Chunk1211
import PrimeComplete.A118478Certificate.Block51Chunk1212
import PrimeComplete.A118478Certificate.Block51Chunk1213
import PrimeComplete.A118478Certificate.Block51Chunk1214
import PrimeComplete.A118478Certificate.Block51Chunk1215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0151 : IndexChecks block51Primes (2^183) block51Pre block51Post 2416 2432 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2416 (2416+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1208
  · exact block51_chunk1209
  · exact block51_chunk1210
  · exact block51_chunk1211
  · exact block51_chunk1212
  · exact block51_chunk1213
  · exact block51_chunk1214
  · exact block51_chunk1215

end PrimeComplete.A118478Certificate.ThresholdTree
