import PrimeComplete.A118478Certificate.Block51Chunk2280
import PrimeComplete.A118478Certificate.Block51Chunk2281
import PrimeComplete.A118478Certificate.Block51Chunk2282
import PrimeComplete.A118478Certificate.Block51Chunk2283
import PrimeComplete.A118478Certificate.Block51Chunk2284
import PrimeComplete.A118478Certificate.Block51Chunk2285
import PrimeComplete.A118478Certificate.Block51Chunk2286
import PrimeComplete.A118478Certificate.Block51Chunk2287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0285 : IndexChecks block51Primes (2^183) block51Pre block51Post 4560 4576 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4560 (4560+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2280
  · exact block51_chunk2281
  · exact block51_chunk2282
  · exact block51_chunk2283
  · exact block51_chunk2284
  · exact block51_chunk2285
  · exact block51_chunk2286
  · exact block51_chunk2287

end PrimeComplete.A118478Certificate.ThresholdTree
