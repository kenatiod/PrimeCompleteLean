import PrimeComplete.A118478Certificate.Block45Chunk264
import PrimeComplete.A118478Certificate.Block45Chunk265
import PrimeComplete.A118478Certificate.Block45Chunk266
import PrimeComplete.A118478Certificate.Block45Chunk267
import PrimeComplete.A118478Certificate.Block45Chunk268
import PrimeComplete.A118478Certificate.Block45Chunk269
import PrimeComplete.A118478Certificate.Block45Chunk270
import PrimeComplete.A118478Certificate.Block45Chunk271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group33 : IndexChecks block45Primes (2^162) block45Pre block45Post 1056 1088 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1056 (1056+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk264
  · exact block45_chunk265
  · exact block45_chunk266
  · exact block45_chunk267
  · exact block45_chunk268
  · exact block45_chunk269
  · exact block45_chunk270
  · exact block45_chunk271

end PrimeComplete.A118478Certificate.ThresholdTree
