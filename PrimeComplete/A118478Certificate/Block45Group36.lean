import PrimeComplete.A118478Certificate.Block45Chunk288
import PrimeComplete.A118478Certificate.Block45Chunk289
import PrimeComplete.A118478Certificate.Block45Chunk290
import PrimeComplete.A118478Certificate.Block45Chunk291
import PrimeComplete.A118478Certificate.Block45Chunk292
import PrimeComplete.A118478Certificate.Block45Chunk293
import PrimeComplete.A118478Certificate.Block45Chunk294
import PrimeComplete.A118478Certificate.Block45Chunk295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group36 : IndexChecks block45Primes (2^162) block45Pre block45Post 1152 1184 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1152 (1152+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk288
  · exact block45_chunk289
  · exact block45_chunk290
  · exact block45_chunk291
  · exact block45_chunk292
  · exact block45_chunk293
  · exact block45_chunk294
  · exact block45_chunk295

end PrimeComplete.A118478Certificate.ThresholdTree
