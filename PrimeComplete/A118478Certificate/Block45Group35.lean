import PrimeComplete.A118478Certificate.Block45Chunk280
import PrimeComplete.A118478Certificate.Block45Chunk281
import PrimeComplete.A118478Certificate.Block45Chunk282
import PrimeComplete.A118478Certificate.Block45Chunk283
import PrimeComplete.A118478Certificate.Block45Chunk284
import PrimeComplete.A118478Certificate.Block45Chunk285
import PrimeComplete.A118478Certificate.Block45Chunk286
import PrimeComplete.A118478Certificate.Block45Chunk287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group35 : IndexChecks block45Primes (2^162) block45Pre block45Post 1120 1152 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1120 (1120+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk280
  · exact block45_chunk281
  · exact block45_chunk282
  · exact block45_chunk283
  · exact block45_chunk284
  · exact block45_chunk285
  · exact block45_chunk286
  · exact block45_chunk287

end PrimeComplete.A118478Certificate.ThresholdTree
