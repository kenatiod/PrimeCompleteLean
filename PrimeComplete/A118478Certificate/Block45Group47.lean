import PrimeComplete.A118478Certificate.Block45Chunk376
import PrimeComplete.A118478Certificate.Block45Chunk377
import PrimeComplete.A118478Certificate.Block45Chunk378
import PrimeComplete.A118478Certificate.Block45Chunk379
import PrimeComplete.A118478Certificate.Block45Chunk380
import PrimeComplete.A118478Certificate.Block45Chunk381
import PrimeComplete.A118478Certificate.Block45Chunk382
import PrimeComplete.A118478Certificate.Block45Chunk383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group47 : IndexChecks block45Primes (2^162) block45Pre block45Post 1504 1536 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1504 (1504+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk376
  · exact block45_chunk377
  · exact block45_chunk378
  · exact block45_chunk379
  · exact block45_chunk380
  · exact block45_chunk381
  · exact block45_chunk382
  · exact block45_chunk383

end PrimeComplete.A118478Certificate.ThresholdTree
