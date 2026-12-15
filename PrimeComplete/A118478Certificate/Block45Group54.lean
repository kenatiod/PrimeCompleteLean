import PrimeComplete.A118478Certificate.Block45Chunk432
import PrimeComplete.A118478Certificate.Block45Chunk433
import PrimeComplete.A118478Certificate.Block45Chunk434
import PrimeComplete.A118478Certificate.Block45Chunk435
import PrimeComplete.A118478Certificate.Block45Chunk436
import PrimeComplete.A118478Certificate.Block45Chunk437
import PrimeComplete.A118478Certificate.Block45Chunk438
import PrimeComplete.A118478Certificate.Block45Chunk439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group54 : IndexChecks block45Primes (2^162) block45Pre block45Post 1728 1760 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1728 (1728+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk432
  · exact block45_chunk433
  · exact block45_chunk434
  · exact block45_chunk435
  · exact block45_chunk436
  · exact block45_chunk437
  · exact block45_chunk438
  · exact block45_chunk439

end PrimeComplete.A118478Certificate.ThresholdTree
