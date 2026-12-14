import PrimeComplete.A118478Certificate.Block45Chunk352
import PrimeComplete.A118478Certificate.Block45Chunk353
import PrimeComplete.A118478Certificate.Block45Chunk354
import PrimeComplete.A118478Certificate.Block45Chunk355
import PrimeComplete.A118478Certificate.Block45Chunk356
import PrimeComplete.A118478Certificate.Block45Chunk357
import PrimeComplete.A118478Certificate.Block45Chunk358
import PrimeComplete.A118478Certificate.Block45Chunk359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group44 : IndexChecks block45Primes (2^162) block45Pre block45Post 1408 1440 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1408 (1408+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk352
  · exact block45_chunk353
  · exact block45_chunk354
  · exact block45_chunk355
  · exact block45_chunk356
  · exact block45_chunk357
  · exact block45_chunk358
  · exact block45_chunk359

end PrimeComplete.A118478Certificate.ThresholdTree
