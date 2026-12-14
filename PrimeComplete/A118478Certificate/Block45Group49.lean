import PrimeComplete.A118478Certificate.Block45Chunk392
import PrimeComplete.A118478Certificate.Block45Chunk393
import PrimeComplete.A118478Certificate.Block45Chunk394
import PrimeComplete.A118478Certificate.Block45Chunk395
import PrimeComplete.A118478Certificate.Block45Chunk396
import PrimeComplete.A118478Certificate.Block45Chunk397
import PrimeComplete.A118478Certificate.Block45Chunk398
import PrimeComplete.A118478Certificate.Block45Chunk399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group49 : IndexChecks block45Primes (2^162) block45Pre block45Post 1568 1600 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1568 (1568+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk392
  · exact block45_chunk393
  · exact block45_chunk394
  · exact block45_chunk395
  · exact block45_chunk396
  · exact block45_chunk397
  · exact block45_chunk398
  · exact block45_chunk399

end PrimeComplete.A118478Certificate.ThresholdTree
