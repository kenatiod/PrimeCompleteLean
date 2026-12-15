import PrimeComplete.A118478Certificate.Block45Chunk360
import PrimeComplete.A118478Certificate.Block45Chunk361
import PrimeComplete.A118478Certificate.Block45Chunk362
import PrimeComplete.A118478Certificate.Block45Chunk363
import PrimeComplete.A118478Certificate.Block45Chunk364
import PrimeComplete.A118478Certificate.Block45Chunk365
import PrimeComplete.A118478Certificate.Block45Chunk366
import PrimeComplete.A118478Certificate.Block45Chunk367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group45 : IndexChecks block45Primes (2^162) block45Pre block45Post 1440 1472 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1440 (1440+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk360
  · exact block45_chunk361
  · exact block45_chunk362
  · exact block45_chunk363
  · exact block45_chunk364
  · exact block45_chunk365
  · exact block45_chunk366
  · exact block45_chunk367

end PrimeComplete.A118478Certificate.ThresholdTree
