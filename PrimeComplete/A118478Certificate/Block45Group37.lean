import PrimeComplete.A118478Certificate.Block45Chunk296
import PrimeComplete.A118478Certificate.Block45Chunk297
import PrimeComplete.A118478Certificate.Block45Chunk298
import PrimeComplete.A118478Certificate.Block45Chunk299
import PrimeComplete.A118478Certificate.Block45Chunk300
import PrimeComplete.A118478Certificate.Block45Chunk301
import PrimeComplete.A118478Certificate.Block45Chunk302
import PrimeComplete.A118478Certificate.Block45Chunk303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group37 : IndexChecks block45Primes (2^162) block45Pre block45Post 1184 1216 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1184 (1184+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk296
  · exact block45_chunk297
  · exact block45_chunk298
  · exact block45_chunk299
  · exact block45_chunk300
  · exact block45_chunk301
  · exact block45_chunk302
  · exact block45_chunk303

end PrimeComplete.A118478Certificate.ThresholdTree
