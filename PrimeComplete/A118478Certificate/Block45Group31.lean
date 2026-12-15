import PrimeComplete.A118478Certificate.Block45Chunk248
import PrimeComplete.A118478Certificate.Block45Chunk249
import PrimeComplete.A118478Certificate.Block45Chunk250
import PrimeComplete.A118478Certificate.Block45Chunk251
import PrimeComplete.A118478Certificate.Block45Chunk252
import PrimeComplete.A118478Certificate.Block45Chunk253
import PrimeComplete.A118478Certificate.Block45Chunk254
import PrimeComplete.A118478Certificate.Block45Chunk255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group31 : IndexChecks block45Primes (2^162) block45Pre block45Post 992 1024 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 992 (992+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk248
  · exact block45_chunk249
  · exact block45_chunk250
  · exact block45_chunk251
  · exact block45_chunk252
  · exact block45_chunk253
  · exact block45_chunk254
  · exact block45_chunk255

end PrimeComplete.A118478Certificate.ThresholdTree
