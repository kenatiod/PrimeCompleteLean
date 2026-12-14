import PrimeComplete.A118478Certificate.Block45Chunk216
import PrimeComplete.A118478Certificate.Block45Chunk217
import PrimeComplete.A118478Certificate.Block45Chunk218
import PrimeComplete.A118478Certificate.Block45Chunk219
import PrimeComplete.A118478Certificate.Block45Chunk220
import PrimeComplete.A118478Certificate.Block45Chunk221
import PrimeComplete.A118478Certificate.Block45Chunk222
import PrimeComplete.A118478Certificate.Block45Chunk223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group27 : IndexChecks block45Primes (2^162) block45Pre block45Post 864 896 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 864 (864+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk216
  · exact block45_chunk217
  · exact block45_chunk218
  · exact block45_chunk219
  · exact block45_chunk220
  · exact block45_chunk221
  · exact block45_chunk222
  · exact block45_chunk223

end PrimeComplete.A118478Certificate.ThresholdTree
