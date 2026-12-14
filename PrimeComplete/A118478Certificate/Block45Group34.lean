import PrimeComplete.A118478Certificate.Block45Chunk272
import PrimeComplete.A118478Certificate.Block45Chunk273
import PrimeComplete.A118478Certificate.Block45Chunk274
import PrimeComplete.A118478Certificate.Block45Chunk275
import PrimeComplete.A118478Certificate.Block45Chunk276
import PrimeComplete.A118478Certificate.Block45Chunk277
import PrimeComplete.A118478Certificate.Block45Chunk278
import PrimeComplete.A118478Certificate.Block45Chunk279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group34 : IndexChecks block45Primes (2^162) block45Pre block45Post 1088 1120 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1088 (1088+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk272
  · exact block45_chunk273
  · exact block45_chunk274
  · exact block45_chunk275
  · exact block45_chunk276
  · exact block45_chunk277
  · exact block45_chunk278
  · exact block45_chunk279

end PrimeComplete.A118478Certificate.ThresholdTree
