import PrimeComplete.A118478Certificate.Block45Chunk256
import PrimeComplete.A118478Certificate.Block45Chunk257
import PrimeComplete.A118478Certificate.Block45Chunk258
import PrimeComplete.A118478Certificate.Block45Chunk259
import PrimeComplete.A118478Certificate.Block45Chunk260
import PrimeComplete.A118478Certificate.Block45Chunk261
import PrimeComplete.A118478Certificate.Block45Chunk262
import PrimeComplete.A118478Certificate.Block45Chunk263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group32 : IndexChecks block45Primes (2^162) block45Pre block45Post 1024 1056 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1024 (1024+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk256
  · exact block45_chunk257
  · exact block45_chunk258
  · exact block45_chunk259
  · exact block45_chunk260
  · exact block45_chunk261
  · exact block45_chunk262
  · exact block45_chunk263

end PrimeComplete.A118478Certificate.ThresholdTree
