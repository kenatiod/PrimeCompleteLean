import PrimeComplete.A118478Certificate.Block45Chunk368
import PrimeComplete.A118478Certificate.Block45Chunk369
import PrimeComplete.A118478Certificate.Block45Chunk370
import PrimeComplete.A118478Certificate.Block45Chunk371
import PrimeComplete.A118478Certificate.Block45Chunk372
import PrimeComplete.A118478Certificate.Block45Chunk373
import PrimeComplete.A118478Certificate.Block45Chunk374
import PrimeComplete.A118478Certificate.Block45Chunk375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group46 : IndexChecks block45Primes (2^162) block45Pre block45Post 1472 1504 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1472 (1472+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk368
  · exact block45_chunk369
  · exact block45_chunk370
  · exact block45_chunk371
  · exact block45_chunk372
  · exact block45_chunk373
  · exact block45_chunk374
  · exact block45_chunk375

end PrimeComplete.A118478Certificate.ThresholdTree
