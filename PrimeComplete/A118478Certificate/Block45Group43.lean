import PrimeComplete.A118478Certificate.Block45Chunk344
import PrimeComplete.A118478Certificate.Block45Chunk345
import PrimeComplete.A118478Certificate.Block45Chunk346
import PrimeComplete.A118478Certificate.Block45Chunk347
import PrimeComplete.A118478Certificate.Block45Chunk348
import PrimeComplete.A118478Certificate.Block45Chunk349
import PrimeComplete.A118478Certificate.Block45Chunk350
import PrimeComplete.A118478Certificate.Block45Chunk351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group43 : IndexChecks block45Primes (2^162) block45Pre block45Post 1376 1408 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1376 (1376+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk344
  · exact block45_chunk345
  · exact block45_chunk346
  · exact block45_chunk347
  · exact block45_chunk348
  · exact block45_chunk349
  · exact block45_chunk350
  · exact block45_chunk351

end PrimeComplete.A118478Certificate.ThresholdTree
