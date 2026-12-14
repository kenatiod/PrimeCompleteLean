import PrimeComplete.A118478Certificate.Block45Chunk312
import PrimeComplete.A118478Certificate.Block45Chunk313
import PrimeComplete.A118478Certificate.Block45Chunk314
import PrimeComplete.A118478Certificate.Block45Chunk315
import PrimeComplete.A118478Certificate.Block45Chunk316
import PrimeComplete.A118478Certificate.Block45Chunk317
import PrimeComplete.A118478Certificate.Block45Chunk318
import PrimeComplete.A118478Certificate.Block45Chunk319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group39 : IndexChecks block45Primes (2^162) block45Pre block45Post 1248 1280 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1248 (1248+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk312
  · exact block45_chunk313
  · exact block45_chunk314
  · exact block45_chunk315
  · exact block45_chunk316
  · exact block45_chunk317
  · exact block45_chunk318
  · exact block45_chunk319

end PrimeComplete.A118478Certificate.ThresholdTree
