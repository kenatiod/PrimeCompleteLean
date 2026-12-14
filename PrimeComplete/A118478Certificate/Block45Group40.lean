import PrimeComplete.A118478Certificate.Block45Chunk320
import PrimeComplete.A118478Certificate.Block45Chunk321
import PrimeComplete.A118478Certificate.Block45Chunk322
import PrimeComplete.A118478Certificate.Block45Chunk323
import PrimeComplete.A118478Certificate.Block45Chunk324
import PrimeComplete.A118478Certificate.Block45Chunk325
import PrimeComplete.A118478Certificate.Block45Chunk326
import PrimeComplete.A118478Certificate.Block45Chunk327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group40 : IndexChecks block45Primes (2^162) block45Pre block45Post 1280 1312 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1280 (1280+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk320
  · exact block45_chunk321
  · exact block45_chunk322
  · exact block45_chunk323
  · exact block45_chunk324
  · exact block45_chunk325
  · exact block45_chunk326
  · exact block45_chunk327

end PrimeComplete.A118478Certificate.ThresholdTree
