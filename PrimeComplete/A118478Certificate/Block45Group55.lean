import PrimeComplete.A118478Certificate.Block45Chunk440
import PrimeComplete.A118478Certificate.Block45Chunk441
import PrimeComplete.A118478Certificate.Block45Chunk442
import PrimeComplete.A118478Certificate.Block45Chunk443
import PrimeComplete.A118478Certificate.Block45Chunk444
import PrimeComplete.A118478Certificate.Block45Chunk445
import PrimeComplete.A118478Certificate.Block45Chunk446
import PrimeComplete.A118478Certificate.Block45Chunk447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group55 : IndexChecks block45Primes (2^162) block45Pre block45Post 1760 1792 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1760 (1760+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk440
  · exact block45_chunk441
  · exact block45_chunk442
  · exact block45_chunk443
  · exact block45_chunk444
  · exact block45_chunk445
  · exact block45_chunk446
  · exact block45_chunk447

end PrimeComplete.A118478Certificate.ThresholdTree
