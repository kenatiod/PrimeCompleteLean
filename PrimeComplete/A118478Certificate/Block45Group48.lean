import PrimeComplete.A118478Certificate.Block45Chunk384
import PrimeComplete.A118478Certificate.Block45Chunk385
import PrimeComplete.A118478Certificate.Block45Chunk386
import PrimeComplete.A118478Certificate.Block45Chunk387
import PrimeComplete.A118478Certificate.Block45Chunk388
import PrimeComplete.A118478Certificate.Block45Chunk389
import PrimeComplete.A118478Certificate.Block45Chunk390
import PrimeComplete.A118478Certificate.Block45Chunk391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group48 : IndexChecks block45Primes (2^162) block45Pre block45Post 1536 1568 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1536 (1536+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk384
  · exact block45_chunk385
  · exact block45_chunk386
  · exact block45_chunk387
  · exact block45_chunk388
  · exact block45_chunk389
  · exact block45_chunk390
  · exact block45_chunk391

end PrimeComplete.A118478Certificate.ThresholdTree
