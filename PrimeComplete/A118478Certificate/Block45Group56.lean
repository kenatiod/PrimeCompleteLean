import PrimeComplete.A118478Certificate.Block45Chunk448
import PrimeComplete.A118478Certificate.Block45Chunk449
import PrimeComplete.A118478Certificate.Block45Chunk450
import PrimeComplete.A118478Certificate.Block45Chunk451
import PrimeComplete.A118478Certificate.Block45Chunk452
import PrimeComplete.A118478Certificate.Block45Chunk453
import PrimeComplete.A118478Certificate.Block45Chunk454
import PrimeComplete.A118478Certificate.Block45Chunk455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group56 : IndexChecks block45Primes (2^162) block45Pre block45Post 1792 1824 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1792 (1792+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk448
  · exact block45_chunk449
  · exact block45_chunk450
  · exact block45_chunk451
  · exact block45_chunk452
  · exact block45_chunk453
  · exact block45_chunk454
  · exact block45_chunk455

end PrimeComplete.A118478Certificate.ThresholdTree
