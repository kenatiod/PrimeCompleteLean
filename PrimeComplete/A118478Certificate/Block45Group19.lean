import PrimeComplete.A118478Certificate.Block45Chunk152
import PrimeComplete.A118478Certificate.Block45Chunk153
import PrimeComplete.A118478Certificate.Block45Chunk154
import PrimeComplete.A118478Certificate.Block45Chunk155
import PrimeComplete.A118478Certificate.Block45Chunk156
import PrimeComplete.A118478Certificate.Block45Chunk157
import PrimeComplete.A118478Certificate.Block45Chunk158
import PrimeComplete.A118478Certificate.Block45Chunk159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group19 : IndexChecks block45Primes (2^162) block45Pre block45Post 608 640 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 608 (608+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk152
  · exact block45_chunk153
  · exact block45_chunk154
  · exact block45_chunk155
  · exact block45_chunk156
  · exact block45_chunk157
  · exact block45_chunk158
  · exact block45_chunk159

end PrimeComplete.A118478Certificate.ThresholdTree
