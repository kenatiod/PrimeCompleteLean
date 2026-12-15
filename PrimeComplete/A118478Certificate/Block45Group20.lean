import PrimeComplete.A118478Certificate.Block45Chunk160
import PrimeComplete.A118478Certificate.Block45Chunk161
import PrimeComplete.A118478Certificate.Block45Chunk162
import PrimeComplete.A118478Certificate.Block45Chunk163
import PrimeComplete.A118478Certificate.Block45Chunk164
import PrimeComplete.A118478Certificate.Block45Chunk165
import PrimeComplete.A118478Certificate.Block45Chunk166
import PrimeComplete.A118478Certificate.Block45Chunk167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group20 : IndexChecks block45Primes (2^162) block45Pre block45Post 640 672 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 640 (640+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk160
  · exact block45_chunk161
  · exact block45_chunk162
  · exact block45_chunk163
  · exact block45_chunk164
  · exact block45_chunk165
  · exact block45_chunk166
  · exact block45_chunk167

end PrimeComplete.A118478Certificate.ThresholdTree
