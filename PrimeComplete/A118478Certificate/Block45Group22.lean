import PrimeComplete.A118478Certificate.Block45Chunk176
import PrimeComplete.A118478Certificate.Block45Chunk177
import PrimeComplete.A118478Certificate.Block45Chunk178
import PrimeComplete.A118478Certificate.Block45Chunk179
import PrimeComplete.A118478Certificate.Block45Chunk180
import PrimeComplete.A118478Certificate.Block45Chunk181
import PrimeComplete.A118478Certificate.Block45Chunk182
import PrimeComplete.A118478Certificate.Block45Chunk183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group22 : IndexChecks block45Primes (2^162) block45Pre block45Post 704 736 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 704 (704+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk176
  · exact block45_chunk177
  · exact block45_chunk178
  · exact block45_chunk179
  · exact block45_chunk180
  · exact block45_chunk181
  · exact block45_chunk182
  · exact block45_chunk183

end PrimeComplete.A118478Certificate.ThresholdTree
