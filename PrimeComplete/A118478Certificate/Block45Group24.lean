import PrimeComplete.A118478Certificate.Block45Chunk192
import PrimeComplete.A118478Certificate.Block45Chunk193
import PrimeComplete.A118478Certificate.Block45Chunk194
import PrimeComplete.A118478Certificate.Block45Chunk195
import PrimeComplete.A118478Certificate.Block45Chunk196
import PrimeComplete.A118478Certificate.Block45Chunk197
import PrimeComplete.A118478Certificate.Block45Chunk198
import PrimeComplete.A118478Certificate.Block45Chunk199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group24 : IndexChecks block45Primes (2^162) block45Pre block45Post 768 800 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 768 (768+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk192
  · exact block45_chunk193
  · exact block45_chunk194
  · exact block45_chunk195
  · exact block45_chunk196
  · exact block45_chunk197
  · exact block45_chunk198
  · exact block45_chunk199

end PrimeComplete.A118478Certificate.ThresholdTree
