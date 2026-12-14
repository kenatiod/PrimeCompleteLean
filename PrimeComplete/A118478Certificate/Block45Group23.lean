import PrimeComplete.A118478Certificate.Block45Chunk184
import PrimeComplete.A118478Certificate.Block45Chunk185
import PrimeComplete.A118478Certificate.Block45Chunk186
import PrimeComplete.A118478Certificate.Block45Chunk187
import PrimeComplete.A118478Certificate.Block45Chunk188
import PrimeComplete.A118478Certificate.Block45Chunk189
import PrimeComplete.A118478Certificate.Block45Chunk190
import PrimeComplete.A118478Certificate.Block45Chunk191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group23 : IndexChecks block45Primes (2^162) block45Pre block45Post 736 768 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 736 (736+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk184
  · exact block45_chunk185
  · exact block45_chunk186
  · exact block45_chunk187
  · exact block45_chunk188
  · exact block45_chunk189
  · exact block45_chunk190
  · exact block45_chunk191

end PrimeComplete.A118478Certificate.ThresholdTree
