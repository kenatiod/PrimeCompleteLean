import PrimeComplete.A118478Certificate.Block45Chunk232
import PrimeComplete.A118478Certificate.Block45Chunk233
import PrimeComplete.A118478Certificate.Block45Chunk234
import PrimeComplete.A118478Certificate.Block45Chunk235
import PrimeComplete.A118478Certificate.Block45Chunk236
import PrimeComplete.A118478Certificate.Block45Chunk237
import PrimeComplete.A118478Certificate.Block45Chunk238
import PrimeComplete.A118478Certificate.Block45Chunk239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group29 : IndexChecks block45Primes (2^162) block45Pre block45Post 928 960 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 928 (928+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk232
  · exact block45_chunk233
  · exact block45_chunk234
  · exact block45_chunk235
  · exact block45_chunk236
  · exact block45_chunk237
  · exact block45_chunk238
  · exact block45_chunk239

end PrimeComplete.A118478Certificate.ThresholdTree
