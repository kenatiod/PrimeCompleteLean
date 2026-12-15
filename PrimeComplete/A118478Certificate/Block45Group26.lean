import PrimeComplete.A118478Certificate.Block45Chunk208
import PrimeComplete.A118478Certificate.Block45Chunk209
import PrimeComplete.A118478Certificate.Block45Chunk210
import PrimeComplete.A118478Certificate.Block45Chunk211
import PrimeComplete.A118478Certificate.Block45Chunk212
import PrimeComplete.A118478Certificate.Block45Chunk213
import PrimeComplete.A118478Certificate.Block45Chunk214
import PrimeComplete.A118478Certificate.Block45Chunk215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group26 : IndexChecks block45Primes (2^162) block45Pre block45Post 832 864 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 832 (832+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk208
  · exact block45_chunk209
  · exact block45_chunk210
  · exact block45_chunk211
  · exact block45_chunk212
  · exact block45_chunk213
  · exact block45_chunk214
  · exact block45_chunk215

end PrimeComplete.A118478Certificate.ThresholdTree
