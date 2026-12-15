import PrimeComplete.A118478Certificate.Block45Chunk224
import PrimeComplete.A118478Certificate.Block45Chunk225
import PrimeComplete.A118478Certificate.Block45Chunk226
import PrimeComplete.A118478Certificate.Block45Chunk227
import PrimeComplete.A118478Certificate.Block45Chunk228
import PrimeComplete.A118478Certificate.Block45Chunk229
import PrimeComplete.A118478Certificate.Block45Chunk230
import PrimeComplete.A118478Certificate.Block45Chunk231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group28 : IndexChecks block45Primes (2^162) block45Pre block45Post 896 928 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 896 (896+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk224
  · exact block45_chunk225
  · exact block45_chunk226
  · exact block45_chunk227
  · exact block45_chunk228
  · exact block45_chunk229
  · exact block45_chunk230
  · exact block45_chunk231

end PrimeComplete.A118478Certificate.ThresholdTree
