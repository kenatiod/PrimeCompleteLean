import PrimeComplete.A118478Certificate.Block45Chunk200
import PrimeComplete.A118478Certificate.Block45Chunk201
import PrimeComplete.A118478Certificate.Block45Chunk202
import PrimeComplete.A118478Certificate.Block45Chunk203
import PrimeComplete.A118478Certificate.Block45Chunk204
import PrimeComplete.A118478Certificate.Block45Chunk205
import PrimeComplete.A118478Certificate.Block45Chunk206
import PrimeComplete.A118478Certificate.Block45Chunk207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group25 : IndexChecks block45Primes (2^162) block45Pre block45Post 800 832 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 800 (800+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk200
  · exact block45_chunk201
  · exact block45_chunk202
  · exact block45_chunk203
  · exact block45_chunk204
  · exact block45_chunk205
  · exact block45_chunk206
  · exact block45_chunk207

end PrimeComplete.A118478Certificate.ThresholdTree
