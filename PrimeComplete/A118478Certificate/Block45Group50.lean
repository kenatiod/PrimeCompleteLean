import PrimeComplete.A118478Certificate.Block45Chunk400
import PrimeComplete.A118478Certificate.Block45Chunk401
import PrimeComplete.A118478Certificate.Block45Chunk402
import PrimeComplete.A118478Certificate.Block45Chunk403
import PrimeComplete.A118478Certificate.Block45Chunk404
import PrimeComplete.A118478Certificate.Block45Chunk405
import PrimeComplete.A118478Certificate.Block45Chunk406
import PrimeComplete.A118478Certificate.Block45Chunk407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group50 : IndexChecks block45Primes (2^162) block45Pre block45Post 1600 1632 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1600 (1600+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk400
  · exact block45_chunk401
  · exact block45_chunk402
  · exact block45_chunk403
  · exact block45_chunk404
  · exact block45_chunk405
  · exact block45_chunk406
  · exact block45_chunk407

end PrimeComplete.A118478Certificate.ThresholdTree
