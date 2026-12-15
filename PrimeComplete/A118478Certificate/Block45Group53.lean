import PrimeComplete.A118478Certificate.Block45Chunk424
import PrimeComplete.A118478Certificate.Block45Chunk425
import PrimeComplete.A118478Certificate.Block45Chunk426
import PrimeComplete.A118478Certificate.Block45Chunk427
import PrimeComplete.A118478Certificate.Block45Chunk428
import PrimeComplete.A118478Certificate.Block45Chunk429
import PrimeComplete.A118478Certificate.Block45Chunk430
import PrimeComplete.A118478Certificate.Block45Chunk431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group53 : IndexChecks block45Primes (2^162) block45Pre block45Post 1696 1728 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1696 (1696+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk424
  · exact block45_chunk425
  · exact block45_chunk426
  · exact block45_chunk427
  · exact block45_chunk428
  · exact block45_chunk429
  · exact block45_chunk430
  · exact block45_chunk431

end PrimeComplete.A118478Certificate.ThresholdTree
