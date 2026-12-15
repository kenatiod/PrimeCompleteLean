import PrimeComplete.A118478Certificate.Block45Chunk408
import PrimeComplete.A118478Certificate.Block45Chunk409
import PrimeComplete.A118478Certificate.Block45Chunk410
import PrimeComplete.A118478Certificate.Block45Chunk411
import PrimeComplete.A118478Certificate.Block45Chunk412
import PrimeComplete.A118478Certificate.Block45Chunk413
import PrimeComplete.A118478Certificate.Block45Chunk414
import PrimeComplete.A118478Certificate.Block45Chunk415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group51 : IndexChecks block45Primes (2^162) block45Pre block45Post 1632 1664 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1632 (1632+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk408
  · exact block45_chunk409
  · exact block45_chunk410
  · exact block45_chunk411
  · exact block45_chunk412
  · exact block45_chunk413
  · exact block45_chunk414
  · exact block45_chunk415

end PrimeComplete.A118478Certificate.ThresholdTree
