import PrimeComplete.A118478Certificate.Block45Chunk416
import PrimeComplete.A118478Certificate.Block45Chunk417
import PrimeComplete.A118478Certificate.Block45Chunk418
import PrimeComplete.A118478Certificate.Block45Chunk419
import PrimeComplete.A118478Certificate.Block45Chunk420
import PrimeComplete.A118478Certificate.Block45Chunk421
import PrimeComplete.A118478Certificate.Block45Chunk422
import PrimeComplete.A118478Certificate.Block45Chunk423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group52 : IndexChecks block45Primes (2^162) block45Pre block45Post 1664 1696 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1664 (1664+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk416
  · exact block45_chunk417
  · exact block45_chunk418
  · exact block45_chunk419
  · exact block45_chunk420
  · exact block45_chunk421
  · exact block45_chunk422
  · exact block45_chunk423

end PrimeComplete.A118478Certificate.ThresholdTree
