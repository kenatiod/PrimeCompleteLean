import PrimeComplete.A118478Certificate.Block45Chunk464
import PrimeComplete.A118478Certificate.Block45Chunk465
import PrimeComplete.A118478Certificate.Block45Chunk466
import PrimeComplete.A118478Certificate.Block45Chunk467
import PrimeComplete.A118478Certificate.Block45Chunk468
import PrimeComplete.A118478Certificate.Block45Chunk469
import PrimeComplete.A118478Certificate.Block45Chunk470
import PrimeComplete.A118478Certificate.Block45Chunk471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group58 : IndexChecks block45Primes (2^162) block45Pre block45Post 1856 1888 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1856 (1856+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk464
  · exact block45_chunk465
  · exact block45_chunk466
  · exact block45_chunk467
  · exact block45_chunk468
  · exact block45_chunk469
  · exact block45_chunk470
  · exact block45_chunk471

end PrimeComplete.A118478Certificate.ThresholdTree
