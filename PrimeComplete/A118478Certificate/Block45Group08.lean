import PrimeComplete.A118478Certificate.Block45Chunk064
import PrimeComplete.A118478Certificate.Block45Chunk065
import PrimeComplete.A118478Certificate.Block45Chunk066
import PrimeComplete.A118478Certificate.Block45Chunk067
import PrimeComplete.A118478Certificate.Block45Chunk068
import PrimeComplete.A118478Certificate.Block45Chunk069
import PrimeComplete.A118478Certificate.Block45Chunk070
import PrimeComplete.A118478Certificate.Block45Chunk071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group08 : IndexChecks block45Primes (2^162) block45Pre block45Post 256 288 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 256 (256+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk064
  · exact block45_chunk065
  · exact block45_chunk066
  · exact block45_chunk067
  · exact block45_chunk068
  · exact block45_chunk069
  · exact block45_chunk070
  · exact block45_chunk071

end PrimeComplete.A118478Certificate.ThresholdTree
