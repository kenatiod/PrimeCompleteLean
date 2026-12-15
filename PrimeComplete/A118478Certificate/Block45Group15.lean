import PrimeComplete.A118478Certificate.Block45Chunk120
import PrimeComplete.A118478Certificate.Block45Chunk121
import PrimeComplete.A118478Certificate.Block45Chunk122
import PrimeComplete.A118478Certificate.Block45Chunk123
import PrimeComplete.A118478Certificate.Block45Chunk124
import PrimeComplete.A118478Certificate.Block45Chunk125
import PrimeComplete.A118478Certificate.Block45Chunk126
import PrimeComplete.A118478Certificate.Block45Chunk127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group15 : IndexChecks block45Primes (2^162) block45Pre block45Post 480 512 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 480 (480+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk120
  · exact block45_chunk121
  · exact block45_chunk122
  · exact block45_chunk123
  · exact block45_chunk124
  · exact block45_chunk125
  · exact block45_chunk126
  · exact block45_chunk127

end PrimeComplete.A118478Certificate.ThresholdTree
