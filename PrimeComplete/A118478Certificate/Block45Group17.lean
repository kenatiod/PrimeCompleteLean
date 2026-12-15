import PrimeComplete.A118478Certificate.Block45Chunk136
import PrimeComplete.A118478Certificate.Block45Chunk137
import PrimeComplete.A118478Certificate.Block45Chunk138
import PrimeComplete.A118478Certificate.Block45Chunk139
import PrimeComplete.A118478Certificate.Block45Chunk140
import PrimeComplete.A118478Certificate.Block45Chunk141
import PrimeComplete.A118478Certificate.Block45Chunk142
import PrimeComplete.A118478Certificate.Block45Chunk143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group17 : IndexChecks block45Primes (2^162) block45Pre block45Post 544 576 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 544 (544+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk136
  · exact block45_chunk137
  · exact block45_chunk138
  · exact block45_chunk139
  · exact block45_chunk140
  · exact block45_chunk141
  · exact block45_chunk142
  · exact block45_chunk143

end PrimeComplete.A118478Certificate.ThresholdTree
