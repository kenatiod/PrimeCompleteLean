import PrimeComplete.A118478Certificate.Block45Chunk080
import PrimeComplete.A118478Certificate.Block45Chunk081
import PrimeComplete.A118478Certificate.Block45Chunk082
import PrimeComplete.A118478Certificate.Block45Chunk083
import PrimeComplete.A118478Certificate.Block45Chunk084
import PrimeComplete.A118478Certificate.Block45Chunk085
import PrimeComplete.A118478Certificate.Block45Chunk086
import PrimeComplete.A118478Certificate.Block45Chunk087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group10 : IndexChecks block45Primes (2^162) block45Pre block45Post 320 352 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 320 (320+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk080
  · exact block45_chunk081
  · exact block45_chunk082
  · exact block45_chunk083
  · exact block45_chunk084
  · exact block45_chunk085
  · exact block45_chunk086
  · exact block45_chunk087

end PrimeComplete.A118478Certificate.ThresholdTree
