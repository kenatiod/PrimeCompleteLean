import PrimeComplete.A118478Certificate.Block45Chunk240
import PrimeComplete.A118478Certificate.Block45Chunk241
import PrimeComplete.A118478Certificate.Block45Chunk242
import PrimeComplete.A118478Certificate.Block45Chunk243
import PrimeComplete.A118478Certificate.Block45Chunk244
import PrimeComplete.A118478Certificate.Block45Chunk245
import PrimeComplete.A118478Certificate.Block45Chunk246
import PrimeComplete.A118478Certificate.Block45Chunk247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group30 : IndexChecks block45Primes (2^162) block45Pre block45Post 960 992 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 960 (960+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk240
  · exact block45_chunk241
  · exact block45_chunk242
  · exact block45_chunk243
  · exact block45_chunk244
  · exact block45_chunk245
  · exact block45_chunk246
  · exact block45_chunk247

end PrimeComplete.A118478Certificate.ThresholdTree
