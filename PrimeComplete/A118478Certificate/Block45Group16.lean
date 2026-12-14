import PrimeComplete.A118478Certificate.Block45Chunk128
import PrimeComplete.A118478Certificate.Block45Chunk129
import PrimeComplete.A118478Certificate.Block45Chunk130
import PrimeComplete.A118478Certificate.Block45Chunk131
import PrimeComplete.A118478Certificate.Block45Chunk132
import PrimeComplete.A118478Certificate.Block45Chunk133
import PrimeComplete.A118478Certificate.Block45Chunk134
import PrimeComplete.A118478Certificate.Block45Chunk135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group16 : IndexChecks block45Primes (2^162) block45Pre block45Post 512 544 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 512 (512+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk128
  · exact block45_chunk129
  · exact block45_chunk130
  · exact block45_chunk131
  · exact block45_chunk132
  · exact block45_chunk133
  · exact block45_chunk134
  · exact block45_chunk135

end PrimeComplete.A118478Certificate.ThresholdTree
