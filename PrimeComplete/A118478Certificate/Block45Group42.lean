import PrimeComplete.A118478Certificate.Block45Chunk336
import PrimeComplete.A118478Certificate.Block45Chunk337
import PrimeComplete.A118478Certificate.Block45Chunk338
import PrimeComplete.A118478Certificate.Block45Chunk339
import PrimeComplete.A118478Certificate.Block45Chunk340
import PrimeComplete.A118478Certificate.Block45Chunk341
import PrimeComplete.A118478Certificate.Block45Chunk342
import PrimeComplete.A118478Certificate.Block45Chunk343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group42 : IndexChecks block45Primes (2^162) block45Pre block45Post 1344 1376 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1344 (1344+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk336
  · exact block45_chunk337
  · exact block45_chunk338
  · exact block45_chunk339
  · exact block45_chunk340
  · exact block45_chunk341
  · exact block45_chunk342
  · exact block45_chunk343

end PrimeComplete.A118478Certificate.ThresholdTree
