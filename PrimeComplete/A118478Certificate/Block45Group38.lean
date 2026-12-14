import PrimeComplete.A118478Certificate.Block45Chunk304
import PrimeComplete.A118478Certificate.Block45Chunk305
import PrimeComplete.A118478Certificate.Block45Chunk306
import PrimeComplete.A118478Certificate.Block45Chunk307
import PrimeComplete.A118478Certificate.Block45Chunk308
import PrimeComplete.A118478Certificate.Block45Chunk309
import PrimeComplete.A118478Certificate.Block45Chunk310
import PrimeComplete.A118478Certificate.Block45Chunk311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group38 : IndexChecks block45Primes (2^162) block45Pre block45Post 1216 1248 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1216 (1216+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk304
  · exact block45_chunk305
  · exact block45_chunk306
  · exact block45_chunk307
  · exact block45_chunk308
  · exact block45_chunk309
  · exact block45_chunk310
  · exact block45_chunk311

end PrimeComplete.A118478Certificate.ThresholdTree
