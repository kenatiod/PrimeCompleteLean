import PrimeComplete.A118478Certificate.Block51Chunk1368
import PrimeComplete.A118478Certificate.Block51Chunk1369
import PrimeComplete.A118478Certificate.Block51Chunk1370
import PrimeComplete.A118478Certificate.Block51Chunk1371
import PrimeComplete.A118478Certificate.Block51Chunk1372
import PrimeComplete.A118478Certificate.Block51Chunk1373
import PrimeComplete.A118478Certificate.Block51Chunk1374
import PrimeComplete.A118478Certificate.Block51Chunk1375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0171 : IndexChecks block51Primes (2^183) block51Pre block51Post 2736 2752 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2736 (2736+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1368
  · exact block51_chunk1369
  · exact block51_chunk1370
  · exact block51_chunk1371
  · exact block51_chunk1372
  · exact block51_chunk1373
  · exact block51_chunk1374
  · exact block51_chunk1375

end PrimeComplete.A118478Certificate.ThresholdTree
