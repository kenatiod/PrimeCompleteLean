import PrimeComplete.A118478Certificate.Block51Chunk1384
import PrimeComplete.A118478Certificate.Block51Chunk1385
import PrimeComplete.A118478Certificate.Block51Chunk1386
import PrimeComplete.A118478Certificate.Block51Chunk1387
import PrimeComplete.A118478Certificate.Block51Chunk1388
import PrimeComplete.A118478Certificate.Block51Chunk1389
import PrimeComplete.A118478Certificate.Block51Chunk1390
import PrimeComplete.A118478Certificate.Block51Chunk1391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0173 : IndexChecks block51Primes (2^183) block51Pre block51Post 2768 2784 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2768 (2768+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1384
  · exact block51_chunk1385
  · exact block51_chunk1386
  · exact block51_chunk1387
  · exact block51_chunk1388
  · exact block51_chunk1389
  · exact block51_chunk1390
  · exact block51_chunk1391

end PrimeComplete.A118478Certificate.ThresholdTree
