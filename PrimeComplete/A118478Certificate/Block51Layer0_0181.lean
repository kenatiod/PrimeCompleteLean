import PrimeComplete.A118478Certificate.Block51Chunk1448
import PrimeComplete.A118478Certificate.Block51Chunk1449
import PrimeComplete.A118478Certificate.Block51Chunk1450
import PrimeComplete.A118478Certificate.Block51Chunk1451
import PrimeComplete.A118478Certificate.Block51Chunk1452
import PrimeComplete.A118478Certificate.Block51Chunk1453
import PrimeComplete.A118478Certificate.Block51Chunk1454
import PrimeComplete.A118478Certificate.Block51Chunk1455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0181 : IndexChecks block51Primes (2^183) block51Pre block51Post 2896 2912 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2896 (2896+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1448
  · exact block51_chunk1449
  · exact block51_chunk1450
  · exact block51_chunk1451
  · exact block51_chunk1452
  · exact block51_chunk1453
  · exact block51_chunk1454
  · exact block51_chunk1455

end PrimeComplete.A118478Certificate.ThresholdTree
