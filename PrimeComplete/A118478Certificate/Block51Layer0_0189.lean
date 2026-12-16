import PrimeComplete.A118478Certificate.Block51Chunk1512
import PrimeComplete.A118478Certificate.Block51Chunk1513
import PrimeComplete.A118478Certificate.Block51Chunk1514
import PrimeComplete.A118478Certificate.Block51Chunk1515
import PrimeComplete.A118478Certificate.Block51Chunk1516
import PrimeComplete.A118478Certificate.Block51Chunk1517
import PrimeComplete.A118478Certificate.Block51Chunk1518
import PrimeComplete.A118478Certificate.Block51Chunk1519

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0189 : IndexChecks block51Primes (2^183) block51Pre block51Post 3024 3040 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3024 (3024+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1512
  · exact block51_chunk1513
  · exact block51_chunk1514
  · exact block51_chunk1515
  · exact block51_chunk1516
  · exact block51_chunk1517
  · exact block51_chunk1518
  · exact block51_chunk1519

end PrimeComplete.A118478Certificate.ThresholdTree
