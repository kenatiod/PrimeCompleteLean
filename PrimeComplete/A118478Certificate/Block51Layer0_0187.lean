import PrimeComplete.A118478Certificate.Block51Chunk1496
import PrimeComplete.A118478Certificate.Block51Chunk1497
import PrimeComplete.A118478Certificate.Block51Chunk1498
import PrimeComplete.A118478Certificate.Block51Chunk1499
import PrimeComplete.A118478Certificate.Block51Chunk1500
import PrimeComplete.A118478Certificate.Block51Chunk1501
import PrimeComplete.A118478Certificate.Block51Chunk1502
import PrimeComplete.A118478Certificate.Block51Chunk1503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0187 : IndexChecks block51Primes (2^183) block51Pre block51Post 2992 3008 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2992 (2992+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1496
  · exact block51_chunk1497
  · exact block51_chunk1498
  · exact block51_chunk1499
  · exact block51_chunk1500
  · exact block51_chunk1501
  · exact block51_chunk1502
  · exact block51_chunk1503

end PrimeComplete.A118478Certificate.ThresholdTree
