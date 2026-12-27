import PrimeComplete.A118478Certificate.Block51Chunk1576
import PrimeComplete.A118478Certificate.Block51Chunk1577
import PrimeComplete.A118478Certificate.Block51Chunk1578
import PrimeComplete.A118478Certificate.Block51Chunk1579
import PrimeComplete.A118478Certificate.Block51Chunk1580
import PrimeComplete.A118478Certificate.Block51Chunk1581
import PrimeComplete.A118478Certificate.Block51Chunk1582
import PrimeComplete.A118478Certificate.Block51Chunk1583

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0197 : IndexChecks block51Primes (2^183) block51Pre block51Post 3152 3168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3152 (3152+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1576
  · exact block51_chunk1577
  · exact block51_chunk1578
  · exact block51_chunk1579
  · exact block51_chunk1580
  · exact block51_chunk1581
  · exact block51_chunk1582
  · exact block51_chunk1583

end PrimeComplete.A118478Certificate.ThresholdTree
