import PrimeComplete.A118478Certificate.Block51Chunk1648
import PrimeComplete.A118478Certificate.Block51Chunk1649
import PrimeComplete.A118478Certificate.Block51Chunk1650
import PrimeComplete.A118478Certificate.Block51Chunk1651
import PrimeComplete.A118478Certificate.Block51Chunk1652
import PrimeComplete.A118478Certificate.Block51Chunk1653
import PrimeComplete.A118478Certificate.Block51Chunk1654
import PrimeComplete.A118478Certificate.Block51Chunk1655

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0206 : IndexChecks block51Primes (2^183) block51Pre block51Post 3296 3312 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3296 (3296+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1648
  · exact block51_chunk1649
  · exact block51_chunk1650
  · exact block51_chunk1651
  · exact block51_chunk1652
  · exact block51_chunk1653
  · exact block51_chunk1654
  · exact block51_chunk1655

end PrimeComplete.A118478Certificate.ThresholdTree
