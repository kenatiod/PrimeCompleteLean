import PrimeComplete.A118478Certificate.Block51Chunk1616
import PrimeComplete.A118478Certificate.Block51Chunk1617
import PrimeComplete.A118478Certificate.Block51Chunk1618
import PrimeComplete.A118478Certificate.Block51Chunk1619
import PrimeComplete.A118478Certificate.Block51Chunk1620
import PrimeComplete.A118478Certificate.Block51Chunk1621
import PrimeComplete.A118478Certificate.Block51Chunk1622
import PrimeComplete.A118478Certificate.Block51Chunk1623

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0202 : IndexChecks block51Primes (2^183) block51Pre block51Post 3232 3248 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3232 (3232+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1616
  · exact block51_chunk1617
  · exact block51_chunk1618
  · exact block51_chunk1619
  · exact block51_chunk1620
  · exact block51_chunk1621
  · exact block51_chunk1622
  · exact block51_chunk1623

end PrimeComplete.A118478Certificate.ThresholdTree
