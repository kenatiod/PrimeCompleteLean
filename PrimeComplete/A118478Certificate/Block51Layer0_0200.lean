import PrimeComplete.A118478Certificate.Block51Chunk1600
import PrimeComplete.A118478Certificate.Block51Chunk1601
import PrimeComplete.A118478Certificate.Block51Chunk1602
import PrimeComplete.A118478Certificate.Block51Chunk1603
import PrimeComplete.A118478Certificate.Block51Chunk1604
import PrimeComplete.A118478Certificate.Block51Chunk1605
import PrimeComplete.A118478Certificate.Block51Chunk1606
import PrimeComplete.A118478Certificate.Block51Chunk1607

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0200 : IndexChecks block51Primes (2^183) block51Pre block51Post 3200 3216 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3200 (3200+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1600
  · exact block51_chunk1601
  · exact block51_chunk1602
  · exact block51_chunk1603
  · exact block51_chunk1604
  · exact block51_chunk1605
  · exact block51_chunk1606
  · exact block51_chunk1607

end PrimeComplete.A118478Certificate.ThresholdTree
