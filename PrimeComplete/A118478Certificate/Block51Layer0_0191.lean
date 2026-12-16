import PrimeComplete.A118478Certificate.Block51Chunk1528
import PrimeComplete.A118478Certificate.Block51Chunk1529
import PrimeComplete.A118478Certificate.Block51Chunk1530
import PrimeComplete.A118478Certificate.Block51Chunk1531
import PrimeComplete.A118478Certificate.Block51Chunk1532
import PrimeComplete.A118478Certificate.Block51Chunk1533
import PrimeComplete.A118478Certificate.Block51Chunk1534
import PrimeComplete.A118478Certificate.Block51Chunk1535

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0191 : IndexChecks block51Primes (2^183) block51Pre block51Post 3056 3072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3056 (3056+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1528
  · exact block51_chunk1529
  · exact block51_chunk1530
  · exact block51_chunk1531
  · exact block51_chunk1532
  · exact block51_chunk1533
  · exact block51_chunk1534
  · exact block51_chunk1535

end PrimeComplete.A118478Certificate.ThresholdTree
