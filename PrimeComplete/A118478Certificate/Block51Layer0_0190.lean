import PrimeComplete.A118478Certificate.Block51Chunk1520
import PrimeComplete.A118478Certificate.Block51Chunk1521
import PrimeComplete.A118478Certificate.Block51Chunk1522
import PrimeComplete.A118478Certificate.Block51Chunk1523
import PrimeComplete.A118478Certificate.Block51Chunk1524
import PrimeComplete.A118478Certificate.Block51Chunk1525
import PrimeComplete.A118478Certificate.Block51Chunk1526
import PrimeComplete.A118478Certificate.Block51Chunk1527

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0190 : IndexChecks block51Primes (2^183) block51Pre block51Post 3040 3056 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3040 (3040+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1520
  · exact block51_chunk1521
  · exact block51_chunk1522
  · exact block51_chunk1523
  · exact block51_chunk1524
  · exact block51_chunk1525
  · exact block51_chunk1526
  · exact block51_chunk1527

end PrimeComplete.A118478Certificate.ThresholdTree
