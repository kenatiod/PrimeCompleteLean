import PrimeComplete.A118478Certificate.Block51Chunk1408
import PrimeComplete.A118478Certificate.Block51Chunk1409
import PrimeComplete.A118478Certificate.Block51Chunk1410
import PrimeComplete.A118478Certificate.Block51Chunk1411
import PrimeComplete.A118478Certificate.Block51Chunk1412
import PrimeComplete.A118478Certificate.Block51Chunk1413
import PrimeComplete.A118478Certificate.Block51Chunk1414
import PrimeComplete.A118478Certificate.Block51Chunk1415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0176 : IndexChecks block51Primes (2^183) block51Pre block51Post 2816 2832 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2816 (2816+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1408
  · exact block51_chunk1409
  · exact block51_chunk1410
  · exact block51_chunk1411
  · exact block51_chunk1412
  · exact block51_chunk1413
  · exact block51_chunk1414
  · exact block51_chunk1415

end PrimeComplete.A118478Certificate.ThresholdTree
