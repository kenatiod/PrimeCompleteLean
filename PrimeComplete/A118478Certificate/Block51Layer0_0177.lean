import PrimeComplete.A118478Certificate.Block51Chunk1416
import PrimeComplete.A118478Certificate.Block51Chunk1417
import PrimeComplete.A118478Certificate.Block51Chunk1418
import PrimeComplete.A118478Certificate.Block51Chunk1419
import PrimeComplete.A118478Certificate.Block51Chunk1420
import PrimeComplete.A118478Certificate.Block51Chunk1421
import PrimeComplete.A118478Certificate.Block51Chunk1422
import PrimeComplete.A118478Certificate.Block51Chunk1423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0177 : IndexChecks block51Primes (2^183) block51Pre block51Post 2832 2848 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2832 (2832+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1416
  · exact block51_chunk1417
  · exact block51_chunk1418
  · exact block51_chunk1419
  · exact block51_chunk1420
  · exact block51_chunk1421
  · exact block51_chunk1422
  · exact block51_chunk1423

end PrimeComplete.A118478Certificate.ThresholdTree
