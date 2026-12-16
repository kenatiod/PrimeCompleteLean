import PrimeComplete.A118478Certificate.Block51Chunk2512
import PrimeComplete.A118478Certificate.Block51Chunk2513
import PrimeComplete.A118478Certificate.Block51Chunk2514
import PrimeComplete.A118478Certificate.Block51Chunk2515
import PrimeComplete.A118478Certificate.Block51Chunk2516
import PrimeComplete.A118478Certificate.Block51Chunk2517
import PrimeComplete.A118478Certificate.Block51Chunk2518
import PrimeComplete.A118478Certificate.Block51Chunk2519

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0314 : IndexChecks block51Primes (2^183) block51Pre block51Post 5024 5040 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5024 (5024+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2512
  · exact block51_chunk2513
  · exact block51_chunk2514
  · exact block51_chunk2515
  · exact block51_chunk2516
  · exact block51_chunk2517
  · exact block51_chunk2518
  · exact block51_chunk2519

end PrimeComplete.A118478Certificate.ThresholdTree
