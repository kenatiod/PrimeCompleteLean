import PrimeComplete.A118478Certificate.Block51Chunk2528
import PrimeComplete.A118478Certificate.Block51Chunk2529
import PrimeComplete.A118478Certificate.Block51Chunk2530
import PrimeComplete.A118478Certificate.Block51Chunk2531
import PrimeComplete.A118478Certificate.Block51Chunk2532
import PrimeComplete.A118478Certificate.Block51Chunk2533
import PrimeComplete.A118478Certificate.Block51Chunk2534
import PrimeComplete.A118478Certificate.Block51Chunk2535

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0316 : IndexChecks block51Primes (2^183) block51Pre block51Post 5056 5072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5056 (5056+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2528
  · exact block51_chunk2529
  · exact block51_chunk2530
  · exact block51_chunk2531
  · exact block51_chunk2532
  · exact block51_chunk2533
  · exact block51_chunk2534
  · exact block51_chunk2535

end PrimeComplete.A118478Certificate.ThresholdTree
