import PrimeComplete.A118478Certificate.Block51Chunk2712
import PrimeComplete.A118478Certificate.Block51Chunk2713
import PrimeComplete.A118478Certificate.Block51Chunk2714
import PrimeComplete.A118478Certificate.Block51Chunk2715
import PrimeComplete.A118478Certificate.Block51Chunk2716
import PrimeComplete.A118478Certificate.Block51Chunk2717
import PrimeComplete.A118478Certificate.Block51Chunk2718
import PrimeComplete.A118478Certificate.Block51Chunk2719

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0339 : IndexChecks block51Primes (2^183) block51Pre block51Post 5424 5440 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5424 (5424+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2712
  · exact block51_chunk2713
  · exact block51_chunk2714
  · exact block51_chunk2715
  · exact block51_chunk2716
  · exact block51_chunk2717
  · exact block51_chunk2718
  · exact block51_chunk2719

end PrimeComplete.A118478Certificate.ThresholdTree
