import PrimeComplete.A118478Certificate.Block51Chunk3584
import PrimeComplete.A118478Certificate.Block51Chunk3585
import PrimeComplete.A118478Certificate.Block51Chunk3586
import PrimeComplete.A118478Certificate.Block51Chunk3587
import PrimeComplete.A118478Certificate.Block51Chunk3588
import PrimeComplete.A118478Certificate.Block51Chunk3589
import PrimeComplete.A118478Certificate.Block51Chunk3590
import PrimeComplete.A118478Certificate.Block51Chunk3591

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0448 : IndexChecks block51Primes (2^183) block51Pre block51Post 7168 7184 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7168 (7168+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3584
  · exact block51_chunk3585
  · exact block51_chunk3586
  · exact block51_chunk3587
  · exact block51_chunk3588
  · exact block51_chunk3589
  · exact block51_chunk3590
  · exact block51_chunk3591

end PrimeComplete.A118478Certificate.ThresholdTree
