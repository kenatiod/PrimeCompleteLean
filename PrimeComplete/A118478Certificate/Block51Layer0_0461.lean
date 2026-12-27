import PrimeComplete.A118478Certificate.Block51Chunk3688
import PrimeComplete.A118478Certificate.Block51Chunk3689
import PrimeComplete.A118478Certificate.Block51Chunk3690
import PrimeComplete.A118478Certificate.Block51Chunk3691
import PrimeComplete.A118478Certificate.Block51Chunk3692
import PrimeComplete.A118478Certificate.Block51Chunk3693
import PrimeComplete.A118478Certificate.Block51Chunk3694
import PrimeComplete.A118478Certificate.Block51Chunk3695

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0461 : IndexChecks block51Primes (2^183) block51Pre block51Post 7376 7392 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7376 (7376+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3688
  · exact block51_chunk3689
  · exact block51_chunk3690
  · exact block51_chunk3691
  · exact block51_chunk3692
  · exact block51_chunk3693
  · exact block51_chunk3694
  · exact block51_chunk3695

end PrimeComplete.A118478Certificate.ThresholdTree
