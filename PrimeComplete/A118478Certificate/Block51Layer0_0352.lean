import PrimeComplete.A118478Certificate.Block51Chunk2816
import PrimeComplete.A118478Certificate.Block51Chunk2817
import PrimeComplete.A118478Certificate.Block51Chunk2818
import PrimeComplete.A118478Certificate.Block51Chunk2819
import PrimeComplete.A118478Certificate.Block51Chunk2820
import PrimeComplete.A118478Certificate.Block51Chunk2821
import PrimeComplete.A118478Certificate.Block51Chunk2822
import PrimeComplete.A118478Certificate.Block51Chunk2823

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0352 : IndexChecks block51Primes (2^183) block51Pre block51Post 5632 5648 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5632 (5632+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2816
  · exact block51_chunk2817
  · exact block51_chunk2818
  · exact block51_chunk2819
  · exact block51_chunk2820
  · exact block51_chunk2821
  · exact block51_chunk2822
  · exact block51_chunk2823

end PrimeComplete.A118478Certificate.ThresholdTree
