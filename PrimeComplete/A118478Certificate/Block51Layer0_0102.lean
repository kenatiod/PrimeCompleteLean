import PrimeComplete.A118478Certificate.Block51Chunk0816
import PrimeComplete.A118478Certificate.Block51Chunk0817
import PrimeComplete.A118478Certificate.Block51Chunk0818
import PrimeComplete.A118478Certificate.Block51Chunk0819
import PrimeComplete.A118478Certificate.Block51Chunk0820
import PrimeComplete.A118478Certificate.Block51Chunk0821
import PrimeComplete.A118478Certificate.Block51Chunk0822
import PrimeComplete.A118478Certificate.Block51Chunk0823

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0102 : IndexChecks block51Primes (2^183) block51Pre block51Post 1632 1648 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1632 (1632+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0816
  · exact block51_chunk0817
  · exact block51_chunk0818
  · exact block51_chunk0819
  · exact block51_chunk0820
  · exact block51_chunk0821
  · exact block51_chunk0822
  · exact block51_chunk0823

end PrimeComplete.A118478Certificate.ThresholdTree
