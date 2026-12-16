import PrimeComplete.A118478Certificate.Block51Chunk0808
import PrimeComplete.A118478Certificate.Block51Chunk0809
import PrimeComplete.A118478Certificate.Block51Chunk0810
import PrimeComplete.A118478Certificate.Block51Chunk0811
import PrimeComplete.A118478Certificate.Block51Chunk0812
import PrimeComplete.A118478Certificate.Block51Chunk0813
import PrimeComplete.A118478Certificate.Block51Chunk0814
import PrimeComplete.A118478Certificate.Block51Chunk0815

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0101 : IndexChecks block51Primes (2^183) block51Pre block51Post 1616 1632 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1616 (1616+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0808
  · exact block51_chunk0809
  · exact block51_chunk0810
  · exact block51_chunk0811
  · exact block51_chunk0812
  · exact block51_chunk0813
  · exact block51_chunk0814
  · exact block51_chunk0815

end PrimeComplete.A118478Certificate.ThresholdTree
