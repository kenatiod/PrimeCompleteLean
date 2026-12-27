import PrimeComplete.A118478Certificate.Block51Chunk3920
import PrimeComplete.A118478Certificate.Block51Chunk3921
import PrimeComplete.A118478Certificate.Block51Chunk3922
import PrimeComplete.A118478Certificate.Block51Chunk3923
import PrimeComplete.A118478Certificate.Block51Chunk3924
import PrimeComplete.A118478Certificate.Block51Chunk3925
import PrimeComplete.A118478Certificate.Block51Chunk3926
import PrimeComplete.A118478Certificate.Block51Chunk3927

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0490 : IndexChecks block51Primes (2^183) block51Pre block51Post 7840 7856 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7840 (7840+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3920
  · exact block51_chunk3921
  · exact block51_chunk3922
  · exact block51_chunk3923
  · exact block51_chunk3924
  · exact block51_chunk3925
  · exact block51_chunk3926
  · exact block51_chunk3927

end PrimeComplete.A118478Certificate.ThresholdTree
