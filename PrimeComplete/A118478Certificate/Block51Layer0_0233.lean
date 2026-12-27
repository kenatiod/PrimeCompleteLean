import PrimeComplete.A118478Certificate.Block51Chunk1864
import PrimeComplete.A118478Certificate.Block51Chunk1865
import PrimeComplete.A118478Certificate.Block51Chunk1866
import PrimeComplete.A118478Certificate.Block51Chunk1867
import PrimeComplete.A118478Certificate.Block51Chunk1868
import PrimeComplete.A118478Certificate.Block51Chunk1869
import PrimeComplete.A118478Certificate.Block51Chunk1870
import PrimeComplete.A118478Certificate.Block51Chunk1871

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0233 : IndexChecks block51Primes (2^183) block51Pre block51Post 3728 3744 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3728 (3728+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1864
  · exact block51_chunk1865
  · exact block51_chunk1866
  · exact block51_chunk1867
  · exact block51_chunk1868
  · exact block51_chunk1869
  · exact block51_chunk1870
  · exact block51_chunk1871

end PrimeComplete.A118478Certificate.ThresholdTree
