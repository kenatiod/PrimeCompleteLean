import PrimeComplete.A118478Certificate.Block51Chunk2024
import PrimeComplete.A118478Certificate.Block51Chunk2025
import PrimeComplete.A118478Certificate.Block51Chunk2026
import PrimeComplete.A118478Certificate.Block51Chunk2027
import PrimeComplete.A118478Certificate.Block51Chunk2028
import PrimeComplete.A118478Certificate.Block51Chunk2029
import PrimeComplete.A118478Certificate.Block51Chunk2030
import PrimeComplete.A118478Certificate.Block51Chunk2031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0253 : IndexChecks block51Primes (2^183) block51Pre block51Post 4048 4064 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4048 (4048+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2024
  · exact block51_chunk2025
  · exact block51_chunk2026
  · exact block51_chunk2027
  · exact block51_chunk2028
  · exact block51_chunk2029
  · exact block51_chunk2030
  · exact block51_chunk2031

end PrimeComplete.A118478Certificate.ThresholdTree
