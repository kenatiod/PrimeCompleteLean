import PrimeComplete.A118478Certificate.Block51Chunk2016
import PrimeComplete.A118478Certificate.Block51Chunk2017
import PrimeComplete.A118478Certificate.Block51Chunk2018
import PrimeComplete.A118478Certificate.Block51Chunk2019
import PrimeComplete.A118478Certificate.Block51Chunk2020
import PrimeComplete.A118478Certificate.Block51Chunk2021
import PrimeComplete.A118478Certificate.Block51Chunk2022
import PrimeComplete.A118478Certificate.Block51Chunk2023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0252 : IndexChecks block51Primes (2^183) block51Pre block51Post 4032 4048 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4032 (4032+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2016
  · exact block51_chunk2017
  · exact block51_chunk2018
  · exact block51_chunk2019
  · exact block51_chunk2020
  · exact block51_chunk2021
  · exact block51_chunk2022
  · exact block51_chunk2023

end PrimeComplete.A118478Certificate.ThresholdTree
