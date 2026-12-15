import PrimeComplete.A118478Certificate.Block45Region00
import PrimeComplete.A118478Certificate.Block45Region01
import PrimeComplete.A118478Certificate.Block45Region02
import PrimeComplete.A118478Certificate.Block45Region03
import PrimeComplete.A118478Certificate.Block45Region04
import PrimeComplete.A118478Certificate.Block45Region05
import PrimeComplete.A118478Certificate.Block45Region06
import PrimeComplete.A118478Certificate.Block45Region07

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_indexed : (2 : ℕ)^162 < A118478 45 := by
  apply indexed_range_exclusion block45_support block45_pre_valid block45_post_valid
  rw [block45_depth]
  change IndexChecks block45Primes (2^162) block45Pre block45Post 0 (0+8*256)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_region00
  · exact block45_region01
  · exact block45_region02
  · exact block45_region03
  · exact block45_region04
  · exact block45_region05
  · exact block45_region06
  · exact block45_region07

end PrimeComplete.A118478Certificate.ThresholdTree
