import PrimeComplete.A118478Certificate.Block39Group00
import PrimeComplete.A118478Certificate.Block39Group01
import PrimeComplete.A118478Certificate.Block39Group02
import PrimeComplete.A118478Certificate.Block39Group03
import PrimeComplete.A118478Certificate.Block39Group04
import PrimeComplete.A118478Certificate.Block39Group05
import PrimeComplete.A118478Certificate.Block39Group06
import PrimeComplete.A118478Certificate.Block39Group07
import PrimeComplete.A118478Certificate.Block39Group08
import PrimeComplete.A118478Certificate.Block39Group09
import PrimeComplete.A118478Certificate.Block39Group10
import PrimeComplete.A118478Certificate.Block39Group11
import PrimeComplete.A118478Certificate.Block39Group12
import PrimeComplete.A118478Certificate.Block39Group13
import PrimeComplete.A118478Certificate.Block39Group14
import PrimeComplete.A118478Certificate.Block39Group15

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_indexed : (2 : ℕ)^142 < A118478 39 := by
  apply indexed_range_exclusion block39_support block39_pre_valid block39_post_valid
  rw [block39_depth]
  change IndexChecks block39Primes (2^142) block39Pre block39Post 0 (0+16*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_group00
  · exact block39_group01
  · exact block39_group02
  · exact block39_group03
  · exact block39_group04
  · exact block39_group05
  · exact block39_group06
  · exact block39_group07
  · exact block39_group08
  · exact block39_group09
  · exact block39_group10
  · exact block39_group11
  · exact block39_group12
  · exact block39_group13
  · exact block39_group14
  · exact block39_group15

end PrimeComplete.A118478Certificate.ThresholdTree
