import PrimeComplete.A118478Certificate.Block45Group48
import PrimeComplete.A118478Certificate.Block45Group49
import PrimeComplete.A118478Certificate.Block45Group50
import PrimeComplete.A118478Certificate.Block45Group51
import PrimeComplete.A118478Certificate.Block45Group52
import PrimeComplete.A118478Certificate.Block45Group53
import PrimeComplete.A118478Certificate.Block45Group54
import PrimeComplete.A118478Certificate.Block45Group55

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region06 : IndexChecks block45Primes (2^162) block45Pre block45Post 1536 1792 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1536 (1536+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group48
  · exact block45_group49
  · exact block45_group50
  · exact block45_group51
  · exact block45_group52
  · exact block45_group53
  · exact block45_group54
  · exact block45_group55

end PrimeComplete.A118478Certificate.ThresholdTree
