import PrimeComplete.A118478Certificate.Block45Group32
import PrimeComplete.A118478Certificate.Block45Group33
import PrimeComplete.A118478Certificate.Block45Group34
import PrimeComplete.A118478Certificate.Block45Group35
import PrimeComplete.A118478Certificate.Block45Group36
import PrimeComplete.A118478Certificate.Block45Group37
import PrimeComplete.A118478Certificate.Block45Group38
import PrimeComplete.A118478Certificate.Block45Group39

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region04 : IndexChecks block45Primes (2^162) block45Pre block45Post 1024 1280 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1024 (1024+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group32
  · exact block45_group33
  · exact block45_group34
  · exact block45_group35
  · exact block45_group36
  · exact block45_group37
  · exact block45_group38
  · exact block45_group39

end PrimeComplete.A118478Certificate.ThresholdTree
