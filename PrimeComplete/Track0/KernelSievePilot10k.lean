import PrimeComplete.Track0.KernelSieve

namespace PrimeComplete.Track0.KernelSieve

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- Exact classification of the final 10,000 positive starts in the
certified range, including its largest known solution. -/
theorem pilot_high_10k : chunk 623556 10000 = [633555] := by
  decide +kernel

#print axioms pilot_high_10k

end PrimeComplete.Track0.KernelSieve
