import PrimeComplete.Track0.KernelSieve

namespace PrimeComplete.Track0.KernelSieve

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pilot_low :
    chunk 1 1000 = [1,2,3,5,8,9,14,15,20,24,35,80,125,224,384,440,539,714] := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pilot_high : chunk 632556 1000 = [633555] := by
  decide +kernel

#print axioms pairSieve_spec
#print axioms mem_chunk
#print axioms pilot_low
#print axioms pilot_high

end PrimeComplete.Track0.KernelSieve
