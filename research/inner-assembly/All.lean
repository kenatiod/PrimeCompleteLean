import Small
import Mathlib.Tactic.FinCases
import L24
import L25
import L26
import L27
import L28
import L29
import L30
import L31
import L32
import L33
import L34
import L35
import L36
import L37
import L38
import L39
import L40
import L41
import L42
import L43
open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem edgeDone : EdgeCheck censusTree := by
  apply edges_of_levels
  intro i
  fin_cases i
  · exact S24.done
  · exact S25.done
  · exact S26.done
  · exact S27.done
  · exact S28.done
  · exact S29.done
  · exact S30.done
  · exact S31.done
  · exact S32.done
  · exact S33.done
  · exact S34.done
  · exact S35.done
  · exact S36.done
  · exact S37.done
  · exact S38.done
  · exact S39.done
  · exact S40.done
  · exact S41.done
  · exact S42.done
  · exact S43.done
theorem completeDone : censusTree.complete := reduce_complete smallDone edgeDone
theorem remainingCheck (ok : censusTree.checked) : RowsCover := IndexTree.cover ok completeDone
#print axioms smallDone
#print axioms edgeDone
#print axioms completeDone
#print axioms remainingCheck
