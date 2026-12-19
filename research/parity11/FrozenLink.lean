import Challenge
import Parity11

/-! This bridge uses only the list definition from Challenge. No statement
with an intentional proof hole is needed. -/
namespace PrimeComplete.Parity11

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem frozen_rows : PalomarPell.remaining = remaining := rfl

theorem frozen_census :
    PalomarPell.remaining.length = 273 ∧ eleven.length = 11 ∧ eleven.Nodup ∧
    (∀ d ∈ eleven, d ∈ PalomarPell.remaining.map Prod.fst) ∧
    (PalomarPell.remaining.filter (fun row => row.1 ∉ eleven)).length = 262 ∧
    598 - (PalomarPell.remaining.filter (fun row => row.1 ∉ eleven)).length = 336 := by
  rw [frozen_rows]
  exact census

#print axioms frozen_census
end PrimeComplete.Parity11
