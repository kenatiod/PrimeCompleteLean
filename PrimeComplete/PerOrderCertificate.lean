import PrimeComplete.CompactPellCertificate

/-!
# Per-order small-order certificates

Adapted from Ken Clements's per-order draft, on top of the verified
compact certificate checker (PR #11).

Each order r gets its own row list, its own `native_decide` check and its
own theorem `OrderBoundAt r 633555`, in its own file. The combination
lemmas below turn the per-order theorems into `SmallOrderCertificate`
and, later, into a terminal-bound theorem with a movable wall cutoff R.
-/

namespace PrimeComplete.PellCertificate

/-- The bound for a single order. -/
def OrderBoundAt (r bound : ℕ) : Prop :=
  ∀ m : ℕ, primeComplete r m → m ≤ bound

theorem orderBound_of_at {R bound : ℕ}
    (h : ∀ r : ℕ, 0 < r → r ≤ R → OrderBoundAt r bound) :
    OrderBound R bound :=
  fun r m hr hrR hm => h r hr hrR m hm

theorem smallOrderCertificate_of_at
    (h : ∀ r : ℕ, 0 < r → r ≤ 13 → OrderBoundAt r 633555) :
    SmallOrderCertificate :=
  fun r m hr hr13 hm => h r hr hr13 m hm

/-- The wall from a movable cutoff R. `wallFrom 13` is `wallConjecture`. -/
def wallFrom (R : ℕ) : Prop :=
  ∀ r : ℕ, R < r → wallAt r

theorem wallFrom_thirteen_iff : wallFrom 13 ↔ wallConjecture :=
  Iff.rfl

/-- Wall above R plus a certificate through R gives the terminal bound.
With R = 18, the order 14–18 certificates replace part of the wall. -/
theorem terminalPairBound_of_wallFrom {R : ℕ}
    (wall : wallFrom R) (small : OrderBound R 633555) :
    Brocard.TerminalPairBound := by
  intro m hm h
  obtain ⟨r, hr, hc⟩ := (pairPrimeComplete_iff_exists_order m).mp h
  by_cases hs : r ≤ R
  · exact (not_lt_of_ge (small r m hr hs hc)) hm
  · exact wallAt_excludes_primeComplete (wall r (by omega)) hc

/-- Direct no-reentry obligation, weaker than the wall. -/
def noPCFrom (R : ℕ) : Prop :=
  ∀ r : ℕ, R < r → ∀ m : ℕ, ¬ primeComplete r m

theorem noPCFrom_of_wallFrom {R : ℕ} (wall : wallFrom R) :
    noPCFrom R :=
  fun r hr m => wallAt_excludes_primeComplete (wall r hr)

theorem terminalPairBound_of_noPCFrom {R : ℕ}
    (tail : noPCFrom R) (small : OrderBound R 633555) :
    Brocard.TerminalPairBound := by
  intro m hm h
  obtain ⟨r, hr, hc⟩ := (pairPrimeComplete_iff_exists_order m).mp h
  by_cases hs : r ≤ R
  · exact (not_lt_of_ge (small r m hr hs hc)) hm
  · exact tail r (by omega) m hc

namespace Compact

open Nat.Stormer

/-- Coverage of the parameters of one order only. -/
def CompactCoversAt (r : ℕ) (rows : List CompactRow) : Prop :=
  parameterSpace (smallSupport r) ⊆ (rows.map CompactRow.d).toFinset

instance (r : ℕ) (rows : List CompactRow) :
    Decidable (CompactCoversAt r rows) := by
  unfold CompactCoversAt
  infer_instance

/-- Single-order version of `orderBound_of_compactRows`. -/
theorem orderBoundAt_of_compactRows {r bound : ℕ} (hr : r ≤ 18)
    (rows : List CompactRow) (hcover : CompactCoversAt r rows)
    (hvalid : CompactRowsValid bound rows) : OrderBoundAt r bound := by
  intro m hm
  let d := pellParameter (primeSupport r) (consecutivePellNumber m)
  let y := pellSquareFactor (primeSupport r) (consecutivePellNumber m)
  have hd : d ∈ parameterSpace (smallSupport r) := by
    rw [smallSupport_eq hr]
    exact actual_parameter_mem hm
  obtain ⟨row, hrow, he⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp (hcover hd))
  have h2 := two_mem_primeSupport (primeComplete_order_pos hm)
  have hxy : (2*m+1)^2 = 1+d*y^2 :=
    consecutive_pell_equation h2 hm.1.1 hm.1.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 hm.1.1 hm.1.2
  have hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d :=
    fun p hp hdvd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hdvd
  rw [← he] at hxy hs
  have hx := compactValid_bounds_smooth_solution (hvalid row hrow)
    (show 1 < 2*m+1 by have := smoothPairs_pos hm.1; omega) hy hxy hs
  omega

/-- All smooth solutions for a certified parameter are bounded. -/
def ParameterBound (bound d : ℕ) : Prop :=
  ∀ x y : ℕ, 1 < x → 0 < y → x^2 = 1+d*y^2 →
    (∀ p : ℕ, p.Prime → p ∣ y → p ∣ d) → x ≤ 2*bound+1

def ParameterBounds (bound : ℕ) (ds : List ℕ) : Prop :=
  ∀ d ∈ ds, ParameterBound bound d

theorem parameterBounds_of_rows {bound : ℕ} (rows : List CompactRow)
    (hvalid : CompactRowsValid bound rows) :
    ParameterBounds bound (rows.map CompactRow.d) := by
  intro d hd x y hx hy hxy hs
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
  exact compactValid_bounds_smooth_solution (hvalid row hrow) hx hy hxy hs

theorem parameterBounds_append {bound : ℕ} {a b : List ℕ}
    (ha : ParameterBounds bound a) (hb : ParameterBounds bound b) :
    ParameterBounds bound (a ++ b) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact ha d h
  · exact hb d h

/-- Coverage uses only the parameter list. Each chunk has independently
established the bounds on the solutions for its parameters. -/
theorem orderBoundAt_of_parameterBounds {r bound : ℕ} (hr : r ≤ 18)
    (ds : List ℕ) (hcover : parameterSpace (smallSupport r) ⊆ ds.toFinset)
    (hvalid : ParameterBounds bound ds) : OrderBoundAt r bound := by
  intro m hm
  let d := pellParameter (primeSupport r) (consecutivePellNumber m)
  let y := pellSquareFactor (primeSupport r) (consecutivePellNumber m)
  have hd : d ∈ parameterSpace (smallSupport r) := by
    rw [smallSupport_eq hr]
    exact actual_parameter_mem hm
  have hmem : d ∈ ds := List.mem_toFinset.mp (hcover hd)
  have h2 := two_mem_primeSupport (primeComplete_order_pos hm)
  have hxy : (2*m+1)^2 = 1+d*y^2 :=
    consecutive_pell_equation h2 hm.1.1 hm.1.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 hm.1.1 hm.1.2
  have hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d :=
    fun p hp hdvd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hdvd
  have hx := hvalid d hmem (2*m+1) y
    (show 1 < 2*m+1 by have := smoothPairs_pos hm.1; omega) hy hxy hs
  omega

end Compact

/-!
## Template for one order file, e.g. `PrimeComplete/Certificates/Order13.lean`

```
import PrimeComplete.PerOrderCertificate

namespace PrimeComplete.PellCertificate.Compact

def rows13 : List CompactRow := [ ... exported rows for order 13 ... ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem order13_check :
    CompactCoversAt 13 rows13 ∧ CompactRowsValid 633555 rows13 := by
  native_decide

theorem orderBoundAt_13 : OrderBoundAt 13 633555 :=
  orderBoundAt_of_compactRows (by decide) rows13 order13_check.1 order13_check.2

end PrimeComplete.PellCertificate.Compact
```

## Combining file

```
theorem smallOrderCertificate_proved : SmallOrderCertificate :=
  smallOrderCertificate_of_at (fun r hr h13 => by
    interval_cases r
    · exact Compact.orderBoundAt_1
    -- … one line per order …
    · exact Compact.orderBoundAt_13)
```
-/

end PrimeComplete.PellCertificate