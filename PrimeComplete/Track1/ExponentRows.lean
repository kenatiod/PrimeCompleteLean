import Mathlib

/-!
The linear part of a simultaneous exponent certificate. Constructing the
rows from the modular tests is a separate obligation.
-/
namespace PrimeComplete.ExponentFaces

/-- Every row in the span of rows vanishing on a common vector also
vanishes there. The exponent dimension and the field are arbitrary. -/
theorem row_span {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {rows : Set (V →ₗ[K] K)} {target : V →ₗ[K] K} {t : V}
    (hspan : target ∈ Submodule.span K rows)
    (hrows : ∀ r ∈ rows, r t = 0) : target t = 0 := by
  let E : (V →ₗ[K] K) →ₗ[K] K :=
    { toFun := fun f => f t
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hs : Submodule.span K rows ≤ LinearMap.ker E := by
    apply Submodule.span_le.mpr
    intro r hr
    exact hrows r hr
  exact hs hspan

/-- The three projected auxiliary rows for mask 1882 force the row at 19.
The coordinates correspond to 3,7,11,17,23,29,31. -/
theorem order12_mask1882 (a b c d e f g : ZMod 3)
    (h73 : 2*c + 2*e + f + g = 0)
    (h397 : a + b + c + e + f = 0)
    (h577 : b + 2*d + e + g = 0) :
    2*a + 2*d + e + f = 0 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination -h73 - h397 + h577 + (a+c+e+f)*h3

/-- In mask 3508 the rows at 1153 and 19 coincide. -/
theorem order12_mask3508 (a b c d : ZMod 3)
    (h1153 : 2*a + 0*b + 2*c + d = 0) : 2*a + 2*c + d = 0 := by
  simpa using h1153

end PrimeComplete.ExponentFaces
