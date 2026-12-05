import PrimeComplete.Spine
import Mathlib.Data.Finset.Powerset

/-!
# Full-support specialization of Størmer's counting theorem

A prime-complete pair has no zero coordinate in the imported reduced
exponent code. It has at least one coordinate equal to one. Consequently
the set of coordinates equal to one determines the whole code and is a
nonempty subset of the first r primes. Injectivity of Størmer's code
gives the bound 2^r - 1 without enumeration or additional hypotheses.
-/

namespace PrimeComplete

open Nat.Stormer

/-- Full support excludes zero reduced exponents in the Pell number. -/
theorem primeComplete_code_ne_zero {r m : ℕ} (h : primeComplete r m)
    (p : primeSupport r) : consecutiveCode (primeSupport r) m p ≠ 0 := by
  have hp : Nat.Prime (p : ℕ) := (mem_primeSupport.mp p.property).2
  have hd : (p : ℕ) ∣ consecutivePellNumber m := by
    unfold consecutivePellNumber
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (h.2 p p.property) _
  have hm : consecutivePellNumber m ≠ 0 := by
    have hmpos := smoothPairs_pos h.1
    unfold consecutivePellNumber
    positivity
  have he := (hp.dvd_iff_one_le_factorization hm).mp hd
  intro hz
  have hz' : reducedExponent ((consecutivePellNumber m).factorization p) = 0 :=
    congrArg Fin.val hz
  have hzero := (reducedExponent_eq_zero_iff _).mp hz'
  omega

/-- Record only those coordinates whose reduced exponent is odd. -/
noncomputable def oddCodeSupport (r m : ℕ) : Finset (primeSupport r) :=
  Finset.univ.filter (fun p => consecutiveCode (primeSupport r) m p = 1)

theorem mem_oddCodeSupport {r m : ℕ} {p : primeSupport r} :
    p ∈ oddCodeSupport r m ↔ consecutiveCode (primeSupport r) m p = 1 := by
  simp [oddCodeSupport]

/-- The all-even vector is excluded by the imported Pell admissibility lemma. -/
theorem oddCodeSupport_nonempty {r m : ℕ} (h : primeComplete r m) :
    (oddCodeSupport r m).Nonempty := by
  obtain ⟨p, hp⟩ := consecutiveCode_admissible
    (two_mem_primeSupport (primeComplete_order_pos h)) h.1.1 h.1.2
  exact ⟨p, mem_oddCodeSupport.mpr hp⟩

/-- On full-support pairs the odd-coordinate set determines the whole code. -/
theorem primeComplete_eq_of_oddCodeSupport_eq {r m n : ℕ}
    (hm : primeComplete r m) (hn : primeComplete r n)
    (he : oddCodeSupport r m = oddCodeSupport r n) : m = n := by
  apply consecutive_eq_of_consecutiveCode_eq
    (two_mem_primeSupport (primeComplete_order_pos hm))
    hm.1.1 hm.1.2 hn.1.1 hn.1.2
  funext p
  have hiff : consecutiveCode (primeSupport r) m p = 1 ↔
      consecutiveCode (primeSupport r) n p = 1 := by
    rw [← mem_oddCodeSupport, ← mem_oddCodeSupport, he]
  by_cases h1 : consecutiveCode (primeSupport r) m p = 1
  · exact h1.trans (hiff.mp h1).symm
  · have h2 := fun hn1 => h1 (hiff.mpr hn1)
    have hm0 := primeComplete_code_ne_zero hm p
    have hn0 := primeComplete_code_ne_zero hn p
    have hm0' : (consecutiveCode (primeSupport r) m p).val ≠ 0 :=
      fun h => hm0 (Fin.ext h)
    have hn0' : (consecutiveCode (primeSupport r) n p).val ≠ 0 :=
      fun h => hn0 (Fin.ext h)
    have hm1' : (consecutiveCode (primeSupport r) m p).val ≠ 1 :=
      fun h => h1 (Fin.ext h)
    have hn1' : (consecutiveCode (primeSupport r) n p).val ≠ 1 :=
      fun h => h2 (Fin.ext h)
    have hmlt := (consecutiveCode (primeSupport r) m p).isLt
    have hnlt := (consecutiveCode (primeSupport r) n p).isLt
    apply Fin.ext
    omega

/-- All nonempty subsets of the coordinate set; the empty subset is excluded. -/
noncomputable def fullSupportCodeSpace (r : ℕ) :
    Finset (Finset (primeSupport r)) :=
  (Finset.univ : Finset (primeSupport r)).powerset.erase ∅

theorem fullSupportCodeSpace_card (r : ℕ) :
    (fullSupportCodeSpace r).card = 2 ^ r - 1 := by
  classical
  unfold fullSupportCodeSpace
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
    Finset.card_powerset, Finset.card_univ, Fintype.card_coe, primeSupport_card]

theorem oddCodeSupport_mem_codeSpace {r m : ℕ} (h : primeComplete r m) :
    oddCodeSupport r m ∈ fullSupportCodeSpace r := by
  classical
  apply Finset.mem_erase.mpr
  refine ⟨(oddCodeSupport_nonempty h).ne_empty, Finset.mem_powerset.mpr ?_⟩
  exact Finset.subset_univ _

/-- Størmer's refined bound restricted to exact, full prime support. -/
theorem primeComplete_ncard_le (r : ℕ) :
    Set.ncard {m : ℕ | primeComplete r m} ≤ 2 ^ r - 1 := by
  classical
  let hf := primeComplete_finite r
  let A := hf.toFinset
  let encode : A → fullSupportCodeSpace r := fun m =>
    ⟨oddCodeSupport r m, oddCodeSupport_mem_codeSpace (hf.mem_toFinset.mp m.property)⟩
  have hinj : Function.Injective encode := by
    intro m n he
    apply Subtype.ext
    exact primeComplete_eq_of_oddCodeSupport_eq
      (hf.mem_toFinset.mp m.property) (hf.mem_toFinset.mp n.property)
      (congrArg Subtype.val he)
  have hcard := Fintype.card_le_of_injective encode hinj
  rw [Set.ncard_eq_toFinset_card _ hf]
  simpa only [Fintype.card_coe, fullSupportCodeSpace_card, A] using hcard

theorem fullSupportCodeBound_proved : fullSupportCodeBound :=
  primeComplete_ncard_le

end PrimeComplete
