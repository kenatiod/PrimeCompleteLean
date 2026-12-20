import PrimeComplete.Track2.SixSelection

/-! Necessary sign equations for the three-smallest, two-largest
decomposition of the five-prime case. -/
namespace PrimeComplete.Track2.InnerCert
open Finset Cubic

theorem tail_sign {S : Finset ℕ} {q B D A : ℕ} (hp : Nat.Prime q)
    (hq : q ∈ eligible (D:ℤ) S) (he : B = A * D) :
    jacobiSym (-3 * (B:ℤ)) q = jacobiSym (A:ℤ) q := by
  obtain ⟨_,_,hD,hχ⟩ := mem_filter.mp hq
  letI : Fact q.Prime := ⟨hp⟩
  have hn : jacobiSym (D:ℤ) q ≠ 0 := by
    intro hz
    have hL : legendreSym q (D:ℤ) = 0 := by
      rwa [jacobiSym.legendreSym.to_jacobiSym]
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd (D:ℤ) q).mp
      ((legendreSym.eq_zero_iff q (D:ℤ)).mp hL))
  rw [he,Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,← hχ]
  rcases (jacobiSym.trichotomy (D:ℤ) q).resolve_left hn with h|h <;> rw [h] <;> ring

theorem head_sign {S : Finset ℕ} {q B D A : ℕ} (hp : Nat.Prime q)
    (hq : q ∈ eligible (D:ℤ) S) (he : B = q * A * D) :
    jacobiSym (-3 * ((B/q:ℕ):ℤ)) q = jacobiSym (A:ℤ) q := by
  apply tail_sign hp hq
  rw [he,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]

theorem split_test {S : Finset ℕ} {a b c r t D B : ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p)
    (h : ({a,b,c,r,t} : Finset ℕ) ⊆ eligible (D:ℤ) S)
    (hd : D%8 = 5) (he : B = a*b*c*D) :
    B%8 = (5*(a*b*c))%8 ∧
    jacobiSym (-3 * ((B/a:ℕ):ℤ)) a = jacobiSym ((b*c:ℕ):ℤ) a ∧
    jacobiSym (-3 * ((B/b:ℕ):ℤ)) b = jacobiSym ((a*c:ℕ):ℤ) b ∧
    jacobiSym (-3 * ((B/c:ℕ):ℤ)) c = jacobiSym ((a*b:ℕ):ℤ) c ∧
    jacobiSym (-3 * (B:ℤ)) r = jacobiSym ((a*b*c:ℕ):ℤ) r ∧
    jacobiSym (-3 * (B:ℤ)) t = jacobiSym ((a*b*c:ℕ):ℤ) t := by
  have pr : ∀ p ∈ eligible (D:ℤ) S, Nat.Prime p :=
    fun p hm => hp p (mem_filter.mp hm).1
  have ha : a ∈ eligible (D:ℤ) S := h (by simp)
  have hb : b ∈ eligible (D:ℤ) S := h (by simp)
  have hc : c ∈ eligible (D:ℤ) S := h (by simp)
  have hr : r ∈ eligible (D:ℤ) S := h (by simp)
  have ht : t ∈ eligible (D:ℤ) S := h (by simp)
  refine ⟨?_,head_sign (pr _ ha) ha ?_,head_sign (pr _ hb) hb ?_,
    head_sign (pr _ hc) hc ?_,tail_sign (pr _ hr) hr he,tail_sign (pr _ ht) ht he⟩
  · rw [he,mul_comm (a*b*c) D,Nat.mul_mod D,hd,Nat.mul_mod 5 (a*b*c) 8]
  all_goals rw [he]; ring

#print axioms tail_sign
#print axioms head_sign
#print axioms split_test
end PrimeComplete.Track2.InnerCert
