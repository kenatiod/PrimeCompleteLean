import PrimeComplete.Track2.InnerCert

/-! A direct verification route for retained ordinates. Exhausting 96 powers
does not require a numerical rank oracle. -/
namespace PrimeComplete.Track2.InnerCert
open Finset

def largeSupport (S : Finset ℕ) (N : ℕ) : Finset ℕ :=
  S.filter (fun p => 3 < p ∧ p ∣ N)

def pass (S : Finset ℕ) (K m : ℕ) : Bool :=
  let N := m*(m+1)
  let C := N / Nat.gcd N ((Nat.factorial 191)^8)
  decide (m ≤ K) || decide (1 < C ∧ Nat.gcd C (Nat.factorial 191) = 1) ||
    decide (5 < (largeSupport S N).card)

theorem pass_sound {S : Finset ℕ} {K m : ℕ} (hm : 0 < m)
    (hP : ∀ p ∈ S, p ≤ 191) (hs : (m*(m+1)).primeFactors ⊆ S)
    (hw : (largeSupport S (m*(m+1))).card ≤ 5) (ht : pass S K m = true) :
    m ≤ K := by
  simp only [pass,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with (h|⟨h,hg⟩)|h
  · exact h
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h.ne'
    have hd' : q ∣ m*(m+1) := hd.trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
    have hle := hP q (hs (hq.mem_primeFactors hd' (by positivity)))
    exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hd,Nat.dvd_factorial hq.pos hle⟩) hg)
  · exact False.elim (h.not_ge hw)

def scan (S : Finset ℕ) (K d x y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, a, b => pass S K (a/2) &&
      scan S K d x y t (a*x+d*b*y) (a*y+b*x)

theorem scan_sound {S : Finset ℕ} {K d x y t a b i : ℕ}
    {f g : Pell.Solution₁ (d:ℤ)}
    (fx : f.x = x) (fy : f.y = y) (gx : g.x = a) (gy : g.y = b)
    (hi : i < t) (hs : scan S K d x y t a b = true) :
    pass S K ((g*f^i).x.natAbs/2) = true := by
  induction t generalizing i a b g with
  | zero => omega
  | succ t ih =>
    rw [scan,Bool.and_eq_true_iff] at hs
    cases i with
    | zero =>
      rw [pow_zero,mul_one,gx]
      exact hs.1
    | succ i =>
      rw [pow_succ',← mul_assoc]
      apply ih (i := i) _ _ (by omega) hs.2
      · rw [Pell.Solution₁.x_mul,gx,gy,fx,fy]
        push_cast
        ring
      · rw [Pell.Solution₁.y_mul,gx,gy,fx,fy]
        push_cast
        ring

def powers (S : Finset ℕ) (K d y : ℕ) : Bool :=
  let x := Nat.sqrt (d*y*y+1)
  scan S K d x y 96 x y

theorem ceiling (r : Row) (hr : check r = true) {S : Finset ℕ} (h2 : 2 ∈ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (hP : ∀ p ∈ S, p ≤ 191)
    {K : ℕ} (hc : r.keep.all (powers S K r.d) = true)
    {m : ℕ} {u : Pell.Solution₁ (r.d:ℤ)} (hm : 0 < m)
    (hx : u.x = 2*(m:ℤ)+1) (hy : 0 < u.y) (hs : (m*(m+1)).primeFactors ⊆ S)
    (hw : (largeSupport S (m*(m+1))).card ≤ 5) : m ≤ K := by
  obtain ⟨f,n,fa,fb,_,hk,hn,h96,hu,_⟩ := sound r hr h2 hp hP hm hx hy hs
  have ht := List.all_eq_true.mp hc _ hk
  have he : r.d*f.y.natAbs*f.y.natAbs+1 = f.x.natAbs^2 := by
    have H : (r.d:ℤ)*f.y.natAbs*f.y.natAbs+1 = (f.x.natAbs:ℤ)^2 := by
      rw [Int.natAbs_of_nonneg (by omega : 0 ≤ f.x),Int.natAbs_of_nonneg fb.le]
      nlinarith only [f.prop]
    exact_mod_cast H
  unfold powers at ht
  rw [he,Nat.sqrt_eq'] at ht
  have fx : f.x = (f.x.natAbs:ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
  have fy : f.y = (f.y.natAbs:ℤ) := (Int.natAbs_of_nonneg fb.le).symm
  have hh := scan_sound fx fy fx fy (show n-1 < 96 by omega) ht
  rw [← pow_succ',Nat.sub_add_cancel hn,← hu,hx] at hh
  rw [show (2*(m:ℤ)+1).natAbs/2 = m by omega] at hh
  exact pass_sound hm hP hs hw hh

#print axioms pass_sound
#print axioms scan_sound
#print axioms ceiling
end PrimeComplete.Track2.InnerCert
