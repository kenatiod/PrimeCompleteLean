import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Pell ranks, missing primes and cubic descent
Frozen statements. Each theorem has one intentional placeholder. No project imports.
The primitive-divisor input is the Pell specialization of Carmichael.
The smooth-part argument follows Luca and Najman (2011), step 6.
-/

namespace PellSupport
open Finset
noncomputable section

abbrev Quad (D : ℤ) (q : ℕ) := QuadraticAlgebra (ZMod q) (D : ZMod q) 0

def residue {D : ℤ} (h : Pell.Solution₁ D) (q : ℕ) : Quad D q :=
  ⟨(h.x : ZMod q), (h.y : ZMod q)⟩

/-- The square removes the sign ambiguity at a zero of the second coordinate.
The theorem `rank_spec` characterizes the rank by its multiples. -/
def rank {D : ℤ} (h : Pell.Solution₁ D) (q : ℕ) : ℕ :=
  orderOf ((residue h q)^2)

def capacity (D : ℤ) (q : ℕ) : ℕ := ((q : ℤ) - jacobiSym D q).toNat / 2

def external (D : ℤ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ ¬ (q : ℤ) ∣ D

def outside (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => q ≠ 2 ∧ ¬ (q : ℤ) ∣ D

def ranks {D : ℤ} (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  insert 1 (Q.image (rank h))

def dropRank (j d : ℕ) := d / d.gcd j

variable {D : ℤ}

/-- At an odd unramified prime the rank is the first positive occurrence. -/
theorem rank_spec (h : Pell.Solution₁ D) (q : ℕ) (hp : q.Prime)
    (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D) :
    0 < rank h q ∧ rank h q ∣ capacity D q ∧
      ∀ n : ℕ, (q : ℤ) ∣ (h^n).y ↔ rank h q ∣ n := by sorry

/-- The two inclusions have separate hypotheses. -/
theorem rank_inclusions (h : Pell.Solution₁ D) (hx : 1 < h.x) (hy : 0 < h.y)
    (ho : Odd h.x) (n : ℕ) (hn : 0 < n) (Q : Finset ℕ) (hv : external D Q) :
    ((∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q : ℤ) ∣ D → (q : ℤ) ∣ (h^n).y → q ∈ Q) →
      n.divisors ⊆ ranks h Q) ∧
    ((∀ q ∈ Q, (q : ℤ) ∣ (h^n).y) → ranks h Q ⊆ n.divisors) := by sorry

/-- Exact prime support forces a unique index for this base, even for empty Q. -/
theorem exact_index (h : Pell.Solution₁ D) (hx : 1 < h.x) (hy : 0 < h.y)
    (ho : Odd h.x) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (he : (h^n).x = 2*(m : ℤ)+1) (S : Finset ℕ)
    (hs : (m*(m+1)).primeFactors = S) :
    let Q := outside D S
    ranks h Q = n.divisors ∧ (ranks h Q).max = ↑n ∧ Q.lcm (rank h) = n := by sorry

/-- Every divisor of the transformed index has a preimage. -/
theorem divisor_image (n j : ℕ) (hn : 0 < n) :
    n.divisors.image (dropRank j) = (dropRank j n).divisors := by sorry

theorem rank_power (h : Pell.Solution₁ D) (q j : ℕ)
    (hp : q.Prime) (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D) :
    rank (h^j) q = dropRank j (rank h q) := by sorry

theorem transfer (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q)
    (n j : ℕ) (hn : 0 < n) (he : ranks h Q = n.divisors) :
    ranks (h^j) Q = (dropRank j n).divisors := by sorry

/-! ## Missing primes and arbitrary witnesses -/

def missing (h : Pell.Solution₁ D) (Q : Finset ℕ) (s : ℕ) : Finset ℕ :=
  Q.filter fun q => ¬ rank h q ∣ s

def viable (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  (ranks h Q).filter fun s => s.divisors ⊆ ranks h Q

/-- Count primes with multiplicity one per prime, including ties in rank.
The minimum always has a candidate because 1 is viable. -/
def deficitFloor (h : Pell.Solution₁ D) (Q : Finset ℕ) : ℕ :=
  ((viable h Q).image fun s => (missing h Q s).card).min' (by
    refine ⟨_,mem_image_of_mem _ (show 1 ∈ viable h Q from ?_)⟩
    have h1 : 1 ∈ ranks h Q := mem_insert_self _ _
    refine mem_filter.mpr ⟨h1,?_⟩
    intro d hd
    rw [Nat.eq_one_of_dvd_one (Nat.dvd_of_mem_divisors hd)]
    exact h1)

theorem missing_support (h : Pell.Solution₁ D) (S : Finset ℕ)
    (hp : ∀ q ∈ S, Nat.Prime q) (m n : ℕ) (hm : 0 < m)
    (he : (h^n).x = 2*(m : ℤ)+1) :
    missing h (outside D S) n = S \ (m*(m+1)).primeFactors := by sorry

/-- A zero floor characterizes the divisor-set test alone. -/
theorem zero_floor (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q) :
    deficitFloor h Q = 0 ↔ ∃ s : ℕ, 0 < s ∧ ranks h Q = s.divisors := by sorry

theorem power_floor (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q)
    (j : ℕ) : deficitFloor (h^j) Q ≤ deficitFloor h Q := by sorry

/-- No known relation between the witness and the pair is required beyond D. -/
theorem witness_deficit (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2)
    (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) (hs : (m*(m+1)).primeFactors ⊆ S) :
    deficitFloor g (outside D S) ≤ S.card - (m*(m+1)).primeFactors.card := by sorry

def primesThrough (P : ℕ) := (range (P+1)).filter Nat.Prime

/-- P is the actual greatest prime factor, so the right side is ι − ω. -/
theorem iota_omega (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2) (P : ℕ)
    (hP : P ∈ (m*(m+1)).primeFactors) (hb : ∀ q ∈ (m*(m+1)).primeFactors, q ≤ P) :
    deficitFloor g (outside D (primesThrough P)) ≤
      (primesThrough P).card - (m*(m+1)).primeFactors.card := by sorry

/-- A single failed witness test excludes exact support at every index. -/
theorem bad_shape (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q)
    (bad : ∀ s : ℕ, 0 < s → ranks g (outside D S) ≠ s.divisors) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors = S := by sorry

/-- The cofactor C need only avoid S. B can overestimate the smooth part. -/
theorem smooth_candidate (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hs : (m*(m+1)).primeFactors ⊆ S)
    (B C : ℕ) (hf : g.y.natAbs = B*C) (hc : ∀ p ∈ S, ¬ p ∣ C) :
    ∃ v : ℕ, 0 < v ∧ v ∣ B ∧ ∃ x : ℤ, 1 < x ∧ Odd x ∧ x^2 = 1 + D*(v : ℤ)^2 := by sorry

/-! ## Cubic descent -/

/-- Coordinate form of f = ((a + b√D)/2)³ with norm-one root. -/
def Cube (a b : ℤ) (f : Pell.Solution₁ D) : Prop :=
  a^2 - D*b^2 = 4 ∧ 2*f.x = a^3 - 3*a ∧ 2*f.y = b*(a^2-1)

def allowed (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  insert 2 (insert 3 (S.filter fun q =>
    3 < q ∧ ¬ (q : ℤ) ∣ D ∧ jacobiSym D q = jacobiSym (-3) q))

def Candidate (D : ℤ) (S : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ (k*(k+1)).primeFactors ⊆ allowed D S ∧
    ∃ e : ℤ, 0 < e ∧ (2*(k : ℤ)+1)^2 - D*e^2 = 4

/-- The trace recovered for the fundamental solution may differ from A. -/
theorem fundamental_cube (f : Pell.Solution₁ D) (hf : Pell.IsFundamental f)
    (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A) (hx : 2 < A) (hy : 0 < B) :
    ∃ k : ℕ, 0 < k ∧ ∃ e : ℤ, 0 < e ∧ Cube (2*(k : ℤ)+1) e f := by sorry

theorem coordinates (f : Pell.Solution₁ D) (k : ℕ) (e : ℤ)
    (hc : Cube (2*(k : ℤ)+1) e f) :
    f.x - 1 = 2*(2*(k : ℤ)-1)*((k : ℤ)+1)^2 ∧
    f.x + 1 = 2*(2*(k : ℤ)+3)*(k : ℤ)^2 ∧
    f.y = 2*e*(k : ℤ)*((k : ℤ)+1) := by sorry

theorem restricted_support (f : Pell.Solution₁ D) (k : ℕ) (e : ℤ)
    (hc : Cube (2*(k : ℤ)+1) e f) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hx : (f^n).x = 2*(m : ℤ)+1) (S : Finset ℕ) (hs : (m*(m+1)).primeFactors ⊆ S) :
    (k*(k+1)).primeFactors ⊆ allowed D S := by sorry

theorem descent (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2) (S : Finset ℕ)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    ∃ k, Candidate D S k ∧ D ≤ (2*(k : ℤ)+1)^2-4 ∧ D < 4*((k : ℤ)+1)^2 := by sorry

theorem exclude (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (S : Finset ℕ) (bad : ∀ k, ¬ Candidate D S k) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by sorry

theorem exclude_of_size (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (S : Finset ℕ) (K : ℕ)
    (hK : ∀ t : ℕ, 0 < t → (t*(t+1)).primeFactors ⊆ allowed D S → t ≤ K)
    (hD : (2*(K : ℤ)+1)^2-4 < D) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by sorry

theorem rank_dvd_third (f : Pell.Solution₁ D) (a b : ℤ) (hc : Cube a b f)
    (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D)
    (ht : 3 ∣ capacity D q) : rank f q ∣ capacity D q / 3 := by sorry

/-- The square of this specific reduced root has order three.
The root itself can have order six. -/
theorem inner_rank (f : Pell.Solution₁ D) (k : ℕ) (b : ℤ)
    (hc : Cube (2*(k : ℤ)+1) b f) (q : ℕ) (hp : q.Prime)
    (hq : 3 < q) (hd : q ∣ k*(k+1)) :
    ¬ (q : ℤ) ∣ D ∧ ¬ (q : ℤ) ∣ b ∧ jacobiSym D q = jacobiSym (-3) q ∧
    3 ∣ capacity D q ∧ rank f q = 1 ∧
    ∃ w : Quad D q, 2*w.re = ((2*(k : ℤ)+1 : ℤ) : ZMod q) ∧
      2*w.im = (b : ZMod q) ∧ w^3 = residue f q ∧ orderOf (w^2) = 3 := by sorry

end
end PellSupport
