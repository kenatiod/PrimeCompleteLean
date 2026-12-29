import Mathlib

/-!
# Two-prime successors

Algebraic lemmas for the two-stage certificates. The first two concern
a lattice with basis (A,0), (B,C). The arithmetic which produces that
lattice, and the finite list of characters, are checked separately.
-/
namespace PrimeComplete.TwoPrimeSuccessor

/-- A triangular lattice written without negative natural exponents.
The coefficient of (A,0) is i-k. -/
def InLattice (A B C a b : ℕ) : Prop :=
  ∃ i j k : ℕ, a + A*k = A*i + B*j ∧ b = C*j

/-- Checking both generators suffices, and is necessary for a single
uniform return on the entire lattice. -/
theorem transfer_iff {G : Type*} [CommGroup G] (x y : G) (A B C : ℕ) :
    (∀ a b, InLattice A B C a b → x ^ a * y ^ b = 1) ↔
      x ^ A = 1 ∧ x ^ B * y ^ C = 1 := by
  constructor
  · intro h
    have ha := h A 0 ⟨1, 0, 0, by simp, by simp⟩
    exact ⟨by simpa using ha, h B C ⟨0, 1, 0, by simp, by simp⟩⟩
  · rintro ⟨hx, hy⟩ a b ⟨i, j, k, ha, hb⟩
    calc
      x ^ a * y ^ b = x ^ (a + A*k) * y ^ b := by
        rw [pow_add, pow_mul, hx, one_pow, mul_one]
      _ = (x ^ B * y ^ C) ^ j := by
        rw [ha, hb, pow_add, pow_mul, hx, one_pow, one_mul, mul_pow, pow_mul, pow_mul]
      _ = 1 := by rw [hy, one_pow]

/-- A common exponent divisor of the lattice forces a perfect power. -/
theorem forced_power {A B C a b d : ℕ} (p q : ℕ)
    (h : InLattice A B C a b) (hA : d ∣ A) (hB : d ∣ B) (hC : d ∣ C) :
    ∃ u v : ℕ, a = d*u ∧ b = d*v ∧ p^a * q^b = (p^u * q^v)^d := by
  obtain ⟨i,j,k,ha,hb⟩ := h
  have hsum : d ∣ a + A*k := by
    rw [ha]
    exact dvd_add (dvd_mul_of_dvd_left hA i) (dvd_mul_of_dvd_left hB j)
  have hda : d ∣ a := by
    have hk : d ∣ A*k := dvd_mul_of_dvd_left hA k
    simpa using Nat.dvd_sub hsum hk
  have hdb : d ∣ b := by rw [hb]; exact dvd_mul_of_dvd_left hC j
  obtain ⟨u,hu⟩ := hda
  obtain ⟨v,hv⟩ := hdb
  refine ⟨u,v,hu,hv,?_⟩
  rw [hu,hv,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm u d,Nat.mul_comm v d]

/-- A multiplicative character trivial on all prime factors is trivial
on their product. The monoid can include zero at non-unit inputs. -/
theorem character_obstruction {M : Type*} [CommMonoid M] (χ : ℕ →* M)
    {n : ℕ} (hn : n ≠ 0) (hχ : χ n ≠ 1) :
    ∃ r ∈ n.primeFactorsList, χ r ≠ 1 := by
  by_contra h
  push Not at h
  have aux : ∀ l : List ℕ, (∀ r ∈ l, χ r = 1) → χ l.prod = 1 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro ht
      rw [List.prod_cons, map_mul, ht a (by simp), one_mul]
      exact ih (fun r hr => ht r (List.mem_cons_of_mem a hr))
  have hv := aux n.primeFactorsList h
  rw [Nat.prod_primeFactorsList hn] at hv
  exact hχ hv

/-- A solution with square successor splits into two factors differing by two. -/
theorem split_square {m X : ℕ} (hx : 0 < X) (he : m+1 = X^2) :
    m = (X-1)*(X+1) := by
  cases X with
  | zero => omega
  | succ x =>
    rw [Nat.succ_sub_one]
    nlinarith

end PrimeComplete.TwoPrimeSuccessor
