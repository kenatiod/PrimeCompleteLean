import PrimeComplete.Track2.InnerPowers

namespace PrimeComplete.Track2.InnerCert

def accepts (S : Finset ℕ) (K : ℕ) (r : Row) : Bool :=
  check r && r.keep.all (powers S K r.d)

def Bounded (S : Finset ℕ) (K d : ℕ) : Prop :=
  ∀ m z : ℕ, 0 < m → m*(m+1) = d*z^2 → (m*(m+1)).primeFactors ⊆ S →
    (largeSupport S (m*(m+1))).card ≤ 5 → m ≤ K

theorem block_ceiling {S : Finset ℕ} (h2 : 2 ∈ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (hP : ∀ p ∈ S, p ≤ 191)
    {K : ℕ} {rows : List Row} (hc : rows.all (accepts S K) = true) :
    ∀ d ∈ rows.map Row.d, Bounded S K d := by
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  have ht := List.all_eq_true.mp hc r hr
  rw [accepts,Bool.and_eq_true_iff] at ht
  intro m z hm he hs hw
  have hz : z ≠ 0 := by
    rintro rfl
    have hpos : 0 < m*(m+1) := by positivity
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at he
    omega
  have he' : (2*(m:ℤ)+1)^2 - (r.d:ℤ)*(2*(z:ℤ))^2 = 1 := by
    have h := congrArg (fun a : ℕ => (a:ℤ)) he
    push_cast at h
    nlinarith only [h]
  exact ceiling r ht.1 h2 hp hP ht.2 (u := Pell.Solution₁.mk (2*(m:ℤ)+1) (2*(z:ℤ)) he') hm rfl
    (by change 0 < 2*(z:ℤ); omega) hs hw

#print axioms block_ceiling
end PrimeComplete.Track2.InnerCert
