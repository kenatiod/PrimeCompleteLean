import Mathlib

namespace PrimeComplete.OrderDeficit

noncomputable def ord (u z : ℕ) : ℕ := orderOf (u : ZMod z)

noncomputable def missing (K R : Finset ℕ) (u : ℕ) : Finset ℕ :=
  K \ R.image (ord u)

theorem project {u z h k : ℕ} (hh : 0 < h) (ho : ord u z = h*k) :
    ord (u^h) z = k := by
  unfold ord at *
  rw [Nat.cast_pow]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← pow_mul, ← ho, pow_orderOf_eq_one]
  · have aux := pow_orderOf_eq_one ((u : ZMod z)^h)
    rw [← pow_mul] at aux
    have hd := orderOf_dvd_of_pow_eq_one aux
    rw [ho] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hh hd

/-- Old missed orders inject into new misses together with orders at added primes. -/
theorem repair_bound (K L R T : Finset ℕ) (u h : ℕ) (hh : 0 < h)
    (liftK : ∀ k ∈ K, h*k ∈ L) :
    (missing K R (u^h)).card ≤ (missing L (R ∪ T) u).card + T.card := by
  let A := missing K R (u^h)
  let B := missing L (R ∪ T) u
  have sub : A.image (fun k => h*k) ⊆ B ∪ T.image (ord u) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hK, hn⟩ := Finset.mem_sdiff.mp hk
    by_cases ht : h*k ∈ T.image (ord u)
    · exact Finset.mem_union_right _ ht
    apply Finset.mem_union_left
    apply Finset.mem_sdiff.mpr
    refine ⟨liftK k hK, ?_⟩
    intro ho
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp ho
    rcases Finset.mem_union.mp hz with hr | hr
    · exact hn (Finset.mem_image.mpr ⟨z, hr, project hh he⟩)
    · exact ht (Finset.mem_image.mpr ⟨z, hr, he⟩)
  have inj : Function.Injective (fun k : ℕ => h*k) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  calc
    A.card = (A.image (fun k => h*k)).card := (Finset.card_image_of_injective A inj).symm
    _ ≤ (B ∪ T.image (ord u)).card := Finset.card_le_card sub
    _ ≤ B.card + (T.image (ord u)).card := Finset.card_union_le _ _
    _ ≤ B.card + T.card := Nat.add_le_add (Nat.le_refl _) Finset.card_image_le

/-- A lower bound on the minimum over old roots transfers to all new roots. -/
theorem minimum_repair (K L R T : Finset ℕ) (A B : Set ℕ) (h b : ℕ)
    (hh : 0 < h) (liftK : ∀ k ∈ K, h*k ∈ L)
    (maps : ∀ u ∈ B, u^h ∈ A)
    (lower : ∀ v ∈ A, b ≤ (missing K R v).card) :
    ∀ u ∈ B, b ≤ (missing L (R ∪ T) u).card + T.card := by
  intro u hu
  exact le_trans (lower _ (maps u hu)) (repair_bound K L R T u h hh liftK)

/-- At most one distinct required order is covered per prime. -/
theorem capacity (K R : Finset ℕ) (u : ℕ) :
    K.card ≤ (missing K R u).card + R.card := by
  have sub : K ⊆ missing K R u ∪ R.image (ord u) := by
    intro k hk
    by_cases ho : k ∈ R.image (ord u)
    · exact Finset.mem_union_right _ ho
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, ho⟩)
  exact le_trans (Finset.card_le_card sub)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (Nat.le_refl _) Finset.card_image_le))

/-- More than twice the number of primes in required orders forces a
deficit exceeding even the number of primes. -/
theorem surplus (K R : Finset ℕ) (u : ℕ) (h : 2 * R.card < K.card) :
    R.card < (missing K R u).card := by
  have := capacity K R u
  omega

end PrimeComplete.OrderDeficit

namespace PrimeComplete.OrderOverlap

/-- The common rows of two sets of n independent local coordinates
have room for b different orders when 2n >= |R| + b. -/
theorem common_rows (A B R : Finset ℕ) (n b : ℕ)
    (ha : A ⊆ R) (hb : B ⊆ R) (ca : A.card = n) (cb : B.card = n)
    (room : R.card + b ≤ 2*n) : b ≤ (A ∩ B).card := by
  have hu : (A ∪ B).card ≤ R.card := by
    apply Finset.card_le_card
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ha h
    · exact hb h
  have := Finset.card_union_add_card_inter A B
  omega

/-- Abstract final step. A simultaneous prescription on any at most
|K| common rows suffices to cover all of K. -/
theorem joint_cover {X : Type*} (K A B R : Finset ℕ) (n : ℕ)
    (value : X → ℕ → ℕ)
    (ha : A ⊆ R) (hb : B ⊆ R) (ca : A.card = n) (cb : B.card = n)
    (room : R.card + K.card ≤ 2*n)
    (realize : ∀ f : (↥K) → (↥(A ∩ B : Finset ℕ)), Function.Injective f →
      ∃ x : X, ∀ k : (↥K), value x (f k).val = k.val) :
    ∃ x : X, K ⊆ R.image (value x) := by
  have h : Fintype.card (↥K) ≤ Fintype.card (↥(A ∩ B : Finset ℕ)) := by
    simpa using common_rows A B R n K.card ha hb ca cb room
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨x,hx⟩ := realize f f.injective
  refine ⟨x, ?_⟩
  intro k hk
  let i : (↥K) := ⟨k,hk⟩
  exact Finset.mem_image.mpr ⟨(f i).val, ha (Finset.mem_inter.mp (f i).property).1, hx i⟩

end PrimeComplete.OrderOverlap
