import PrimeComplete.A118478Certificate.ThresholdWitness

/-! Finite witness-list extension. Every listed witness is prime and
outside the required support. A surviving allocation may be rejected by
any listed witness; no externally supplied leaf mapping is needed.
The modulus test fails closed. No effective x1z premise enters. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

def terminalWitnessList (ps : List ℕ) (T : ℕ) (qs : List ℕ) (a : ℕ) : Bool :=
  terminal ps T a || qs.any (fun q => decide (q ∣ a*(a+1)))

def witnessListCheck (ps : List ℕ) (T : ℕ) (qs : List ℕ) (ss : List Step) : Bool :=
  decide (T < cutModulus 1 ss) &&
    (frontier 1 0 ss).all (terminalWitnessList ps T qs)

theorem primeComplete_gt_of_witnessListCheck {r T : ℕ} {ps qs : List ℕ}
    {ss : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hqs : ∀ q ∈ qs, q.Prime ∧ q ∉ primeSupport r)
    (hv : valid ps 1 ss = true)
    (hh : witnessListCheck ps T qs ss = true) :
    ∀ k : ℕ, primeComplete r k → T < k := by
  intro k hk
  by_contra hn
  have hT : k ≤ T := by omega
  have had := admissible_iff_prime_allocations.mp (primeComplete_imp_admissible hk)
  have hall : Alloc ps k := fun p hp => had.2 p (hps p hp)
  have hh' : T < cutModulus 1 ss ∧
      (frontier 1 0 ss).all (terminalWitnessList ps T qs) = true := by
    simpa only [witnessListCheck, Bool.and_eq_true, decide_eq_true_eq] using hh
  obtain ⟨a,ha,hmod⟩ := frontier_complete ss hv hall Nat.modEq_one
  have ha' := frontier_canonical ss (by decide : 0 < (1 : ℕ))
    (by decide : (0 : ℕ) < 1) hv ha
  have he := terminal_unique hh'.1 ha' hT hmod
  have ht := List.all_eq_true.mp hh'.2 a ha
  have hf : terminal ps T a = false := by
    rw [← he]
    simp [terminal, had.1, hT, allAlloc_of_Alloc hall]
  have hsome : qs.any (fun q => decide (q ∣ a*(a+1))) = true := by
    simpa [terminalWitnessList, hf] using ht
  obtain ⟨q, hqmem, hd⟩ := List.any_eq_true.mp hsome
  have hdiv : q ∣ a*(a+1) := of_decide_eq_true hd
  obtain ⟨hq, hqout⟩ := hqs q hqmem
  apply hqout
  exact (primeComplete_iff_support.mp hk q hq).mp (by simpa [he] using hdiv)


end PrimeComplete.A118478Certificate.ThresholdTree
