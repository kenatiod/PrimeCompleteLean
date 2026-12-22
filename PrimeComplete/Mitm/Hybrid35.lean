import PrimeComplete.Mitm.Hybrid

namespace PrimeComplete.Mitm.Hybrid

def primes35 : List ℕ := [47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]
def extra35 : List ℕ := [43,41,37]
def left35 : Weights := [⟨97, 76430042787743210774359023326842930181315⟩,⟨101, 44041866240065889772947476808141173629233⟩,⟨103, 23254368507637478767344186783686191005129⟩,⟨107, 37308410534060129486549084715259776846235⟩,⟨109, 94175620823852961194093757747824810230470⟩,⟨113, 79739063020078451213602885739087457315101⟩,⟨127, 69152754643446885678217752298993318658297⟩,⟨131, 113186475578795289238363744468759759199810⟩,⟨137, 40794159839432170781642721827342442128219⟩,⟨139, 36104418662765691597671755568230838518412⟩,⟨149, 88030679122072846276507476015584190621845⟩]
def right35 : Weights := [⟨47, 19413981408605149447103961408062230383208⟩,⟨53, 105449054679286932020472696044262539086151⟩,⟨59, 75393703224519574018096528095292517568687⟩,⟨61, 5609367579125668180413234751099947713181⟩,⟨67, 8511726923548899477741475617340716679205⟩,⟨71, 112450702173082643804528227169937918944990⟩,⟨73, 85933462228158067330074897670960386199645⟩,⟨79, 76519347608916815304961974473865531462929⟩,⟨83, 21986918703721494554551474365757224771344⟩,⟨89, 76892454455430507641619622430808272023380⟩]

set_option maxRecDepth 262144
set_option maxHeartbeats 0
set_option Elab.async false

theorem support35 : ∀ p ∈ primes35, p ∈ primeSupport 35 := by
  have hc : Nat.count Nat.Prime 151 = 35 := by decide
  have hn : Nat.nth Nat.Prime 35 = 151 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [primes35] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem extras35 : ∀ p ∈ extra35, p ∈ primeSupport 35 := by
  have hc : Nat.count Nat.Prime 151 = 35 := by decide
  have hn : Nat.nth Nat.Prime 35 = 151 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [extra35] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem valid35 : valid primes35 left35 right35 := by decide +kernel

theorem scan35 : Safe extra35 (modulus primes35) (2^125) left35 right35 0 0 := by
  apply of_scan
  decide +kernel

theorem block35_indexed : (2 : ℕ)^125 < A118478 35 :=
  bound primes35 extra35 left35 right35 extras35 support35 valid35 scan35

end PrimeComplete.Mitm.Hybrid
