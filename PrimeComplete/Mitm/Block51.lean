import PrimeComplete.Mitm.Scan

namespace PrimeComplete.Mitm

def primes51 : List ℕ := [79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233]
def left51 : Weights := [⟨79, 16578223539372602729912158536354722702862354001627685301563012148⟩,⟨83, 28928667180150184281714188289341875559814027364286061299313770194⟩,⟨89, 45372797196241683314169699814386567846878895830297494509802139053⟩,⟨97, 19127623894654128407450196661790715283457166171981083642610932401⟩,⟨101, 98334033848638317677672036070836717418215728479951674614634071231⟩,⟨103, 37086398128127222126381163716036252648393534639563551665713372645⟩,⟨107, 62219983828844682675581535815181782480602557580875245691769591543⟩,⟨109, 100128414343305475203597899416821337425544798633684032020143574900⟩,⟨113, 15453447311037588385404843945392602873464613169658845295852247312⟩,⟨127, 61015259732507171070916861699746482703644976112289820771959931193⟩,⟨131, 17495720643650857461147755096572827585272675120038377808710583431⟩,⟨137, 101173550347034868119956622016573560144658149451539274106193248711⟩,⟨139, 55747755295168422489254974358761174844337496160149692359992167349⟩,⟨149, 30031804275183367025830806207635876305688570811673418731410848069⟩,⟨151, 74446470717370236431178385215407493726926586374858981952990193073⟩]
def right51 : Weights := [⟨157, 61869155894548179296184918614177311743007012200341961441236485357⟩,⟨163, 44191644956180342859796520761019184137384618489001406524718581462⟩,⟨167, 23527179513959921239456177084527360961547173044226116266290023228⟩,⟨173, 95891766984964457408856069221843694709041978252189424422528251384⟩,⟨179, 101823325491127908666541483971195463975262121202734661165512485693⟩,⟨181, 48841644764477571302351704638183181664648344040706978934024730541⟩,⟨191, 25713605882403840621656947468037102621586242790482731783183467795⟩,⟨193, 98961114176090774067804659656780674165402436991581497968095268975⟩,⟨197, 12742230190795270372356341819186349894712731480946490775355327019⟩,⟨199, 102558666812039974928388742905179362851501488972380986164150074733⟩,⟨211, 60001121846291679074610987688449715185241158005891037955577979196⟩,⟨223, 15661341221051546973549303729411337441269069849071296129428734944⟩,⟨227, 60099103322798991173965699539832190415112241470658367236760185375⟩,⟨229, 953187525189545571807176509732185657588155724984415675999620058⟩,⟨233, 10305061699366803842842393253284874126457357387277867329798467494⟩]

set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem support51 : ∀ p ∈ primes51, p ∈ primeSupport 51 := by
  have hc : Nat.count Nat.Prime 239 = 51 := by decide
  have hn : Nat.nth Nat.Prime 51 = 239 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [primes51] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem valid51 : valid primes51 left51 right51 := by decide +kernel

set_option Elab.async false

theorem case51_0_0 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    0 0 := by
  apply of_scan
  decide +kernel

theorem case51_0_1 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    0 (0 + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_0_2 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    0 (0 + (right51[0]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_0_3 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    0 ((0 + (right51[0]!).2) + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_1_0 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[1]!).2) 0 := by
  apply of_scan
  decide +kernel

theorem case51_1_1 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[1]!).2) (0 + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_1_2 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[1]!).2) (0 + (right51[0]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_1_3 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[1]!).2) ((0 + (right51[0]!).2) + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_2_0 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[0]!).2) 0 := by
  apply of_scan
  decide +kernel

theorem case51_2_1 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[0]!).2) (0 + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_2_2 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[0]!).2) (0 + (right51[0]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_2_3 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    (0 + (left51[0]!).2) ((0 + (right51[0]!).2) + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_3_0 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    ((0 + (left51[0]!).2) + (left51[1]!).2) 0 := by
  apply of_scan
  decide +kernel

theorem case51_3_1 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    ((0 + (left51[0]!).2) + (left51[1]!).2) (0 + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_3_2 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    ((0 + (left51[0]!).2) + (left51[1]!).2) (0 + (right51[0]!).2) := by
  apply of_scan
  decide +kernel

theorem case51_3_3 : Safe (modulus primes51) (2^183) (left51.drop 2) (right51.drop 2)
    ((0 + (left51[0]!).2) + (left51[1]!).2) ((0 + (right51[0]!).2) + (right51[1]!).2) := by
  apply of_scan
  decide +kernel

theorem scan51 : Safe (modulus primes51) (2^183) left51 right51 0 0 := by
  apply splitL <;> apply splitL <;> apply splitR <;> apply splitR
  · exact case51_0_0
  · exact case51_0_1
  · exact case51_0_2
  · exact case51_0_3
  · exact case51_1_0
  · exact case51_1_1
  · exact case51_1_2
  · exact case51_1_3
  · exact case51_2_0
  · exact case51_2_1
  · exact case51_2_2
  · exact case51_2_3
  · exact case51_3_0
  · exact case51_3_1
  · exact case51_3_2
  · exact case51_3_3

theorem block51_indexed : (2 : ℕ)^183 < A118478 51 :=
  bound primes51 left51 right51 support51 valid51 scan51

end PrimeComplete.Mitm
