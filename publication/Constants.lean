module
public import Bridge
@[expose] public section
namespace R13Wall

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem stepP (i : ℕ) : P (i+1) = P i * Nat.nth Nat.Prime i := by
  unfold P
  rw [Finset.prod_range_succ]

theorem value0 : P 0 = 1 := by simp [P]

theorem nth0 : Nat.nth Nat.Prime 0 = 2 := by
  have eq : Nat.count Nat.Prime 2 = 0 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 2 by decide +kernel)
  rwa [eq] at h

theorem value1 : P 1 = 2 := by
  change P (0+1) = 2
  rw [stepP, value0, nth0]

theorem nth1 : Nat.nth Nat.Prime 1 = 3 := by
  have eq : Nat.count Nat.Prime 3 = 1 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 3 by decide +kernel)
  rwa [eq] at h

theorem value2 : P 2 = 6 := by
  change P (1+1) = 6
  rw [stepP, value1, nth1]

theorem nth2 : Nat.nth Nat.Prime 2 = 5 := by
  have eq : Nat.count Nat.Prime 5 = 2 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 5 by decide +kernel)
  rwa [eq] at h

theorem value3 : P 3 = 30 := by
  change P (2+1) = 30
  rw [stepP, value2, nth2]

theorem nth3 : Nat.nth Nat.Prime 3 = 7 := by
  have eq : Nat.count Nat.Prime 7 = 3 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 7 by decide +kernel)
  rwa [eq] at h

theorem value4 : P 4 = 210 := by
  change P (3+1) = 210
  rw [stepP, value3, nth3]

theorem nth4 : Nat.nth Nat.Prime 4 = 11 := by
  have eq : Nat.count Nat.Prime 11 = 4 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 11 by decide +kernel)
  rwa [eq] at h

theorem value5 : P 5 = 2310 := by
  change P (4+1) = 2310
  rw [stepP, value4, nth4]

theorem nth5 : Nat.nth Nat.Prime 5 = 13 := by
  have eq : Nat.count Nat.Prime 13 = 5 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 13 by decide +kernel)
  rwa [eq] at h

theorem value6 : P 6 = 30030 := by
  change P (5+1) = 30030
  rw [stepP, value5, nth5]

theorem nth6 : Nat.nth Nat.Prime 6 = 17 := by
  have eq : Nat.count Nat.Prime 17 = 6 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 17 by decide +kernel)
  rwa [eq] at h

theorem value7 : P 7 = 510510 := by
  change P (6+1) = 510510
  rw [stepP, value6, nth6]

theorem nth7 : Nat.nth Nat.Prime 7 = 19 := by
  have eq : Nat.count Nat.Prime 19 = 7 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 19 by decide +kernel)
  rwa [eq] at h

theorem value8 : P 8 = 9699690 := by
  change P (7+1) = 9699690
  rw [stepP, value7, nth7]

theorem nth8 : Nat.nth Nat.Prime 8 = 23 := by
  have eq : Nat.count Nat.Prime 23 = 8 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 23 by decide +kernel)
  rwa [eq] at h

theorem value9 : P 9 = 223092870 := by
  change P (8+1) = 223092870
  rw [stepP, value8, nth8]

theorem nth9 : Nat.nth Nat.Prime 9 = 29 := by
  have eq : Nat.count Nat.Prime 29 = 9 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 29 by decide +kernel)
  rwa [eq] at h

theorem value10 : P 10 = 6469693230 := by
  change P (9+1) = 6469693230
  rw [stepP, value9, nth9]

theorem nth10 : Nat.nth Nat.Prime 10 = 31 := by
  have eq : Nat.count Nat.Prime 31 = 10 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 31 by decide +kernel)
  rwa [eq] at h

theorem value11 : P 11 = 200560490130 := by
  change P (10+1) = 200560490130
  rw [stepP, value10, nth10]

theorem nth11 : Nat.nth Nat.Prime 11 = 37 := by
  have eq : Nat.count Nat.Prime 37 = 11 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 37 by decide +kernel)
  rwa [eq] at h

theorem value12 : P 12 = 7420738134810 := by
  change P (11+1) = 7420738134810
  rw [stepP, value11, nth11]

theorem nth12 : Nat.nth Nat.Prime 12 = 41 := by
  have eq : Nat.count Nat.Prime 41 = 12 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 41 by decide +kernel)
  rwa [eq] at h

theorem value13 : P 13 = 304250263527210 := by
  change P (12+1) = 304250263527210
  rw [stepP, value12, nth12]

theorem nth13 : Nat.nth Nat.Prime 13 = 43 := by
  have eq : Nat.count Nat.Prime 43 = 13 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 43 by decide +kernel)
  rwa [eq] at h

theorem value14 : P 14 = 13082761331670030 := by
  change P (13+1) = 13082761331670030
  rw [stepP, value13, nth13]

theorem nth14 : Nat.nth Nat.Prime 14 = 47 := by
  have eq : Nat.count Nat.Prime 47 = 14 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 47 by decide +kernel)
  rwa [eq] at h

theorem value15 : P 15 = 614889782588491410 := by
  change P (14+1) = 614889782588491410
  rw [stepP, value14, nth14]

theorem nth15 : Nat.nth Nat.Prime 15 = 53 := by
  have eq : Nat.count Nat.Prime 53 = 15 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 53 by decide +kernel)
  rwa [eq] at h

theorem value16 : P 16 = 32589158477190044730 := by
  change P (15+1) = 32589158477190044730
  rw [stepP, value15, nth15]

theorem nth16 : Nat.nth Nat.Prime 16 = 59 := by
  have eq : Nat.count Nat.Prime 59 = 16 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 59 by decide +kernel)
  rwa [eq] at h

theorem value17 : P 17 = 1922760350154212639070 := by
  change P (16+1) = 1922760350154212639070
  rw [stepP, value16, nth16]

theorem nth17 : Nat.nth Nat.Prime 17 = 61 := by
  have eq : Nat.count Nat.Prime 61 = 17 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 61 by decide +kernel)
  rwa [eq] at h

theorem value18 : P 18 = 117288381359406970983270 := by
  change P (17+1) = 117288381359406970983270
  rw [stepP, value17, nth17]

theorem nth18 : Nat.nth Nat.Prime 18 = 67 := by
  have eq : Nat.count Nat.Prime 67 = 18 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 67 by decide +kernel)
  rwa [eq] at h

theorem value19 : P 19 = 7858321551080267055879090 := by
  change P (18+1) = 7858321551080267055879090
  rw [stepP, value18, nth18]

theorem nth19 : Nat.nth Nat.Prime 19 = 71 := by
  have eq : Nat.count Nat.Prime 71 = 19 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 71 by decide +kernel)
  rwa [eq] at h

theorem value20 : P 20 = 557940830126698960967415390 := by
  change P (19+1) = 557940830126698960967415390
  rw [stepP, value19, nth19]

theorem nth20 : Nat.nth Nat.Prime 20 = 73 := by
  have eq : Nat.count Nat.Prime 73 = 20 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 73 by decide +kernel)
  rwa [eq] at h

theorem value21 : P 21 = 40729680599249024150621323470 := by
  change P (20+1) = 40729680599249024150621323470
  rw [stepP, value20, nth20]

theorem nth21 : Nat.nth Nat.Prime 21 = 79 := by
  have eq : Nat.count Nat.Prime 79 = 21 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 79 by decide +kernel)
  rwa [eq] at h

theorem value22 : P 22 = 3217644767340672907899084554130 := by
  change P (21+1) = 3217644767340672907899084554130
  rw [stepP, value21, nth21]

theorem nth22 : Nat.nth Nat.Prime 22 = 83 := by
  have eq : Nat.count Nat.Prime 83 = 22 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 83 by decide +kernel)
  rwa [eq] at h

theorem value23 : P 23 = 267064515689275851355624017992790 := by
  change P (22+1) = 267064515689275851355624017992790
  rw [stepP, value22, nth22]

theorem nth23 : Nat.nth Nat.Prime 23 = 89 := by
  have eq : Nat.count Nat.Prime 89 = 23 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 89 by decide +kernel)
  rwa [eq] at h

theorem value24 : P 24 = 23768741896345550770650537601358310 := by
  change P (23+1) = 23768741896345550770650537601358310
  rw [stepP, value23, nth23]

theorem nth24 : Nat.nth Nat.Prime 24 = 97 := by
  have eq : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 97 by decide +kernel)
  rwa [eq] at h

theorem value25 : P 25 = 2305567963945518424753102147331756070 := by
  change P (24+1) = 2305567963945518424753102147331756070
  rw [stepP, value24, nth24]

theorem nth25 : Nat.nth Nat.Prime 25 = 101 := by
  have eq : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 101 by decide +kernel)
  rwa [eq] at h

theorem value26 : P 26 = 232862364358497360900063316880507363070 := by
  change P (25+1) = 232862364358497360900063316880507363070
  rw [stepP, value25, nth25]

theorem nth26 : Nat.nth Nat.Prime 26 = 103 := by
  have eq : Nat.count Nat.Prime 103 = 26 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 103 by decide +kernel)
  rwa [eq] at h

theorem value27 : P 27 = 23984823528925228172706521638692258396210 := by
  change P (26+1) = 23984823528925228172706521638692258396210
  rw [stepP, value26, nth26]

theorem nth27 : Nat.nth Nat.Prime 27 = 107 := by
  have eq : Nat.count Nat.Prime 107 = 27 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 107 by decide +kernel)
  rwa [eq] at h

theorem value28 : P 28 = 2566376117594999414479597815340071648394470 := by
  change P (27+1) = 2566376117594999414479597815340071648394470
  rw [stepP, value27, nth27]

theorem nth28 : Nat.nth Nat.Prime 28 = 109 := by
  have eq : Nat.count Nat.Prime 109 = 28 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 109 by decide +kernel)
  rwa [eq] at h

theorem value29 : P 29 = 279734996817854936178276161872067809674997230 := by
  change P (28+1) = 279734996817854936178276161872067809674997230
  rw [stepP, value28, nth28]

theorem nth29 : Nat.nth Nat.Prime 29 = 113 := by
  have eq : Nat.count Nat.Prime 113 = 29 := by decide +kernel
  have h := Nat.nth_count (show Nat.Prime 113 by decide +kernel)
  rwa [eq] at h

theorem value30 : P 30 = 31610054640417607788145206291543662493274686990 := by
  change P (29+1) = 31610054640417607788145206291543662493274686990
  rw [stepP, value29, nth29]

theorem ceiling_bound : 4 * P 30 ≤ (ceilingX+1)^2 := by
  rw [value30]
  decide +kernel

def ps14 : List ℕ := [43,41,37,31,29,23,19,17,13,11,7,5,3,2]
theorem from14 (h : Region ps14 (ps14.prod^160) (2*500000000000) ceilingX 1 16384) :
    SmoothCap 14 500000000000 := by
  refine cap_of_region (ps := ps14) ?_ ?_ ceiling_bound h
  · intro p hp
    simp only [ps14, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [value14]
    decide +kernel
#print axioms from14

def ps16 : List ℕ := [53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
theorem from16 (h : Region ps16 (ps16.prod^160) (2*2000000000000) ceilingX 1 65536) :
    SmoothCap 16 2000000000000 := by
  refine cap_of_region (ps := ps16) ?_ ?_ ceiling_bound h
  · intro p hp
    simp only [ps16, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [value16]
    decide +kernel
#print axioms from16

def ps19 : List ℕ := [67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
theorem from19 (h : Region ps19 (ps19.prod^160) (2*3000000000000000) ceilingX 1 524288) :
    SmoothCap 19 3000000000000000 := by
  refine cap_of_region (ps := ps19) ?_ ?_ ceiling_bound h
  · intro p hp
    simp only [ps19, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [value19]
    decide +kernel
#print axioms from19

def ps21 : List ℕ := [73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
theorem from21 (h : Region ps21 (ps21.prod^160) (2*600000000000000000000) ceilingX 1 2097152) :
    SmoothCap 21 600000000000000000000 := by
  refine cap_of_region (ps := ps21) ?_ ?_ ceiling_bound h
  · intro p hp
    simp only [ps21, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [value21]
    decide +kernel
#print axioms from21
end R13Wall
