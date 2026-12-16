import PrimeComplete.Track1.ChebyshevTable02

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_368_401 : Nat.count (fun i => Nat.Prime (368+i)) 33 = 5 := by
  rw [prime_count_block_eq (by norm_num : 368+33 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_368_401 :
    (∏ p ∈ (Finset.Ico 368 401).filter Nat.Prime, p) = 8361552555913 := by
  rw [prime_product_block_eq (by norm_num : 401 ≤ 3969)]
  decide +kernel

theorem table_count_401 : Nat.count Nat.Prime 401 = 78 := by
  calc
    Nat.count Nat.Prime 401 =
        Nat.count Nat.Prime 368 + Nat.count (fun i => Nat.Prime (368+i)) 33 :=
      Nat.count_add Nat.Prime 368 33
    _ = _ := by rw [table_count_368, table_block_count_368_401] <;> decide +kernel

theorem table_product_401 : _root_.primorial 400 = 101711813138816844924236837117014535397962326595284001750280202679841694874264008030110521904988877540733288496933299638087626005351064797010220112569797363528290 := by
  calc
    _root_.primorial 400 =
        _root_.primorial 367 * (∏ p ∈ (Finset.Ico 368 401).filter Nat.Prime, p) :=
      _root_.primorial_add 367 33
    _ = _ := by rw [table_product_368, table_block_product_368_401] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_401_409 : Nat.count (fun i => Nat.Prime (401+i)) 8 = 1 := by
  rw [prime_count_block_eq (by norm_num : 401+8 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_401_409 :
    (∏ p ∈ (Finset.Ico 401 409).filter Nat.Prime, p) = 401 := by
  rw [prime_product_block_eq (by norm_num : 409 ≤ 3969)]
  decide +kernel

theorem table_count_409 : Nat.count Nat.Prime 409 = 79 := by
  calc
    Nat.count Nat.Prime 409 =
        Nat.count Nat.Prime 401 + Nat.count (fun i => Nat.Prime (401+i)) 8 :=
      Nat.count_add Nat.Prime 401 8
    _ = _ := by rw [table_count_401, table_block_count_401_409] <;> decide +kernel

theorem table_product_409 : _root_.primorial 408 = 40786437068665554814618971683922828694582892964708884701862361274616519644579867220074319283900539893834048687270253154873138028145776983601098265140488742774844290 := by
  calc
    _root_.primorial 408 =
        _root_.primorial 400 * (∏ p ∈ (Finset.Ico 401 409).filter Nat.Prime, p) :=
      _root_.primorial_add 400 8
    _ = _ := by rw [table_product_401, table_block_product_401_409] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_409_410 : Nat.count (fun i => Nat.Prime (409+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 409+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_409_410 :
    (∏ p ∈ (Finset.Ico 409 410).filter Nat.Prime, p) = 409 := by
  rw [prime_product_block_eq (by norm_num : 410 ≤ 3969)]
  decide +kernel

theorem table_count_410 : Nat.count Nat.Prime 410 = 80 := by
  calc
    Nat.count Nat.Prime 410 =
        Nat.count Nat.Prime 409 + Nat.count (fun i => Nat.Prime (409+i)) 1 :=
      Nat.count_add Nat.Prime 409 1
    _ = _ := by rw [table_count_409, table_block_count_409_410] <;> decide +kernel

theorem table_product_410 : _root_.primorial 409 = 16681652761084211919179159418724436936084403222565933843061705761318156534633165693010396587115320816578125913093533540343113453511622786292849190442459895794911314610 := by
  calc
    _root_.primorial 409 =
        _root_.primorial 408 * (∏ p ∈ (Finset.Ico 409 410).filter Nat.Prime, p) :=
      _root_.primorial_add 408 1
    _ = _ := by rw [table_product_409, table_block_product_409_410] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_410_467 : Nat.count (fun i => Nat.Prime (410+i)) 57 = 10 := by
  rw [prime_count_block_eq (by norm_num : 410+57 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_410_467 :
    (∏ p ∈ (Finset.Ico 410 467).filter Nat.Prime, p) = 280397404498630450658992271 := by
  rw [prime_product_block_eq (by norm_num : 467 ≤ 3969)]
  decide +kernel

theorem table_count_467 : Nat.count Nat.Prime 467 = 90 := by
  calc
    Nat.count Nat.Prime 467 =
        Nat.count Nat.Prime 410 + Nat.count (fun i => Nat.Prime (410+i)) 57 :=
      Nat.count_add Nat.Prime 410 57
    _ = _ := by rw [table_count_410, table_block_count_410_467] <;> decide +kernel

theorem table_product_467 : _root_.primorial 466 = 4677492136955425281519937426128454234685227725149365904986290181439985622385431811441388070759331722463653363435049401912021447346969831994694700863301814601935485044229150510387831958439379310 := by
  calc
    _root_.primorial 466 =
        _root_.primorial 409 * (∏ p ∈ (Finset.Ico 410 467).filter Nat.Prime, p) :=
      _root_.primorial_add 409 57
    _ = _ := by rw [table_product_410, table_block_product_410_467] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_467_479 : Nat.count (fun i => Nat.Prime (467+i)) 12 = 1 := by
  rw [prime_count_block_eq (by norm_num : 467+12 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_467_479 :
    (∏ p ∈ (Finset.Ico 467 479).filter Nat.Prime, p) = 467 := by
  rw [prime_product_block_eq (by norm_num : 479 ≤ 3969)]
  decide +kernel

theorem table_count_479 : Nat.count Nat.Prime 479 = 91 := by
  calc
    Nat.count Nat.Prime 479 =
        Nat.count Nat.Prime 467 + Nat.count (fun i => Nat.Prime (467+i)) 12 :=
      Nat.count_add Nat.Prime 467 12
    _ = _ := by rw [table_count_467, table_block_count_467_479] <;> decide +kernel

theorem table_product_479 : _root_.primorial 478 = 2184388827958183606469810778001988127598001347644753877628597514732473285653996655943128229044607914390526120724168070692914015911034911541522425303161947419103871515655013288351117524591190137770 := by
  calc
    _root_.primorial 478 =
        _root_.primorial 466 * (∏ p ∈ (Finset.Ico 467 479).filter Nat.Prime, p) :=
      _root_.primorial_add 466 12
    _ = _ := by rw [table_product_467, table_block_product_467_479] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_479_480 : Nat.count (fun i => Nat.Prime (479+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 479+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_479_480 :
    (∏ p ∈ (Finset.Ico 479 480).filter Nat.Prime, p) = 479 := by
  rw [prime_product_block_eq (by norm_num : 480 ≤ 3969)]
  decide +kernel

theorem table_count_480 : Nat.count Nat.Prime 480 = 92 := by
  calc
    Nat.count Nat.Prime 480 =
        Nat.count Nat.Prime 479 + Nat.count (fun i => Nat.Prime (479+i)) 1 :=
      Nat.count_add Nat.Prime 479 1
    _ = _ := by rw [table_count_479, table_block_count_479_480] <;> decide +kernel

theorem table_product_480 : _root_.primorial 479 = 1046322248591969947499039362662952313119442645521837107384098209556854703828264398196758421712367190993062011826876505861905813621385722628389241720214572813750754455998751365120185294279180075991830 := by
  calc
    _root_.primorial 479 =
        _root_.primorial 478 * (∏ p ∈ (Finset.Ico 479 480).filter Nat.Prime, p) :=
      _root_.primorial_add 478 1
    _ = _ := by rw [table_product_479, table_block_product_479_480] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_480_544 : Nat.count (fun i => Nat.Prime (480+i)) 64 = 8 := by
  rw [prime_count_block_eq (by norm_num : 480+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_480_544 :
    (∏ p ∈ (Finset.Ico 480 544).filter Nat.Prime, p) = 4503326586285443249323 := by
  rw [prime_product_block_eq (by norm_num : 544 ≤ 3969)]
  decide +kernel

theorem table_count_544 : Nat.count Nat.Prime 544 = 100 := by
  calc
    Nat.count Nat.Prime 544 =
        Nat.count Nat.Prime 480 + Nat.count (fun i => Nat.Prime (480+i)) 64 :=
      Nat.count_add Nat.Prime 480 64
    _ = _ := by rw [table_count_480, table_block_count_480_544] <;> decide +kernel

theorem table_product_544 : _root_.primorial 543 = 4711930799906184953162487834760260422020574773409675520188634839616415335845034221205289256705544681972439104097777157991804380284218315038719444943990492579030720635990538452312528339864352999310398481791730017201031090 := by
  calc
    _root_.primorial 543 =
        _root_.primorial 479 * (∏ p ∈ (Finset.Ico 480 544).filter Nat.Prime, p) :=
      _root_.primorial_add 479 64
    _ = _ := by rw [table_product_480, table_block_product_480_544] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_544_601 : Nat.count (fun i => Nat.Prime (544+i)) 57 = 9 := by
  rw [prime_count_block_eq (by norm_num : 544+57 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_544_601 :
    (∏ p ∈ (Finset.Ico 544 601).filter Nat.Prime, p) = 6704937302709313493539939 := by
  rw [prime_product_block_eq (by norm_num : 601 ≤ 3969)]
  decide +kernel

theorem table_count_601 : Nat.count Nat.Prime 601 = 109 := by
  calc
    Nat.count Nat.Prime 601 =
        Nat.count Nat.Prime 544 + Nat.count (fun i => Nat.Prime (544+i)) 57 :=
      Nat.count_add Nat.Prime 544 57
    _ = _ := by rw [table_count_544, table_block_count_544_601] <;> decide +kernel

theorem table_product_601 : _root_.primorial 600 = 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004895703510 := by
  calc
    _root_.primorial 600 =
        _root_.primorial 543 * (∏ p ∈ (Finset.Ico 544 601).filter Nat.Prime, p) :=
      _root_.primorial_add 543 57
    _ = _ := by rw [table_product_544, table_block_product_544_601] <;> decide +kernel

end PrimeComplete.R17
