import PrimeComplete.Track1.ChebyshevTable03

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_601_607 : Nat.count (fun i => Nat.Prime (601+i)) 6 = 1 := by
  rw [prime_count_block_eq (by norm_num : 601+6 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_601_607 :
    (∏ p ∈ (Finset.Ico 601 607).filter Nat.Prime, p) = 601 := by
  rw [prime_product_block_eq (by norm_num : 607 ≤ 3969)]
  decide +kernel

theorem table_count_607 : Nat.count Nat.Prime 607 = 110 := by
  calc
    Nat.count Nat.Prime 607 =
        Nat.count Nat.Prime 601 + Nat.count (fun i => Nat.Prime (601+i)) 6 :=
      Nat.count_add Nat.Prime 601 6
    _ = _ := by rw [table_count_601, table_block_count_601_607] <;> decide +kernel

theorem table_product_607 : _root_.primorial 606 = 18987513553433624127672079908480539696116562421422512050643008938439920496654821147230212728639163646591865359213258700682418694258279722279115936763018402409229322983727990208105137343197131017382418121752539014548205231797083201183609942317809510 := by
  calc
    _root_.primorial 606 =
        _root_.primorial 600 * (∏ p ∈ (Finset.Ico 601 607).filter Nat.Prime, p) :=
      _root_.primorial_add 600 6
    _ = _ := by rw [table_product_601, table_block_product_601_607] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_607_608 : Nat.count (fun i => Nat.Prime (607+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 607+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_607_608 :
    (∏ p ∈ (Finset.Ico 607 608).filter Nat.Prime, p) = 607 := by
  rw [prime_product_block_eq (by norm_num : 608 ≤ 3969)]
  decide +kernel

theorem table_count_608 : Nat.count Nat.Prime 608 = 111 := by
  calc
    Nat.count Nat.Prime 608 =
        Nat.count Nat.Prime 607 + Nat.count (fun i => Nat.Prime (607+i)) 1 :=
      Nat.count_add Nat.Prime 607 1
    _ = _ := by rw [table_count_607, table_block_count_607_608] <;> decide +kernel

theorem table_product_608 : _root_.primorial 607 = 11525420726934209845496952504447687595542753389803464814740306425633031741469476436368739126283972333481262273042448031314228147414775791423423373615152170262402199051122890056319818367320658527551127799903791181830760575700829503118451234986910372570 := by
  calc
    _root_.primorial 607 =
        _root_.primorial 606 * (∏ p ∈ (Finset.Ico 607 608).filter Nat.Prime, p) :=
      _root_.primorial_add 606 1
    _ = _ := by rw [table_product_607, table_block_product_607_608] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_608_672 : Nat.count (fun i => Nat.Prime (608+i)) 64 = 10 := by
  rw [prime_count_block_eq (by norm_num : 608+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_608_672 :
    (∏ p ∈ (Finset.Ico 608 672).filter Nat.Prime, p) = 11205699844305040238484687623 := by
  rw [prime_product_block_eq (by norm_num : 672 ≤ 3969)]
  decide +kernel

theorem table_count_672 : Nat.count Nat.Prime 672 = 121 := by
  calc
    Nat.count Nat.Prime 672 =
        Nat.count Nat.Prime 608 + Nat.count (fun i => Nat.Prime (608+i)) 64 :=
      Nat.count_add Nat.Prime 608 64
    _ = _ := by rw [table_count_608, table_block_count_608_672] <;> decide +kernel

theorem table_product_672 : _root_.primorial 671 = 129150405245356758951128837939389870063162700601269812726926098829920304165120204220589959940818708176830946524771060295498039124201406810520856934647865088430953560875653428566985048570882677821329196481215292503014034401044680012107736697561649621856185162540641496254997701110 := by
  calc
    _root_.primorial 671 =
        _root_.primorial 607 * (∏ p ∈ (Finset.Ico 608 672).filter Nat.Prime, p) :=
      _root_.primorial_add 607 64
    _ = _ := by rw [table_product_608, table_block_product_608_672] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_672_736 : Nat.count (fun i => Nat.Prime (672+i)) 64 = 9 := by
  rw [prime_count_block_eq (by norm_num : 672+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_672_736 :
    (∏ p ∈ (Finset.Ico 672 736).filter Nat.Prime, p) = 40948124305572721782604393 := by
  rw [prime_product_block_eq (by norm_num : 736 ≤ 3969)]
  decide +kernel

theorem table_count_736 : Nat.count Nat.Prime 736 = 130 := by
  calc
    Nat.count Nat.Prime 736 =
        Nat.count Nat.Prime 672 + Nat.count (fun i => Nat.Prime (672+i)) 64 :=
      Nat.count_add Nat.Prime 672 64
    _ = _ := by rw [table_count_672, table_block_count_672_736] <;> decide +kernel

theorem table_product_736 : _root_.primorial 735 = 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403586976230 := by
  calc
    _root_.primorial 735 =
        _root_.primorial 671 * (∏ p ∈ (Finset.Ico 672 736).filter Nat.Prime, p) :=
      _root_.primorial_add 671 64
    _ = _ := by rw [table_product_672, table_block_product_672_736] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_736_800 : Nat.count (fun i => Nat.Prime (736+i)) 64 = 9 := by
  rw [prime_count_block_eq (by norm_num : 736+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_736_800 :
    (∏ p ∈ (Finset.Ico 736 800).filter Nat.Prime, p) = 88571217168420342711512797 := by
  rw [prime_product_block_eq (by norm_num : 800 ≤ 3969)]
  decide +kernel

theorem table_count_800 : Nat.count Nat.Prime 800 = 139 := by
  calc
    Nat.count Nat.Prime 800 =
        Nat.count Nat.Prime 736 + Nat.count (fun i => Nat.Prime (736+i)) 64 :=
      Nat.count_add Nat.Prime 736 64
    _ = _ := by rw [table_count_736, table_block_count_736_800] <;> decide +kernel

theorem table_product_800 : _root_.primorial 799 = 468405945691230122082552154507771119834390665276571642098039242897988331047759657246743920587707038738581673615379942781905304971093178687760838827377684382162234213457490285552993515609716889055339546621883883956670689571966765071949122838217955191272461334371217858490868099798621835205156211529050798512840706877961950179815310 := by
  calc
    _root_.primorial 799 =
        _root_.primorial 735 * (∏ p ∈ (Finset.Ico 736 800).filter Nat.Prime, p) :=
      _root_.primorial_add 735 64
    _ = _ := by rw [table_product_736, table_block_product_736_800] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_800_839 : Nat.count (fun i => Nat.Prime (800+i)) 39 = 6 := by
  rw [prime_count_block_eq (by norm_num : 800+39 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_800_839 :
    (∏ p ∈ (Finset.Ico 800 839).filter Nat.Prime, p) = 303929186933024711 := by
  rw [prime_product_block_eq (by norm_num : 839 ≤ 3969)]
  decide +kernel

theorem table_count_839 : Nat.count Nat.Prime 839 = 145 := by
  calc
    Nat.count Nat.Prime 839 =
        Nat.count Nat.Prime 800 + Nat.count (fun i => Nat.Prime (800+i)) 39 :=
      Nat.count_add Nat.Prime 800 39
    _ = _ := by rw [table_count_800, table_block_count_800_839] <;> decide +kernel

theorem table_product_839 : _root_.primorial 838 = 142362238228530100452472381012661049227615306041135602384311390729360372764398484807850162334772744087639904828171073665317251138229836528744776306701510012867123622953617400216516063525928797867671746561075462131223619055896753987425733020493817354699720874919856024320172639141643003249457566363448724516405175975846007180969981634156237646125410 := by
  calc
    _root_.primorial 838 =
        _root_.primorial 799 * (∏ p ∈ (Finset.Ico 800 839).filter Nat.Prime, p) :=
      _root_.primorial_add 799 39
    _ = _ := by rw [table_product_800, table_block_product_800_839] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_839_853 : Nat.count (fun i => Nat.Prime (839+i)) 14 = 1 := by
  rw [prime_count_block_eq (by norm_num : 839+14 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_839_853 :
    (∏ p ∈ (Finset.Ico 839 853).filter Nat.Prime, p) = 839 := by
  rw [prime_product_block_eq (by norm_num : 853 ≤ 3969)]
  decide +kernel

theorem table_count_853 : Nat.count Nat.Prime 853 = 146 := by
  calc
    Nat.count Nat.Prime 853 =
        Nat.count Nat.Prime 839 + Nat.count (fun i => Nat.Prime (839+i)) 14 :=
      Nat.count_add Nat.Prime 839 14
    _ = _ := by rw [table_count_839, table_block_count_839_853] <;> decide +kernel

theorem table_product_853 : _root_.primorial 852 = 119441917873736754279624327669622620301969241768512770400437256821933352749330328753786286198874332289529880150835530805201173704974832847616867321322566900795516719658084998781656977298254261410976595364742312728096616387897376595450190004194312760593065814057759204404624844239838479726294898178933479869263942643734800024833814591057083385099218990 := by
  calc
    _root_.primorial 852 =
        _root_.primorial 838 * (∏ p ∈ (Finset.Ico 839 853).filter Nat.Prime, p) :=
      _root_.primorial_add 838 14
    _ = _ := by rw [table_product_839, table_block_product_839_853] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_853_854 : Nat.count (fun i => Nat.Prime (853+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 853+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_853_854 :
    (∏ p ∈ (Finset.Ico 853 854).filter Nat.Prime, p) = 853 := by
  rw [prime_product_block_eq (by norm_num : 854 ≤ 3969)]
  decide +kernel

theorem table_count_854 : Nat.count Nat.Prime 854 = 147 := by
  calc
    Nat.count Nat.Prime 854 =
        Nat.count Nat.Prime 853 + Nat.count (fun i => Nat.Prime (853+i)) 1 :=
      Nat.count_add Nat.Prime 853 1
    _ = _ := by rw [table_count_853, table_block_count_853_854] <;> decide +kernel

theorem table_product_854 : _root_.primorial 853 = 101883955946297451400519551502188095117579763228541393151572980069109149895178770426979702127639805442968987768662707776836601170343532419017187825088149566378575761868346503960753401635410884983563035846125192757066413778876462235919012073577748784785885139391268601357144992136582223206529548146630258328482143075105784421183243846171692127489633798470 := by
  calc
    _root_.primorial 853 =
        _root_.primorial 852 * (∏ p ∈ (Finset.Ico 853 854).filter Nat.Prime, p) :=
      _root_.primorial_add 852 1
    _ = _ := by rw [table_product_853, table_block_product_853_854] <;> decide +kernel

end PrimeComplete.R17
