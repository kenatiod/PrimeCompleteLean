import PrimeComplete.Track1.ChebyshevTable04

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_854_918 : Nat.count (fun i => Nat.Prime (854+i)) 64 = 9 := by
  rw [prime_count_block_eq (by norm_num : 854+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_854_918 :
    (∏ p ∈ (Finset.Ico 854 918).filter Nat.Prime, p) = 317665660751114489464757201 := by
  rw [prime_product_block_eq (by norm_num : 918 ≤ 3969)]
  decide +kernel

theorem table_count_918 : Nat.count Nat.Prime 918 = 156 := by
  calc
    Nat.count Nat.Prime 918 =
        Nat.count Nat.Prime 854 + Nat.count (fun i => Nat.Prime (854+i)) 64 :=
      Nat.count_add Nat.Prime 854 64
    _ = _ := by rw [table_count_854, table_block_count_854_918] <;> decide +kernel

theorem table_product_918 : _root_.primorial 917 = 32365034185618020010716991513958659767082943236694935729328906136551863378072625698564549664662002553551382345074856987881103473255815956621387223447804841155658305239172609952384690477550897152816216908432126258545416331558137240581301042339607841611309055744941010472200207903859708352679007908322424571268778054926384062108162417863979176373973320401208882140740392521915282470 := by
  calc
    _root_.primorial 917 =
        _root_.primorial 853 * (∏ p ∈ (Finset.Ico 854 918).filter Nat.Prime, p) :=
      _root_.primorial_add 853 64
    _ = _ := by rw [table_product_854, table_block_product_854_918] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_918_982 : Nat.count (fun i => Nat.Prime (918+i)) 64 = 9 := by
  rw [prime_count_block_eq (by norm_num : 918+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_918_982 :
    (∏ p ∈ (Finset.Ico 918 982).filter Nat.Prime, p) = 623223164280532280968350733 := by
  rw [prime_product_block_eq (by norm_num : 982 ≤ 3969)]
  decide +kernel

theorem table_count_982 : Nat.count Nat.Prime 982 = 165 := by
  calc
    Nat.count Nat.Prime 982 =
        Nat.count Nat.Prime 918 + Nat.count (fun i => Nat.Prime (918+i)) 64 :=
      Nat.count_add Nat.Prime 918 64
    _ = _ := by rw [table_count_918, table_block_count_918_982] <;> decide +kernel

theorem table_product_982 : _root_.primorial 981 = 20170639017208462590204428299795795904778876172706113680461995818733902763854571436764519587723181289040857662975237945229720210914594032240479434213810054623645459880986195160374400703963646912293166328422941059132368665975793811273549245951062497373617820459537205089476172964722944723933371415772751682600131915647856296754017214888221901205553110834376546922450310126257639990271547499457513943726550510 := by
  calc
    _root_.primorial 981 =
        _root_.primorial 917 * (∏ p ∈ (Finset.Ico 918 982).filter Nat.Prime, p) :=
      _root_.primorial_add 917 64
    _ = _ := by rw [table_product_918, table_block_product_918_982] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_982_1046 : Nat.count (fun i => Nat.Prime (982+i)) 64 = 10 := by
  rw [prime_count_block_eq (by norm_num : 982+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_982_1046 :
    (∏ p ∈ (Finset.Ico 982 1046).filter Nat.Prime, p) = 1142871499768586626176707456191 := by
  rw [prime_product_block_eq (by norm_num : 1046 ≤ 3969)]
  decide +kernel

theorem table_count_1046 : Nat.count Nat.Prime 1046 = 175 := by
  calc
    Nat.count Nat.Prime 1046 =
        Nat.count Nat.Prime 982 + Nat.count (fun i => Nat.Prime (982+i)) 64 :=
      Nat.count_add Nat.Prime 982 64
    _ = _ := by rw [table_count_982, table_block_count_982_1046] <;> decide +kernel

theorem table_product_1046 : _root_.primorial 1045 = 23052448464887805826016868198755924555064674137994998961195683845957554554501618891800056326225154163751094470291145996747091754559105196358468902459432197588463361264963725045992325119290694077168292367749311282269291094668272666501588865361807152178511072789205396851901156470197279999167891545522526687358578197155260542575139311361296598753999821593398767400869144118357076910574726485610227761446911045773822054576310323529373707410 := by
  calc
    _root_.primorial 1045 =
        _root_.primorial 981 * (∏ p ∈ (Finset.Ico 982 1046).filter Nat.Prime, p) :=
      _root_.primorial_add 981 64
    _ = _ := by rw [table_product_982, table_block_product_982_1046] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1046_1110 : Nat.count (fun i => Nat.Prime (1046+i)) 64 = 11 := by
  rw [prime_count_block_eq (by norm_num : 1046+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1046_1110 :
    (∏ p ∈ (Finset.Ico 1046 1110).filter Nat.Prime, p) = 2312025930729381256169445410273887 := by
  rw [prime_product_block_eq (by norm_num : 1110 ≤ 3969)]
  decide +kernel

theorem table_count_1110 : Nat.count Nat.Prime 1110 = 186 := by
  calc
    Nat.count Nat.Prime 1110 =
        Nat.count Nat.Prime 1046 + Nat.count (fun i => Nat.Prime (1046+i)) 64 :=
      Nat.count_add Nat.Prime 1046 64
    _ = _ := by rw [table_count_1046, table_block_count_1046_1110] <;> decide +kernel

theorem table_product_1110 : _root_.primorial 1109 = 53297858617623325429657339193330942931320836696583590099123659714413552537303185788464162778630219531986436239581904176621422680331124693839386284210872356825233820487987779740630380645706329428301667351537483951849880077754222141288176842871478586121947570919292724907603376560924109304431761595395995723131763160173428208658854989234970783013460642372042032836705710467003399217431470939518162842260299096121374117469170940098055070712354169023491587435797064701402670 := by
  calc
    _root_.primorial 1109 =
        _root_.primorial 1045 * (∏ p ∈ (Finset.Ico 1046 1110).filter Nat.Prime, p) :=
      _root_.primorial_add 1045 64
    _ = _ := by rw [table_product_1046, table_block_product_1046_1110] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1110_1174 : Nat.count (fun i => Nat.Prime (1110+i)) 64 = 7 := by
  rw [prime_count_block_eq (by norm_num : 1110+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1110_1174 :
    (∏ p ∈ (Finset.Ico 1110 1174).filter Nat.Prime, p) = 2559576487383076813441 := by
  rw [prime_product_block_eq (by norm_num : 1174 ≤ 3969)]
  decide +kernel

theorem table_count_1174 : Nat.count Nat.Prime 1174 = 193 := by
  calc
    Nat.count Nat.Prime 1174 =
        Nat.count Nat.Prime 1110 + Nat.count (fun i => Nat.Prime (1110+i)) 64 :=
      Nat.count_add Nat.Prime 1110 64
    _ = _ := by rw [table_count_1110, table_block_count_1110_1174] <;> decide +kernel

theorem table_product_1174 : _root_.primorial 1173 = 136419945745536161434968182656660304431267764518416320282696097376866072958627992538399971585864944556384211390938183008660047279171207590413579322024067055902725008937636466259733059139799062006109160771969313231788958505130766695200086067580052615817435290247450394644293866214246785812292259066138096318075123365781302009436887993882284347857069830672927847714264612577168799451599415698943329708786563761575228996810214445148970848715345300019173378823901456899903721770774926986609287470 := by
  calc
    _root_.primorial 1173 =
        _root_.primorial 1109 * (∏ p ∈ (Finset.Ico 1110 1174).filter Nat.Prime, p) :=
      _root_.primorial_add 1109 64
    _ = _ := by rw [table_product_1110, table_block_product_1110_1174] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1174_1238 : Nat.count (fun i => Nat.Prime (1174+i)) 64 = 10 := by
  rw [prime_count_block_eq (by norm_num : 1174+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1174_1238 :
    (∏ p ∈ (Finset.Ico 1174 1238).filter Nat.Prime, p) = 6786432584393499020304836157259 := by
  rw [prime_product_block_eq (by norm_num : 1238 ≤ 3969)]
  decide +kernel

theorem table_count_1238 : Nat.count Nat.Prime 1238 = 203 := by
  calc
    Nat.count Nat.Prime 1238 =
        Nat.count Nat.Prime 1174 + Nat.count (fun i => Nat.Prime (1174+i)) 64 :=
      Nat.count_add Nat.Prime 1174 64
    _ = _ := by rw [table_count_1174, table_block_count_1174_1238] <;> decide +kernel

theorem table_product_1238 : _root_.primorial 1237 = 925804764968699893513459652718195457522753143853212243704809235412721220417503721754054977608413804882180111276488227285857964384829138906893993277360871670504185665015673952154044455308944920196533623975411264072462284989229905707245330627809435626583534281886559887530300286110772094726715891280991135978938114595139789116628853238785707694843330050423885332247950335556064055316077173710563592037887175131967741715798585265996636099974493007818375784636048848891003491577090701026757060124908557815527551142394858244730 := by
  calc
    _root_.primorial 1237 =
        _root_.primorial 1173 * (∏ p ∈ (Finset.Ico 1174 1238).filter Nat.Prime, p) :=
      _root_.primorial_add 1173 64
    _ = _ := by rw [table_product_1174, table_block_product_1174_1238] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1238_1302 : Nat.count (fun i => Nat.Prime (1238+i)) 64 = 9 := by
  rw [prime_count_block_eq (by norm_num : 1238+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1238_1302 :
    (∏ p ∈ (Finset.Ico 1238 1302).filter Nat.Prime, p) = 9252789856629778336902750797 := by
  rw [prime_product_block_eq (by norm_num : 1302 ≤ 3969)]
  decide +kernel

theorem table_count_1302 : Nat.count Nat.Prime 1302 = 212 := by
  calc
    Nat.count Nat.Prime 1302 =
        Nat.count Nat.Prime 1238 + Nat.count (fun i => Nat.Prime (1238+i)) 64 :=
      Nat.count_add Nat.Prime 1238 64
    _ = _ := by rw [table_count_1238, table_block_count_1238_1302] <;> decide +kernel

theorem table_product_1302 : _root_.primorial 1301 = 8566276938521902317388249574598377078606903022517243324321948433184927121125349134916385848512228296678882883439982263529201163372832196456974052386395545715792680984607477311805371441890643314190913038843210384249622615975240249087303882400575558726739362532860579831140815966742743996238602797466806676167436990471720463451948862406450347990386804666972751815914624133977079583575408369128277985077747261830088746008905911018280613188168189966475182237954910375288905137020071358015202676064841966778013362545233212154096118108457158938412028549810 := by
  calc
    _root_.primorial 1301 =
        _root_.primorial 1237 * (∏ p ∈ (Finset.Ico 1238 1302).filter Nat.Prime, p) :=
      _root_.primorial_add 1237 64
    _ = _ := by rw [table_product_1238, table_block_product_1238_1302] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1302_1366 : Nat.count (fun i => Nat.Prime (1302+i)) 64 = 6 := by
  rw [prime_count_block_eq (by norm_num : 1302+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1302_1366 :
    (∏ p ∈ (Finset.Ico 1302 1366).filter Nat.Prime, p) = 5359159274884580813 := by
  rw [prime_product_block_eq (by norm_num : 1366 ≤ 3969)]
  decide +kernel

theorem table_count_1366 : Nat.count Nat.Prime 1366 = 218 := by
  calc
    Nat.count Nat.Prime 1366 =
        Nat.count Nat.Prime 1302 + Nat.count (fun i => Nat.Prime (1302+i)) 64 :=
      Nat.count_add Nat.Prime 1302 64
    _ = _ := by rw [table_count_1302, table_block_count_1302_1366] <;> decide +kernel

theorem table_product_1366 : _root_.primorial 1365 = 45908042506309544875014184536557329191510347878216574569525020113800303356963835145025837247289850659450500351865053390953154131879343799625068161278399347034943676528837169970120068812178843178906934938604125455796696194633422903856859444431219664760094405905256256299495208810778597764994606744890192910315096914415189493601837540408340050995131692347702780256342149769996469108777073821155862441349939090594901856494842370433745827710834585006757561442659192179941670471482550958434038773613617701156003758869224864173559872530209346593005873465277761581510140795530 := by
  calc
    _root_.primorial 1365 =
        _root_.primorial 1301 * (∏ p ∈ (Finset.Ico 1302 1366).filter Nat.Prime, p) :=
      _root_.primorial_add 1301 64
    _ = _ := by rw [table_product_1302, table_block_product_1302_1366] <;> decide +kernel

end PrimeComplete.R17
