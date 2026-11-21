module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmppp

/-! Exact signed and affine deductions for rootpmmppmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint areaVars recordAt ScalarEnd)
open LowerCentralThreeCaps (containsBox containsBox_sound)
open CentralPairThreeCaps (CoordinateBound CoordinateCertificate RecordsHold Combination emptyBox emptyBox_sound)
open TwoLowerCentralTwoTop (pluckerConflict pluckerConflict_false)

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootpmmppmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,6) false]

def inputRootpmmppmpppm : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : inputRootpmmppmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp))) (boxRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpppm : List SignStep := [
   .box (0,5,8) false (52697194307/1000000000000),
   .box (0,6,8) false (9662621211/1000000000000),
   .box (0,6,9) true (-44654791573/500000000000),
   .box (0,7,8) false (-143041777541/1000000000000),
   .box (1,4,5) false (-1379817817/250000000000),
   .box (2,3,5) true (-1920274033/1000000000000),
   .box (2,4,5) true (1707/20000),
   .box (2,4,7) true (38273/500000),
   .box (3,5,9) false (2959965903/125000000000),
   .box (4,5,8) true (344352667/200000000000),
   .box (4,7,8) true (5353426887/125000000000),
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 8 3 true ⟨(0,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,4,7,8⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box]

def tableRootpmmppmpppm : List SFact := conclusions (initial ++ pathRootpmmppmpppm) traceRootpmmppmpppm

theorem signsRootpmmppmpppm_checked :
    replaySigns inputRootpmmppmpppm (initial ++ pathRootpmmppmpppm) traceRootpmmppmpppm = some tableRootpmmppmpppm := by decide +kernel

theorem signsRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : AllHold (SFact.Holds V) tableRootpmmppmpppm :=
  S.stage_signs hp (inputRootpmmppmpppm_sound S hp) signsRootpmmppmpppm_checked

def seedsRootpmmppmpppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(277824742143/1000000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(78473/250000)⟩ 0,(78473/250000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 1,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(525981/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(21657/125000)⟩ 2,(21657/125000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(219774323097/500000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 3,(444837/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(310377/1000000)⟩ 4,(310377/1000000)),
   (.ancestor ⟨69,true,(171651/500000)⟩ 5,(171651/500000)),
   (.ancestor ⟨78,true,(160301/500000)⟩ 6,(160301/500000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(525981/1000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(173331/1000000)⟩ 7,(173331/1000000)),
   (.floor (1,3,4) true,(120240525981/1000000000000)),
   (.ancestor ⟨146,true,(142869/500000)⟩ 8,(142869/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(31973/250000)⟩ 9,(31973/250000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 10,(124599/1000000)),
   (.ancestor ⟨159,true,(1863/15625)⟩ 11,(1863/15625)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨168,true,(8273/62500)⟩ 12,(8273/62500)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(308283/1000000)⟩ 13,(308283/1000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 14,(60101/500000)),
   (.ancestor ⟨256,true,(4211/40000)⟩ 15,(4211/40000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨278,true,(53279/500000)⟩ 16,(53279/500000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 17,(18341/125000)),
   (.ancestor ⟨345,true,(133027/1000000)⟩ 18,(133027/1000000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨467,true,(49869/500000)⟩ 19,(49869/500000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.ancestor ⟨478,true,(291323/1000000)⟩ 20,(291323/1000000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(311557/1000000)⟩ 21,(311557/1000000)),
   (.ancestor ⟨567,true,(124377/1000000)⟩ 22,(124377/1000000)),
   (.ancestor ⟨568,true,(50333/500000)⟩ 23,(50333/500000)),
   (.ancestor ⟨678,true,(19717/200000)⟩ 24,(19717/200000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.ancestor ⟨789,true,(50087/500000)⟩ 25,(50087/500000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,8) true .box,(242319742621/1000000000000)),
   (.cap (0,3,4) true .box,(201083767/250000000)),
   (.cap (0,4,6) false .box,(690044087601/1000000000000)),
   (.cap (0,4,8) false .box,(944378035231/1000000000000)),
   (.ancestor ⟨78,false,(409931/500000)⟩ 26,(409931/500000)),
   (.cap (1,2,3) true .box,(879759474019/1000000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,6) false .box,(3732086459/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.cap (1,6,9) true .box,(500218252603/1000000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,8) false .box,(36689544619/100000000000)),
   (.cap (2,4,8) false .box,(474019/1000000)),
   (.cap (2,8,9) true .box,(589820051069/1000000000000)),
   (.cap (3,4,6) true .box,(347061340399/1000000000000)),
   (.cap (3,7,8) true .box,(975484803/1562500000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.ancestor ⟨469,false,(13143/25000)⟩ 27,(13143/25000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootpmmppmpppm : Array Endpoint := #[
   ⟨16,true,(78473/250000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨26,true,(21657/125000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨67,true,(310377/1000000)⟩,
   ⟨69,true,(171651/500000)⟩,
   ⟨78,true,(160301/500000)⟩,
   ⟨126,true,(173331/1000000)⟩,
   ⟨146,true,(142869/500000)⟩,
   ⟨156,true,(31973/250000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨159,true,(1863/15625)⟩,
   ⟨168,true,(8273/62500)⟩,
   ⟨237,true,(308283/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨256,true,(4211/40000)⟩,
   ⟨278,true,(53279/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨345,true,(133027/1000000)⟩,
   ⟨467,true,(49869/500000)⟩,
   ⟨478,true,(291323/1000000)⟩,
   ⟨489,true,(311557/1000000)⟩,
   ⟨567,true,(124377/1000000)⟩,
   ⟨568,true,(50333/500000)⟩,
   ⟨678,true,(19717/200000)⟩,
   ⟨789,true,(50087/500000)⟩,
   ⟨78,false,(409931/500000)⟩,
   ⟨469,false,(13143/25000)⟩]

theorem seedsRootpmmppmpppm_checked :
    (seedsRootpmmppmpppm.all (fun (b,v) => b.check inputRootpmmppmpppm tableRootpmmppmpppm ancestorsRootpmmppmpppm v)) = true := by decide +kernel

private theorem ancestorRootpmmppmpppmValue0 :
    recordAt recordsRootpmmppmppp 182 = (⟨16,true,(78473/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue1 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue2 :
    recordAt recordsRootpmmppmppp 195 = (⟨26,true,(21657/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue3 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue4 :
    recordAt recordsRootpmmppmppp 215 = (⟨67,true,(310377/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue5 :
    recordAt recordsRootpmmppmppp 20 = (⟨69,true,(171651/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue6 :
    recordAt recordsRootpmmppmppp 207 = (⟨78,true,(160301/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue7 :
    recordAt recordsRootpmmppmppp 108 = (⟨126,true,(173331/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue8 :
    recordAt recordsRootpmmppmppp 211 = (⟨146,true,(142869/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue9 :
    recordAt recordsRootpmmppmppp 180 = (⟨156,true,(31973/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue10 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue11 :
    recordAt recordsRootpmmppmppp 154 = (⟨159,true,(1863/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue12 :
    recordAt recordsRootpmmppmppp 181 = (⟨168,true,(8273/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue13 :
    recordAt recordsRootpmmppmppp 208 = (⟨237,true,(308283/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue14 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue15 :
    recordAt recordsRootpmmppmppp 160 = (⟨256,true,(4211/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue16 :
    recordAt recordsRootpmmppmppp 133 = (⟨278,true,(53279/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue17 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue18 :
    recordAt recordsRootpmmppmppp 93 = (⟨345,true,(133027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue19 :
    recordAt recordsRootpmmppmppp 210 = (⟨467,true,(49869/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue20 :
    recordAt recordsRootpmmppmppp 213 = (⟨478,true,(291323/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue21 :
    recordAt recordsRootpmmppmppp 209 = (⟨489,true,(311557/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue22 :
    recordAt recordsRootpmmppmppp 214 = (⟨567,true,(124377/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue23 :
    recordAt recordsRootpmmppmppp 172 = (⟨568,true,(50333/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue24 :
    recordAt recordsRootpmmppmppp 176 = (⟨678,true,(19717/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue25 :
    recordAt recordsRootpmmppmppp 146 = (⟨789,true,(50087/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue26 :
    recordAt recordsRootpmmppmppp 99 = (⟨78,false,(409931/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppmValue27 :
    recordAt recordsRootpmmppmppp 79 = (⟨469,false,(13143/25000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : RecordsHold A ancestorsRootpmmppmpppm := by
  intro i hi
  have h : i < 28 := hi
  interval_cases i
  · change (⟨16,true,(78473/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue0 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 182)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 135)
  · change (⟨26,true,(21657/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue2 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 195)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 143)
  · change (⟨67,true,(310377/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue4 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 215)
  · change (⟨69,true,(171651/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue5 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 20)
  · change (⟨78,true,(160301/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue6 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 207)
  · change (⟨126,true,(173331/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue7 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 108)
  · change (⟨146,true,(142869/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue8 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 211)
  · change (⟨156,true,(31973/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue9 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 180)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 131)
  · change (⟨159,true,(1863/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue11 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 154)
  · change (⟨168,true,(8273/62500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue12 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 181)
  · change (⟨237,true,(308283/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue13 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 208)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 136)
  · change (⟨256,true,(4211/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue15 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 160)
  · change (⟨278,true,(53279/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue16 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 133)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 127)
  · change (⟨345,true,(133027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue18 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 93)
  · change (⟨467,true,(49869/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue19 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 210)
  · change (⟨478,true,(291323/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue20 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 213)
  · change (⟨489,true,(311557/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue21 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 209)
  · change (⟨567,true,(124377/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue22 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 214)
  · change (⟨568,true,(50333/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue23 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 172)
  · change (⟨678,true,(19717/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue24 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 176)
  · change (⟨789,true,(50087/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue25 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 146)
  · change (⟨78,false,(409931/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue26 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 99)
  · change (⟨469,false,(13143/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppmValue27 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppm) (by decide +kernel) hp)) 79)

def stepsRootpmmppmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [41,10,15],⟨23,true,(44907/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [85,39,36],⟨679,false,(314219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,44,53],⟨235,true,(11651/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [25,36,27,30,82],⟨127,true,(108913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [30,37,31,36,82],⟨178,true,(128701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,97,25,78],⟨245,true,(23361/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,4⟩)) [43,6,31,11,76],⟨128,true,(14971/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,98,19,24,16,26,67],⟨357,true,(46803/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 3 4 5 6)) [49,37,53,31,50,34,81],⟨456,true,(121107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,4,51,76],⟨136,true,(15127/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 3 6 9)) [15,60,22,51,17,57,76],⟨369,true,(21659/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,55,95,37,1,45,78],⟨68,true,(139383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [102,14,19],⟨37,true,(139803/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [47,98,39],⟨129,true,(294913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [99,39,66],⟨189,true,(103/320)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [103,57,62],⟨458,true,(314773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [95],⟨12,true,(44907/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [67,26,9,3,13,28,40],⟨345,true,(33257/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [67,26,9,3,106,37,45],⟨568,true,(103307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [67,26,9,3,23,99,46],⟨578,true,(33737/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [69,33,18,3,11,101,45],⟨258,true,(963/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,8,true⟩) [72,41,15,10,73,87],⟨268,false,(15391/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [77,114,20,19,2,30,31],⟨145,true,(38319/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [81,55,37,104,26,97,115],⟨256,true,(127553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,37,104,32,52,60],⟨469,true,(67857/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [82,56,36,30,68,74,15],⟨37,false,(22391/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [82,56,36,30,69,75],⟨67,false,(156689/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,56,36,30,26,100,118],⟨257,true,(113003/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [82,56,36,30,34,110,113],⟨578,true,(139797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,0,4,false⟩) [83,57,37,29,2,76],⟨46,false,(330683/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,8,true⟩) [83,58,99,30,70,76],⟨78,false,(102239/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [85,64,39,36,101,45,48],⟨278,true,(21593/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,4,9,true⟩) [85,64,39,36,84,93],⟨479,false,(199053/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,63,55,54,97,122,115],⟨256,true,(16197/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [92,65,105,55,42,126,47],⟨267,true,(61389/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,0,2,false⟩) [94,65,119,57,8,11,12],⟨26,true,(9743/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [94,65,119,57,25,101,108],⟨126,true,(195733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [94,65,119,57,117,34,35],⟨156,true,(129711/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [94,65,119,57,31,109],⟨168,true,(132743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [132,3,18],⟨16,true,(315711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [41,130,15],⟨23,true,(19043/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [41,131,104],⟨123,true,(440003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,128,53],⟨235,true,(39447/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [41,129,54],⟨237,true,(154389/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,119,65],⟨489,true,(160857/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [25,36,131,30,82],⟨127,true,(56201/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [30,133,31,36,82],⟨178,true,(3219/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,137,25,78],⟨245,true,(201417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,140,19,136,107,26,67],⟨357,true,(100009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [126,32,48,30,47,31,79],⟨789,true,(100323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 3 4 5 6)) [112,133,53,31,50,34,81],⟨456,true,(121171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,134,51,76],⟨136,true,(151449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 3 6 9)) [15,139,22,51,17,57,76],⟨369,true,(21859/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [111,55,135,133,1,45,78],⟨68,true,(1891/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [29,144,36,139,30,65,86],⟨467,true,(12653/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [143,14,19],⟨37,true,(286009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [47,140,39],⟨129,true,(149201/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [149,30,36],⟨146,true,(35903/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [141,39,144],⟨189,true,(322083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [145,57,113],⟨458,true,(158739/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [149,57,63],⟨478,true,(292809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [135],⟨12,true,(19043/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [67,26,9,3,148,133,45],⟨568,true,(52391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [121,61,19,18,7,38,39],⟨159,true,(120599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [125,123,20,19,2,30,31],⟨145,true,(96463/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [80,47,39,140,133,45,65],⟨678,true,(49319/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [81,55,133,146,26,137,115],⟨256,true,(131817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,133,146,32,52,139],⟨469,true,(137751/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [82,149,36,30,69,124],⟨67,false,(62229/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,149,36,30,26,142,161],⟨257,true,(11593/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [82,149,36,30,34,154,157],⟨578,true,(141267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,0,4,false⟩) [83,57,133,152,2,76],⟨46,false,(330473/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,8,true⟩) [83,155,141,30,70,76],⟨78,false,(408899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,160,55,54,137,164,115],⟨256,true,(33467/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [92,65,147,55,138,126,47],⟨267,true,(61431/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [94,65,162,57,25,101,151],⟨126,true,(196189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [94,65,162,57,159,34,158],⟨156,true,(16353/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [94,65,162,57,31,153],⟨168,true,(13277/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [171,3,18],⟨16,true,(39603/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [41,170,146],⟨123,true,(220319/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,168,53],⟨235,true,(79967/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [41,169,54],⟨237,true,(154431/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,162,65],⟨489,true,(323751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [25,36,170,30,82],⟨127,true,(112473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [30,172,31,36,82],⟨178,true,(32191/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,175,25,78],⟨245,true,(203983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,178,19,174,150,26,67],⟨357,true,(1576/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 3 4 5 6)) [112,172,53,31,50,34,81],⟨456,true,(15147/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,173,51,76],⟨136,true,(151559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 3 6 9)) [15,177,22,51,17,57,76],⟨369,true,(13687/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [156,55,135,172,1,45,78],⟨68,true,(6143/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [152,144,36,177,30,65,86],⟨467,true,(50867/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [181,14,19],⟨37,true,(17929/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [47,178,39],⟨129,true,(298473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [186,30,36],⟨146,true,(143867/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [30,83,179],⟨478,false,(155389/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [179,39,144],⟨189,true,(322087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [182,57,157],⟨458,true,(159479/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [186,57,160],⟨478,true,(73343/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [67,26,9,3,185,172,45],⟨568,true,(105061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [70,34,20,3,21,36,160],⟨567,true,(62191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [163,195,19,18,7,38,39],⟨159,true,(120797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [167,165,20,19,2,30,31],⟨145,true,(24159/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [80,47,39,178,172,45,65],⟨678,true,(49321/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,172,183,32,52,177],⟨469,true,(138183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [82,186,36,30,69,166],⟨67,false,(38889/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,186,36,30,26,180,168],⟨257,true,(116649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [82,186,36,30,34,192,194],⟨578,true,(70851/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,8,true⟩) [83,193,179,30,70,76],⟨78,false,(163551/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,198,55,54,175,201,115],⟨256,true,(26931/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [92,65,184,55,176,126,47],⟨267,true,(122877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [94,65,199,57,25,101,188],⟨126,true,(98099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [94,65,199,57,197,34,196],⟨156,true,(26201/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [94,65,199,57,31,191],⟨168,true,(132771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [207,3,18],⟨16,true,(63401/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,18,195],⟨67,true,(155191/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [41,206,183],⟨123,true,(440757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,204,53],⟨235,true,(64131/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [41,205,54],⟨237,true,(308877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [182,57,194],⟨458,true,(319237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,199,65],⟨489,true,(324183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [25,36,206,30,82],⟨127,true,(4499/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,212,25,78],⟨245,true,(102227/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,216,19,211,187,26,67],⟨357,true,(100981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,209,51,76],⟨136,true,(151577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 3 6 9)) [15,215,22,51,17,57,76],⟨369,true,(54769/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [156,55,135,208,1,45,78],⟨68,true,(19197/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [189,144,36,215,30,65,86],⟨467,true,(6367/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [218,14,19],⟨37,true,(286981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [55,15,221],⟨38,true,(42447/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [47,216,39],⟨129,true,(11939/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [222,30,36],⟨146,true,(4498/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [222,57,198],⟨478,true,(146757/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [70,34,20,3,210,36,198],⟨567,true,(124383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [200,228,19,18,7,38,39],⟨159,true,(151/1250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [203,202,20,19,2,30,31],⟨145,true,(6043/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,208,219,32,52,215],⟨469,true,(138273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,222,36,30,26,217,204],⟨257,true,(23369/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [82,222,36,30,34,214,194],⟨578,true,(567/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,0,4,false⟩) [83,57,208,226,2,76],⟨46,false,(132183/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,8,true⟩) [83,227,179,30,70,76],⟨78,false,(51109/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,198,55,54,212,232,115],⟨256,true,(16851/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [92,65,220,55,213,126,47],⟨267,true,(384/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [94,65,231,57,25,101,225],⟨126,true,(196199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [94,65,231,57,230,34,229],⟨156,true,(131021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [239,3,18],⟨16,true,(317021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,18,228],⟨67,true,(310383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [41,238,219],⟨123,true,(55097/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,236,53],⟨235,true,(40101/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,231,65],⟨489,true,(324273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,243,25,78],⟨245,true,(40909/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,216,19,242,223,26,67],⟨357,true,(100997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,240,51,76],⟨136,true,(75789/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [226,144,36,244,30,65,86],⟨467,true,(20381/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [246,14,19],⟨37,true,(286997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [41,238,247],⟨123,true,(440777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [248,30,36],⟨146,true,(57581/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [248,57,198],⟨478,true,(293547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [70,34,20,3,241,36,198],⟨567,true,(3887/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [235,233,20,19,2,30,31],⟨145,true,(48347/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,208,247,32,52,244],⟨469,true,(138291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [82,248,36,30,69,234],⟨67,false,(622219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,248,36,30,26,245,236],⟨257,true,(116883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,8,true⟩) [83,252,179,30,70,76],⟨78,false,(817741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,198,55,54,243,257,115],⟨256,true,(67419/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [94,65,255,57,254,34,229],⟨156,true,(131023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [260,3,18],⟨16,true,(317023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,18,253],⟨67,true,(19399/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,259,53],⟨235,true,(160419/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,255,65],⟨489,true,(324291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,263,25,78],⟨245,true,(204563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,216,19,250,249,26,67],⟨357,true,(100999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 3 6)) [1,57,15,31,261,51,76],⟨136,true,(151579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [251,144,36,264,30,65,86],⟨467,true,(101913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [266,14,19],⟨37,true,(286999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [41,238,267],⟨123,true,(220389/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [268,30,36],⟨146,true,(287913/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,4,9,false⟩) [81,55,208,267,32,52,264],⟨469,true,(27659/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,268,36,30,26,265,259],⟨257,true,(116891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [82,268,36,30,34,214,194],⟨578,true,(17719/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,198,55,54,263,273,115],⟨256,true,(33711/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [19,20,274],⟨78,true,(40969/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,275,53],⟨235,true,(80211/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [57,272,65],⟨489,true,(64859/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [40,26,277,25,78],⟨245,true,(204567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [14,216,19,270,269,26,67],⟨357,true,(101/1000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [271,144,36,278,30,65,86],⟨467,true,(50957/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [280,14,19],⟨37,true,(287/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [281,30,36],⟨146,true,(143957/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [57,83,283],⟨168,false,(231203/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [281,57,198],⟨478,true,(73389/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [82,281,36,30,26,279,275],⟨257,true,(29223/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,6,8,false⟩) [82,281,36,30,284,57],⟨678,false,(18993/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,8,9,true⟩) [82,281,36,30,86,278,65],⟨789,false,(15693/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,8,true⟩) [83,285,179,30,83],⟨178,false,(114191/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [91,198,55,54,277,286,115],⟨256,true,(26969/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,1,7,false⟩) [190,198,57,281,30,289],⟨167,false,(301173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [286,9,19],⟨27,true,(75723/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [41,290,53],⟨235,true,(64169/200000)⟩⟩]

def recordsRootpmmppmpppm : Array Endpoint := recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 199

private theorem areaRootpmmppmpppmSlice0 :
    runArea tableRootpmmppmpppm (seedRecords seedsRootpmmppmpppm) ((stepsRootpmmppmpppm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 20) := by decide +kernel

private theorem areaRootpmmppmpppmSlice1 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 20) ((stepsRootpmmppmpppm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 40) := by decide +kernel

private theorem areaRootpmmppmpppmSlice2 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 40) ((stepsRootpmmppmpppm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 60) := by decide +kernel

private theorem areaRootpmmppmpppmSlice3 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 60) ((stepsRootpmmppmpppm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 80) := by decide +kernel

private theorem areaRootpmmppmpppmSlice4 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 80) ((stepsRootpmmppmpppm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 100) := by decide +kernel

private theorem areaRootpmmppmpppmSlice5 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 100) ((stepsRootpmmppmpppm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 120) := by decide +kernel

private theorem areaRootpmmppmpppmSlice6 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 120) ((stepsRootpmmppmpppm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 140) := by decide +kernel

private theorem areaRootpmmppmpppmSlice7 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 140) ((stepsRootpmmppmpppm.drop 140).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 160) := by decide +kernel

private theorem areaRootpmmppmpppmSlice8 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 160) ((stepsRootpmmppmpppm.drop 160).take 20) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 180) := by decide +kernel

private theorem areaRootpmmppmpppmSlice9 :
    runArea tableRootpmmppmpppm (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 180) ((stepsRootpmmppmpppm.drop 180).take 19) =
      some (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 199) := by decide +kernel

theorem recordsRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : RecordsHold A recordsRootpmmppmpppm := by
  have hsigns := signsRootpmmppmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpppm_sound S hp) (ancestorsRootpmmppmpppm_sound S hp) seedsRootpmmppmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 20) :=
    S.run_area hsigns hbase areaRootpmmppmpppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 40) :=
    S.run_area hsigns h0 areaRootpmmppmpppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 60) :=
    S.run_area hsigns h1 areaRootpmmppmpppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 80) :=
    S.run_area hsigns h2 areaRootpmmppmpppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 100) :=
    S.run_area hsigns h3 areaRootpmmppmpppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 120) :=
    S.run_area hsigns h4 areaRootpmmppmpppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 140) :=
    S.run_area hsigns h5 areaRootpmmppmpppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 160) :=
    S.run_area hsigns h6 areaRootpmmppmpppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 180) :=
    S.run_area hsigns h7 areaRootpmmppmpppmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmpppm stepsRootpmmppmpppm 199) :=
    S.run_area hsigns h8 areaRootpmmppmpppmSlice9
  exact h9

def factorsRootpmmppmpppm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 25 8 156 2,[((-5290616564629149/50000000000000000),[]),((906841/1000000),[0,1]),((-906841/1000000),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.quadArea (9,1,0,6) false (.original (.scalar 71)) [5,7] 7 38 22 261,[((-25947/1000000),[]),((2145642193/6250000000),[0,6]),((-2145642193/6250000000),[0,12]),((2504357807/6250000000),[6,13]),((-2504357807/6250000000),[7,12])]⟩,
   ⟨.quadArea (1,0,6,9) true (.original (.scalar 71)) [5,7] 261 7 38 22,[((-29483139/1000000000),[]),((-2145642193/6250000000),[0,6]),((93/125),[6,13]),((-93/125),[7,12])]⟩,
   ⟨.quadArea (8,7,0,2) false (.original (.scalar 258)) [5] 276 126 11 292,[((-7042239/250000000),[]),((-368741/1000000),[1,9]),((817741/1000000),[1,11]),((-368741/1000000),[8,11]),((368741/1000000),[9,10])]⟩,
   ⟨.quadArea (3,4,1,6) true (.original (.scalar 90)) [7] 28 50 267 283,[((-113121028517233/1000000000000000),[]),((101938659601/1000000000000),[0]),((347061340399/1000000000000),[0,3]),((-449/1000),[0,6]),((101938659601/1000000000000),[2,3]),((-449/1000),[3,7]),((449/1000),[6])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,120,280,19,14,0,1,5⟩,[((-93/1000),[0]),((22391/31250),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (2,6,8) false 116,[((15391/50000),[]),(1,[1,7]),((-1),[1,11]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (7,8,9) true 288,[((15693/40000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,5) true 293,[((-64169/200000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 41,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 47,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 237,[((-384/3125),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 45,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 52,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 50,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 55,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 59,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,8,9) false 278,[((-64859/200000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) true 57,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 32,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 39,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 36,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 38,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 135,[((-19043/50000),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,7) true 282,[((-287/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,8) false 224,[((-42447/125000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 14,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) false 15,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (6,7,8) true 198,[((-49321/500000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 64,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 65,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,2,8,6,9) true true (.original (.scalar 96)),[((1023/1000),[1,7]),((-314219/1000000),[1,9]),((-708781/1000000),[1,13]),((1023/1000),[6,9]),((-1023/1000),[7,8]),((708781/1000000),[8,13]),((-708781/1000000),[9,12])]⟩,
   ⟨.pentagon (7,6,3,4,9) true false (.original (.scalar 96)),[((-1023/1000),[3,7]),((708781/1000000),[3,9]),((314219/1000000),[3,13]),((1023/1000),[6]),((-1023/1000),[6,13]),((1023/1000),[7,12]),((-708781/1000000),[8]),((708781/1000000),[8,13]),((-708781/1000000),[9,12]),((-314219/1000000),[12])]⟩,
   ⟨.pentagon (7,6,3,4,9) true true (.original (.scalar 127)),[((-1023/1000),[3,7]),((1023/1000),[3,9]),((1023/1000),[6]),((-199053/500000),[6,9]),((-312447/500000),[6,13]),((199053/500000),[7,8]),((312447/500000),[7,12]),((-1023/1000),[8]),((312447/500000),[8,13]),((-312447/500000),[9,12])]⟩,
   ⟨.pentagon (1,2,8,6,9) true true (.original (.scalar 85)),[((-500218252603/1000000000000),[0,1]),((1023/1000),[0,6]),((-522781747397/1000000000000),[0,12]),((1023/1000),[1,7]),((-522781747397/1000000000000),[1,13])]⟩,
   ⟨.pentagon (3,4,9,1,6) true false (.original (.scalar 90)),[((-675938659601/1000000000000),[0]),((1023/1000),[0,3]),((-347061340399/1000000000000),[0,6]),((-675938659601/1000000000000),[2,6]),((-1023/1000),[3,7]),((1023/1000),[6]),((675938659601/1000000000000),[7])]⟩,
   ⟨.pentagon (1,0,2,4,9) true false (.original (.scalar 71)),[((3889392193/6250000000),[0,3]),((-3889392193/6250000000),[0,12]),((2504357807/6250000000),[3,13]),((-2504357807/6250000000),[12])]⟩,
   ⟨.pentagon (4,9,0,2,8) true true (.original (.scalar 88)),[((1023/1000),[1]),((-1023/1000),[1,13]),((548981/1000000),[3,11]),((474019/1000000),[3,13]),((-548981/1000000),[10]),((548981/1000000),[10,13]),((-548981/1000000),[11,12]),((-474019/1000000),[12])]⟩,
   ⟨.pentagon (9,1,0,2,8) true true (.original (.scalar 89)),[((-1023/1000),[0,1]),((433179948931/1000000000000),[0,10]),((589820051069/1000000000000),[0,12]),((1023/1000),[1,13]),((-433179948931/1000000000000),[10,13]),((433179948931/1000000000000),[11,12])]⟩,
   ⟨.pentagon (0,2,8,6,7) true true (.original (.scalar 256)),[((1023/1000),[1,7]),((-400781/1000000),[1,9])]⟩,
   ⟨.pentagon (6,7,0,2,8) true false (.original (.scalar 287)),[((89889/125000),[1,7]),((-1023/1000),[1,9]),((18993/62500),[1,11]),((89889/125000),[6,11]),((-89889/125000),[7,10]),((-1023/1000),[8,11]),((1023/1000),[9,10])]⟩,
   ⟨.pentagon (7,0,2,8,6) true false (.original (.scalar 256)),[((-400781/1000000),[6,9]),((-622219/1000000),[6,11]),((400781/1000000),[7,8]),((622219/1000000),[7,10]),((-400781/1000000),[8,11]),((400781/1000000),[9,10])]⟩,
   ⟨.pentagon (6,9,0,2,8) true true (.original (.scalar 116)),[((1023/1000),[1,7]),((-1023/1000),[1,13]),((35759/50000),[6,11]),((15391/50000),[6,13]),((-35759/50000),[7,10]),((-15391/50000),[7,12]),((35759/50000),[10,13]),((-35759/50000),[11,12])]⟩,
   ⟨.pentagon (7,1,0,2,6) true false (.original (.scalar 291)),[((-1023/1000),[0,1]),((1023/1000),[0,6]),((301173/1000000),[1,7]),((721827/1000000),[1,9]),((-721827/1000000),[6,9]),((721827/1000000),[7,8])]⟩,
   ⟨.pentagon (1,0,2,6,9) true false (.original (.scalar 71)),[((3889392193/6250000000),[0,6]),((-3889392193/6250000000),[0,12]),((2504357807/6250000000),[6,13]),((-2504357807/6250000000),[7,12])]⟩,
   ⟨.pentagon (4,9,1,0,6) true false (.original (.scalar 93)),[((1554/3125),[3,7]),((-1554/3125),[6]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,3,4,1) [5,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (0,3,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (0,8,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (0,2,6,1) true (.original (.scalar 67)) [5] (.opposite [5] [] (149/20)),[((-13857/20000),[0,1]),((13857/20000),[0,6]),((9671190683/12500000000),[1,7])]⟩,
   ⟨.quadSupport (6,7,1,0) false (.original (.scalar 291)) [5] (.opposite [5] [] (149/20)),[((13857/20000),[0,6]),((-391677/1000000),[6,9]),((391677/1000000),[7,8])]⟩]

def polynomialsRootpmmppmpppm : List Polynomial := factorsRootpmmppmpppm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : ∀ p ∈ polynomialsRootpmmppmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmpppm_sound S hp) (signsRootpmmppmpppm_sound S hp) (recordsRootpmmppmpppm_sound S hp)
  decide +kernel

def midRootpmmppmpppm : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmpppm : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((47939/100000),(879759/1000000)),((525981/1000000),(10993/12500)),((77449/500000),(298483/500000)),((20907/125000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(661213/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmpppm : List Cut := [
   ⟨25,2,true,(433071/1000000)⟩,
   ⟨28,2,true,(17813/40000)⟩,
   ⟨30,2,true,(47939/100000)⟩,
   ⟨30,7,false,(661213/1000000)⟩,
   ⟨10,4,false,(298483/500000)⟩,
   ⟨5,4,true,(77449/500000)⟩,
   ⟨29,5,true,(20907/125000)⟩]

theorem midRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : midRootpmmppmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : boxRootpmmppmpppm.Holds x := by
  have hb := midRootpmmppmpppm_sound S hp
  have hf := factorsRootpmmppmpppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((47939/100000),(879759/1000000)),((525981/1000000),(10993/12500)),((77449/500000),(298483/500000)),((20907/125000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(661213/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmpppm.drop 0).take 7) (by decide +kernel)
  exact b0

def combinationRootpmmppmpppm : Combination := ⟨[.coordinate 12 false,.physical 35,.coordinate 0 true,.coordinate 7 true,.coordinate 10 false,.coordinate 0 false,.coordinate 1 false,.coordinate 6 false,.coordinate 1 true,.coordinate 8 false,.physical 36,.coordinate 2 true,.coordinate 11 true,.coordinate 3 false,.coordinate 3 true,.coordinate 10 true,.coordinate 13 false,.coordinate 2 false,.coordinate 9 false,.coordinate 6 true,.physical 34,.coordinate 8 true,.coordinate 12 true,.coordinate 13 true,.coordinate 7 false,.coordinate 11 false,.coordinate 9 true,.physical 26,.physical 19,.physical 15,.physical 21,.physical 14,.physical 6,.physical 17,.physical 16,.physical 24,.physical 11,.physical 18,.physical 22,.physical 12,.physical 31,.physical 23,.physical 20,.physical 30,.physical 7,.physical 27,.physical 13,.physical 32,.physical 33,.physical 0,.physical 52,.physical 59,.physical 53,.physical 54,.physical 60,.physical 55,.physical 1,.physical 2,.physical 3,.physical 56,.physical 4,.physical 57,.physical 58,.physical 8,.physical 9,.physical 43,.physical 44,.physical 42,.physical 49,.physical 50,.physical 51,.physical 45,.physical 46,.physical 47,.physical 48,.physical 40,.physical 41,.physical 37,.physical 38,.physical 39],
   [(99,[0,1]),
    (10,[2,3,4]),
    (41,[2,5,6]),
    (72,[2,4,7]),
    (300,[0,0,2]),
    (16,[8,9,10]),
    (1,[3,4,11]),
    (12,[6,11,12]),
    (23,[5,6,11]),
    (32,[1,11,13]),
    (37,[14,15,16]),
    (258,[7,12,14]),
    (45,[14,16,17]),
    (51,[14,16,18]),
    (43,[0,14,16]),
    (9,[3,19,20]),
    (88,[1,3,19]),
    (285,[6,12,19]),
    (88,[7,12,19]),
    (129,[12,18,19]),
    (10,[1,12,19]),
    (1,[4,5,19]),
    (184,[5,16,19]),
    (143,[1,5,19]),
    (67,[6,16,19]),
    (192,[13,16,19]),
    (18,[1,18,19]),
    (786,[0,10,19]),
    (15,[3,3,4]),
    (32,[3,4,21]),
    (60,[3,20,21]),
    (14,[3,4,12]),
    (604,[3,4,22]),
    (1000,[3,20,23]),
    (293,[3,5,20]),
    (34,[1,3,6]),
    (191,[3,4,13]),
    (88,[3,4,7]),
    (2,[3,7,10]),
    (15,[3,20,24]),
    (129,[3,4,18]),
    (136,[3,18,20]),
    (76,[3,4,20]),
    (158,[0,12,21]),
    (6,[16,21,23]),
    (236,[6,10,21]),
    (83,[20,21,25]),
    (73,[0,4,26]),
    (86,[9,15,16]),
    (45,[6,9,12]),
    (57,[6,12,18]),
    (14,[0,12,17]),
    (1,[1,12,13]),
    (15,[7,12,24]),
    (98,[7,9,12]),
    (604,[0,7,12]),
    (28,[0,12,18]),
    (9,[0,10,12]),
    (94,[5,6,22]),
    (129,[5,7,22]),
    (6,[16,18,22]),
    (60,[17,20,23]),
    (1,[4,16,23]),
    (521,[20,23,25]),
    (116,[0,20,23]),
    (257,[0,1,23]),
    (27,[16,20,23]),
    (18,[10,20,23]),
    (18,[5,6,18]),
    (26,[1,5,6]),
    (159,[5,17,20]),
    (3,[1,5,13]),
    (2,[5,7,18]),
    (87,[5,9,16]),
    (44,[4,5,18]),
    (73,[0,4,5]),
    (115,[5,20,25]),
    (96,[5,10,20]),
    (62,[6,18,24]),
    (1,[6,9,16]),
    (11,[4,6,25]),
    (42,[6,20,25]),
    (4,[17,17,20]),
    (80,[7,9,17]),
    (184,[7,17,20]),
    (17,[4,9,17]),
    (13,[4,16,17]),
    (34,[17,20,25]),
    (85,[0,17,20]),
    (19,[0,1,17]),
    (80,[7,10,13]),
    (4,[9,13,16]),
    (23,[4,13,18]),
    (235,[0,10,13]),
    (86,[7,18,24]),
    (171,[7,9,10]),
    (66,[4,7,18]),
    (101,[7,10,20]),
    (1,[20,24,25]),
    (15,[0,20,24]),
    (32,[0,1,24]),
    (2,[10,20,24]),
    (28,[4,16,18]),
    (13,[0,18,20]),
    (154,[0,1,18]),
    (11,[4,10,16]),
    (28,[4,16,20]),
    (14,[20,25,25]),
    (1,[0,16,25]),
    (159,[0,20,25]),
    (63,[27]),
    (130,[14,27]),
    (456,[19,27]),
    (31,[21,27]),
    (11,[15,27]),
    (2,[23,27]),
    (11,[17,27]),
    (2,[24,27]),
    (14,[25,27]),
    (567,[0,27]),
    (38,[10,28]),
    (111,[12,29]),
    (38,[1,29]),
    (17,[21,30]),
    (43,[12,30]),
    (111,[7,30]),
    (41,[10,30]),
    (379,[22,31]),
    (278,[23,31]),
    (10,[17,31]),
    (88,[13,31]),
    (79,[7,31]),
    (100,[18,31]),
    (315,[16,32]),
    (78,[16,33]),
    (164,[5,34]),
    (294,[6,34]),
    (4,[17,34]),
    (96,[11,35]),
    (585,[9,35]),
    (313,[18,35]),
    (78,[23,36]),
    (157,[5,36]),
    (4,[17,36]),
    (364,[13,36]),
    (15,[24,36]),
    (252,[9,36]),
    (1,[25,36]),
    (136,[12,37]),
    (322,[38]),
    (756,[19,38]),
    (380,[3,38]),
    (73,[15,38]),
    (175,[23,38]),
    (190,[6,38]),
    (44,[25,38]),
    (142,[0,38]),
    (130,[39]),
    (329,[19,39]),
    (104,[23,39]),
    (18,[5,39]),
    (98,[24,39]),
    (43,[25,39]),
    (142,[0,39]),
    (16,[5,40]),
    (22,[6,40]),
    (23,[13,40]),
    (240,[41]),
    (62,[8,41]),
    (17,[14,41]),
    (86,[3,41]),
    (73,[15,41]),
    (426,[22,41]),
    (422,[23,41]),
    (350,[42]),
    (9,[19,42]),
    (60,[21,42]),
    (811,[23,42]),
    (39,[5,42]),
    (107,[17,42]),
    (15,[24,42]),
    (136,[18,42]),
    (14,[25,42]),
    (224,[0,42]),
    (17,[24,43]),
    (506,[0,43]),
    (33,[16,44]),
    (17,[4,45]),
    (6,[4,46]),
    (178,[1,47]),
    (549,[48]),
    (158,[21,48]),
    (67,[23,48]),
    (96,[17,48]),
    (65,[13,48]),
    (165,[18,48]),
    (3,[16,49]),
    (158,[16,50]),
    (13,[1,51]),
    (67,[16,52]),
    (40,[20,53]),
    (95,[16,54]),
    (49,[20,54]),
    (141,[1,54]),
    (91,[20,55]),
    (252,[16,56]),
    (204,[1,56]),
    (96,[1,57]),
    (51,[1,58]),
    (280,[0,59]),
    (304,[16,60]),
    (32,[16,61]),
    (159,[0,62]),
    (112,[10,62]),
    (12,[0,63]),
    (156,[25,64]),
    (121,[10,64]),
    (2,[1,65]),
    (75,[16,66]),
    (64,[16,67]),
    (79,[1,67]),
    (8,[20,68]),
    (49,[1,68]),
    (40,[20,69]),
    (68,[1,70]),
    (42,[1,71]),
    (102,[16,72]),
    (23,[1,73]),
    (38,[1,74]),
    (115,[20,75]),
    (64,[1,75]),
    (13,[1,76]),
    (18,[20,77]),
    (5,[16,78]),
    (47,[16,79])]⟩

theorem terminalRootpmmppmpppm_checked : combinationRootpmmppmpppm.check polynomialsRootpmmppmpppm boxRootpmmppmpppm = true := by decide +kernel

theorem caseRootpmmppmpppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmpppm) : False :=
  Combination.false_of_check (boxRootpmmppmpppm_sound S hp) (factorsRootpmmppmpppm_sound S hp) terminalRootpmmppmpppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
