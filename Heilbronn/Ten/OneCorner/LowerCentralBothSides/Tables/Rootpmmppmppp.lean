module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmpp

/-! Exact signed and affine deductions for rootpmmppmppp. -/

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

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootpmmppmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) true]

def inputRootpmmppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : inputRootpmmppmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp))) (boxRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmppp : List SignStep := [
   .box (0,6,9) true (-905189523/250000000000),
   .box (0,7,8) false (19054062133/500000000000),
   .box (1,4,5) false (-3087157733/1000000000000),
   .box (2,3,5) true (90221658693/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,4,7,8⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box]

def tableRootpmmppmppp : List SFact := conclusions (initial ++ pathRootpmmppmppp) traceRootpmmppmppp

theorem signsRootpmmppmppp_checked :
    replaySigns inputRootpmmppmppp (initial ++ pathRootpmmppmppp) traceRootpmmppmppp = some tableRootpmmppmppp := by decide +kernel

theorem signsRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : AllHold (SFact.Holds V) tableRootpmmppmppp :=
  S.stage_signs hp (inputRootpmmppmppp_sound S hp) signsRootpmmppmppp_checked

def seedsRootpmmppmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 4,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.ancestor ⟨69,true,(171651/500000)⟩ 5,(171651/500000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 6,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨168,true,(103003/1000000)⟩ 7,(103003/1000000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 9,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 10,(18341/125000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [6],(279/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,7,8) true .box,(975484803/1562500000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootpmmppmppp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨69,true,(171651/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨168,true,(103003/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩]

theorem seedsRootpmmppmppp_checked :
    (seedsRootpmmppmppp.all (fun (b,v) => b.check inputRootpmmppmppp tableRootpmmppmppp ancestorsRootpmmppmppp v)) = true := by decide +kernel

private theorem ancestorRootpmmppmpppValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue3 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue4 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue5 :
    recordAt recordsRootpmmppmpp 34 = (⟨69,true,(171651/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue6 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue7 :
    recordAt recordsRootpmmppmpp 29 = (⟨168,true,(103003/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue9 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmpppValue10 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : RecordsHold A ancestorsRootpmmppmppp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 141)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 124)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 123)
  · change (⟨69,true,(171651/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue5 ▸ (S.area_record (recordsRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 34)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 131)
  · change (⟨168,true,(103003/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue7 ▸ (S.area_record (recordsRootpmmppmpp_sound S (scope_sound (earlier := pathRootpmmppmpp) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 29)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmpppValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppp) (by decide +kernel) hp)) 127)

def stepsRootpmmppmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [69,52,33],⟨146,false,(647317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [69,52,26],⟨168,false,(11783/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [76,52,57],⟨469,false,(13143/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [27,33,28,32,77],⟨178,true,(22901/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,8⟩)) [40,2,28,8,66],⟨48,true,(35717/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,4,8,9⟩)) [52,34,26,57,78],⟨469,true,(110103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,4⟩)) [40,5,28,10,64],⟨128,true,(117753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [52,36,28,57,76],⟨168,true,(127141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [44,29,46,27,45,28,66],⟨789,true,(4937/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 4 9)) [8,57,15,43,11,52,73],⟨68,true,(117409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [26,85,32,54,27,57,71],⟨467,true,(93561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [87,27,32],⟨146,true,(279561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [52,69,84],⟨146,false,(623179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [80,35,85],⟨189,true,(61249/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [87,52,55],⟨478,true,(279561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,8,9))) [52,82,57],⟨489,true,(296103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [58,22,9,3,12,25,37],⟨345,true,(133027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [58,22,9,3,81,28,40],⟨458,true,(217657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [58,22,9,3,86,84,43],⟨568,true,(100037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [60,30,16,3,10,83,43],⟨258,true,(24013/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,19,32,55],⟨567,true,(59671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,2,true⟩) [67,45,35,23,58,62],⟨27,false,(46229/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,8,true⟩) [67,45,35,23,61,10,65],⟨78,false,(409931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [67,45,35,23,84,43,57],⟨678,true,(97843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [89,87,32,27,28,84],⟨178,true,(61271/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,8,false⟩) [89,87,32,27,31,94,95],⟨578,true,(121277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,1,9,false⟩) [69,52,84,88,70,71],⟨169,false,(272929/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [69,91,101,27,59,63,14],⟨37,false,(762743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [103,56,35,32,83,43,46],⟨278,true,(106371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [72,49,42,38,98,104],⟨67,false,(329727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,100,50,49,47,53,92],⟨469,true,(24651/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,2,false⟩) [75,57,51,50,21,83,24],⟨126,true,(173331/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,39,105,45],⟨267,true,(7407/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,4,false⟩) [76,57,107,52,69,29],⟨146,false,(76347/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [76,57,107,52,28,90],⟨168,true,(130701/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,9,false⟩) [76,57,107,52,70,71],⟨169,false,(269163/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,97],⟨67,true,(152671/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,102],⟨78,true,(307277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [101,35,85],⟨189,true,(157141/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,109,49],⟨237,true,(4758/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,107,57],⟨489,true,(61851/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [27,111,28,32,110],⟨178,true,(125573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [52,115,28,57,76],⟨168,true,(131751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [105,29,46,27,45,28,66],⟨789,true,(50077/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,96,28,9,81,22,61],⟨245,true,(829/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [88,120,32,117,27,57,71],⟨467,true,(24619/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [122,27,32],⟨146,true,(71119/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [118,35,120],⟨189,true,(318727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [122,52,100],⟨478,true,(289319/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [58,22,9,3,114,118,105],⟨578,true,(33207/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,113,32,100],⟨567,true,(24717/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [106,127,17,16,6,34,35],⟨159,true,(11923/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [99,126,18,17,2,27,28],⟨145,true,(178041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [67,45,35,23,119,43,57],⟨678,true,(98497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [110,122,32,27,28,119],⟨178,true,(125733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [69,125,131,27,59,63,14],⟨37,false,(47667/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [112,56,35,32,83,43,46],⟨278,true,(53279/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [72,49,109,38,98,132],⟨67,false,(329701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,130,50,49,47,53,117],⟨469,true,(62607/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,116,133,45],⟨267,true,(121801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [76,57,135,52,129,31,128],⟨156,true,(127859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [76,57,135,52,28,124],⟨168,true,(33083/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,127],⟨67,true,(61917/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,126],⟨78,true,(79707/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [131,35,120],⟨189,true,(318887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,136,49],⟨237,true,(307801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,135,57],⟨489,true,(155607/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [27,138,28,32,110],⟨178,true,(125821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [52,141,28,57,76],⟨168,true,(132353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [133,29,46,27,45,28,66],⟨789,true,(50087/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [123,146,32,143,27,57,71],⟨467,true,(199/2000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [147,27,32],⟨146,true,(571/2000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [144,35,146],⟨189,true,(63799/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [147,52,130],⟨478,true,(290997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [58,22,9,3,140,144,133],⟨578,true,(33597/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,3,false⟩) [60,137,16,3,7,21,38],⟨235,true,(70353/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,139,32,130],⟨567,true,(24851/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [134,153,17,16,6,34,35],⟨159,true,(1863/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [67,45,35,23,145,43,57],⟨678,true,(98583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [110,147,32,27,28,145],⟨178,true,(1966/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [69,150,156,27,59,63,14],⟨37,false,(76267/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [72,49,136,38,98,157],⟨67,false,(3297/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,155,50,49,47,53,143],⟨469,true,(62753/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [75,57,51,50,152,96,41],⟨256,true,(4211/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,142,133,45],⟨267,true,(122221/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [76,57,159,52,28,149],⟨168,true,(132367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,153],⟨67,true,(62051/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,151],⟨78,true,(80097/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,161,49],⟨237,true,(308221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,159,57],⟨489,true,(155753/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [27,162,28,32,110],⟨178,true,(125827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [148,146,32,166,27,57,71],⟨467,true,(19939/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [168,27,32],⟨146,true,(57139/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [27,69,167],⟨478,false,(624493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [167,35,146],⟨189,true,(319001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [58,22,9,3,86,162,43],⟨568,true,(50333/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [58,22,9,3,164,167,133],⟨578,true,(134577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,163,32,155],⟨567,true,(124359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,1,4,true⟩) [99,173,18,17,2,27,28],⟨145,true,(178263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [67,45,35,23,162,43,57],⟨678,true,(19717/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [110,168,32,27,22,121,160],⟨257,true,(12613/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,176,50,49,47,53,166],⟨469,true,(125549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,165,133,45],⟨267,true,(4891/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,5,false⟩) [76,57,178,52,175,31,154],⟨156,true,(31973/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,8,false⟩) [76,57,178,52,28,171],⟨168,true,(8273/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [180,3,16],⟨16,true,(78473/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [177,9,17],⟨27,true,(35863/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,174],⟨67,true,(310359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,173],⟨78,true,(320577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,179,49],⟨237,true,(12331/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [49,50,176],⟨378,true,(56917/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,178,57],⟨489,true,(311549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [169,146,32,188,27,57,71],⟨467,true,(99731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [189,27,32],⟨146,true,(285731/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [58,22,9,3,185,167,133],⟨578,true,(134599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,184,32,176],⟨567,true,(62187/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,176,50,49,47,53,188],⟨469,true,(31389/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,186,133,45],⟨267,true,(61141/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,2,false⟩) [170,176,52,189,8,183,10],⟨26,true,(21657/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,192],⟨67,true,(155187/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,191],⟨78,true,(320599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,194,49],⟨237,true,(154141/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,193,57],⟨489,true,(77889/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [190,146,32,199,27,57,71],⟨467,true,(99737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [200,27,32],⟨146,true,(285737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [58,22,9,3,197,167,133],⟨578,true,(67301/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,196,32,176],⟨567,true,(15547/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,4,9,false⟩) [74,176,50,49,47,53,199],⟨469,true,(125557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,7,true⟩) [75,57,51,50,198,133,45],⟨267,true,(122283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,203],⟨67,true,(38797/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [17,18,202],⟨78,true,(160301/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,205,49],⟨237,true,(308283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 6)) [52,204,57],⟨489,true,(311557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [201,146,32,209,27,57,71],⟨467,true,(49869/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [210,27,32],⟨146,true,(142869/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [52,69,211],⟨168,false,(232291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [210,52,176],⟨478,true,(291323/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [61,31,18,3,206,32,176],⟨567,true,(124377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [17,16,214],⟨67,true,(310377/1000000)⟩⟩]

def recordsRootpmmppmppp : Array Endpoint := recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 139

theorem recordsRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : RecordsHold A recordsRootpmmppmppp := by
  have hsigns := signsRootpmmppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmppp_sound S hp) (ancestorsRootpmmppmppp_sound S hp) seedsRootpmmppmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppmppp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmppmppp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmppp stepsRootpmmppmppp 139) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmppmppp.drop 120).take 19) (by decide +kernel)
  exact h5

def factorsRootpmmppmppp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,58,22,3,9,0,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,157,48,17,13,0,1,4⟩,[((-93/1000),[0]),((76267/100000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),6,0,2,false⟩,69,52,211,181,0,10,8⟩,[((-193099355973/6250000000000),[]),((-93/1000),[0,1]),((-8273/62500),[1]),((5270749661/6250000000),[1,7]),((-142869/500000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(4,9,8),6,0,2,false⟩,76,57,52,204,8,11,10⟩,[((-3721515609747/100000000000000),[]),((-93/1000),[1]),((71171996879/100000000000),[1,7]),((-125557/1000000),[1,11]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,7,9) false 45,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,4,8) false 28,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,6) false 211,[((-142869/500000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,6) true 195,[((-21657/125000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) true 13,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,5,6) false 16,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 215,[((-310377/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),68,211⟩,[((697971915575349/6250000000000000),[]),((126831/500000),[0]),((4443827079/12500000000),[0,3]),((-7614602079/12500000000),[0,6]),((-142869/500000),[2,3]),((2697/5000),[2,6]),((-872102079/12500000000),[3,7]),((872102079/12500000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,6,9) [7] true (.opposite [7] [] (149/20)),(1,8,9),(1,6,8),(1,6,9),true,false,true,(13857/20000),171,212⟩,[((-74101061291/500000000000),[]),((-373849/1000000),[0,6]),((-90733/1000000),[0,10]),((232291/500000),[0,12]),((-319001/1000000),[6,11]),((13857/20000),[6,13]),((319001/1000000),[7,10]),((-13857/20000),[7,12]),((-57067/250000),[10,13]),((57067/250000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,60⟩,[((-526064159817/2500000000000),[]),((-671965377/2500000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),183,158⟩,[((-118240311/625000000),[]),((1023/1000),[1,7]),((-909/2500),[1,9]),((35863/125000),[6,9]),((-35863/125000),[7,8])]⟩]

def polynomialsRootpmmppmppp : List Polynomial := factorsRootpmmppmppp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : ∀ p ∈ polynomialsRootpmmppmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmppp_sound S hp) (signsRootpmmppmppp_sound S hp) (recordsRootpmmppmppp_sound S hp)
  decide +kernel

def midRootpmmppmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmppp : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmppp : List Cut := [
   ⟨5,3,true,(525981/1000000)⟩,
   ⟨5,11,false,(275539/1000000)⟩,
   ⟨7,7,true,(197007/1000000)⟩,
   ⟨6,7,false,(47121/62500)⟩,
   ⟨10,9,true,(406487/1000000)⟩,
   ⟨4,8,false,(307049/500000)⟩,
   ⟨11,1,true,(525981/1000000)⟩,
   ⟨12,6,true,(433031/1000000)⟩,
   ⟨13,7,false,(699527/1000000)⟩,
   ⟨14,6,true,(113039/250000)⟩,
   ⟨15,7,true,(4623/20000)⟩,
   ⟨16,7,true,(129821/500000)⟩,
   ⟨1,4,true,(36381/250000)⟩,
   ⟨2,7,true,(146349/500000)⟩,
   ⟨3,7,true,(317979/1000000)⟩,
   ⟨10,9,true,(433779/1000000)⟩,
   ⟨4,8,false,(602527/1000000)⟩,
   ⟨8,5,true,(73567/500000)⟩,
   ⟨9,5,true,(162457/1000000)⟩,
   ⟨12,6,true,(48813/100000)⟩,
   ⟨0,4,false,(611331/1000000)⟩]

theorem midRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : midRootpmmppmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppp) : boxRootpmmppmppp.Holds x := by
  have hb := midRootpmmppmppp_sound S hp
  have hf := factorsRootpmmppmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmppp.drop 0).take 21) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
