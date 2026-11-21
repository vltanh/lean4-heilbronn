module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmppm

/-! Exact signed and affine deductions for rootppppmmppmp. -/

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

def pathRootppppmmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,7) true]

def inputRootppppmmppmp : Box := [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)]

theorem inputRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : inputRootppppmmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmp) (by decide +kernel) hp))) (boxRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmppmp : List SignStep := [
   .box (0,3,6) false (20802946997/500000000000),
   .box (0,3,7) true (58259219263/1000000000000),
   .box (0,4,6) false (-1716125243/12500000000),
   .box (0,5,9) true (-7884921137/62500000000),
   .box (0,6,9) true (-7301196231/15625000000),
   .box (0,7,8) false (-38945225909/200000000000),
   .box (0,7,9) true (-11357652551/62500000000),
   .box (1,3,5) false (-418941/1000000),
   .box (1,3,6) false (-268557/1000000),
   .box (1,4,5) false (-150123414387/500000000000),
   .box (1,5,6) true (31820694479/500000000000),
   .box (1,5,7) true (1080155327/40000000000),
   .box (1,5,8) true (3388252501/500000000000),
   .box (2,3,5) true (-104764105801/500000000000),
   .box (2,4,5) true (-803479669/5000000000),
   .box (2,5,6) false (13217952521/500000000000),
   .box (2,5,7) false (9793798669/200000000000),
   .box (2,5,9) false (1420224127/25000000000),
   .box (3,5,9) false (-191606725497/500000000000),
   .box (3,6,7) false (11694593253/500000000000),
   .box (3,6,9) false (-114471186349/500000000000),
   .box (3,7,9) false (-17508308501/250000000000),
   .box (4,5,6) true (43682059013/500000000000),
   .box (4,5,8) true (-42747511153/200000000000),
   .box (4,6,7) false (10882837781/500000000000),
   .box (4,6,8) true (62628626527/1000000000000),
   .box (4,7,8) true (-8555475613/200000000000),
   .box (5,6,7) true (1688101697/62500000000),
   .box (5,6,9) true (19518443763/500000000000),
   .box (5,7,8) false (1599500181/125000000000),
   .box (5,7,9) true (14744604679/200000000000),
   .box (5,8,9) true (-36204565999/500000000000),
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .capacity ⟨(1,7,9),[],6,Bracket.fact (1,7,6) false⟩ true (46174906677/250000000000) .box,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (623153504499/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false)]

def tableRootppppmmppmp : List SFact := conclusions (initial ++ pathRootppppmmppmp) traceRootppppmmppmp

theorem signsRootppppmmppmp_checked :
    replaySigns inputRootppppmmppmp (initial ++ pathRootppppmmppmp) traceRootppppmmppmp = some tableRootppppmmppmp := by decide +kernel

theorem signsRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : AllHold (SFact.Holds V) tableRootppppmmppmp :=
  S.stage_signs hp (inputRootppppmmppmp_sound S hp) signsRootppppmmppmp_checked

def seedsRootppppmmppmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(347/500)⟩ 0,(347/500)),
   (.floor (0,1,3) false,(409403/500000)),
   (.floor (0,1,4) false,(63352248429/125000000000)),
   (.floor (0,1,5) false,(92489459939/500000000000)),
   (.floor (0,1,6) false,(254321553003/500000000000)),
   (.floor (0,1,7) false,(9575526767/31250000000)),
   (.floor (0,1,8) false,(383756767871/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.floor (0,2,4) true,(197213/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨27,true,(206779/500000)⟩ 1,(206779/500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(93314683571/125000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨36,true,(124539/1000000)⟩ 2,(124539/1000000)),
   (.floor (0,3,9) true,(15070696303/20000000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.floor (0,4,8) false,(688762767/1250000000)),
   (.floor (0,8,9) true,(395389006369/500000000000)),
   (.floor (1,2,3) true,(409403/500000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(122627/500000)⟩ 3,(122627/500000)),
   (.floor (1,3,4) true,(30060154743/250000000000)),
   (.floor (1,3,5) false,(418941/1000000)),
   (.ancestor ⟨136,true,(146323/500000)⟩ 4,(146323/500000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.floor (1,3,8) false,(47437/125000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 5,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(146157/1000000)⟩ 6,(146157/1000000)),
   (.ancestor ⟨169,true,(58807/500000)⟩ 7,(58807/500000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(143823/1000000)⟩ 9,(143823/1000000)),
   (.ancestor ⟨279,true,(143431/1000000)⟩ 10,(143431/1000000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 11,(111483/1000000)),
   (.ancestor ⟨479,true,(503/4000)⟩ 12,(503/4000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 13,(12089/15625)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,8) true .box,(38634634709/100000000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(45672200887/50000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (0,7,8) false .box,(46699136639/62500000000)),
   (.cap (1,2,3) true .box,(219939802787/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(169395202533/500000000000)),
   (.cap (1,3,4) true .box,(90597/500000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.ancestor ⟨136,false,(24847/40000)⟩ 14,(24847/40000)),
   (.cap (1,3,9) true .box,(90597/500000)),
   (.cap (1,4,5) false .box,(1168840513/1562500000)),
   (.cap (1,4,8) false .box,(10103560601/12500000000)),
   (.cap (1,4,9) true .box,(7009761681/50000000000)),
   (.cap (2,3,7) true .box,(107864003109/200000000000)),
   (.cap (2,3,8) false .box,(4085766587/25000000000)),
   (.cap (2,3,9) true .box,(406074161389/500000000000)),
   (.cap (2,4,8) false .box,(714444957/2500000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(8706825679/25000000000)),
   (.cap (3,4,9) true .box,(7333260329/50000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000))]

def ancestorsRootppppmmppmp : Array Endpoint := #[
   ⟨12,true,(347/500)⟩,
   ⟨27,true,(206779/500000)⟩,
   ⟨36,true,(124539/1000000)⟩,
   ⟨127,true,(122627/500000)⟩,
   ⟨136,true,(146323/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(146157/1000000)⟩,
   ⟨169,true,(58807/500000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨269,true,(143823/1000000)⟩,
   ⟨279,true,(143431/1000000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨479,true,(503/4000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨136,false,(24847/40000)⟩]

theorem seedsRootppppmmppmp_checked :
    (seedsRootppppmmppmp.all (fun (b,v) => b.check inputRootppppmmppmp tableRootppppmmppmp ancestorsRootppppmmppmp v)) = true := by decide +kernel

private theorem ancestorRootppppmmppmpValue0 :
    recordAt recordsRootppppmmppm 54 = (⟨12,true,(347/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue1 :
    recordAt recordsRootppppmmppm 246 = (⟨27,true,(206779/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue2 :
    recordAt recordsRootppppmmppm 52 = (⟨36,true,(124539/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue3 :
    recordAt recordsRootppppmmppm 243 = (⟨127,true,(122627/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue4 :
    recordAt recordsRootppppmmppm 65 = (⟨136,true,(146323/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue5 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue6 :
    recordAt recordsRootppppmmppm 226 = (⟨157,true,(146157/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue7 :
    recordAt recordsRootppppmmppm 70 = (⟨169,true,(58807/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue9 :
    recordAt recordsRootppppmmppm 248 = (⟨269,true,(143823/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue10 :
    recordAt recordsRootppppmmppm 239 = (⟨279,true,(143431/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue11 :
    recordAt recordsRootppppmmppm 32 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue12 :
    recordAt recordsRootppppmmppm 234 = (⟨479,true,(503/4000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue13 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmppmpValue14 :
    recordAt recordsRootppppmmppm 249 = (⟨136,false,(24847/40000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : RecordsHold A ancestorsRootppppmmppmp := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · change (⟨12,true,(347/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue0 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 54)
  · change (⟨27,true,(206779/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue1 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 246)
  · change (⟨36,true,(124539/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue2 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 52)
  · change (⟨127,true,(122627/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue3 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 243)
  · change (⟨136,true,(146323/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue4 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 65)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(146157/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue6 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 226)
  · change (⟨169,true,(58807/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue7 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 70)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 136)
  · change (⟨269,true,(143823/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue9 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 248)
  · change (⟨279,true,(143431/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue10 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 239)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue11 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 32)
  · change (⟨479,true,(503/4000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue12 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 234)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue13 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 120)
  · change (⟨136,false,(24847/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmppmpValue14 ▸ (S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmp) (by decide +kernel) hp)) 249)

def stepsRootppppmmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [63,50,18],⟨79,false,(27749/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [14,4,16,2,54],⟨46,true,(40517/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [14,5,18,1,55],⟨37,true,(11753/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [21,7,29,0,54],⟨129,true,(90689/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,7,9⟩)) [24,33,27,30,71],⟨147,true,(13681/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [35,13,42,8,77],⟨26,true,(3256/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [38,40,35,43,75],⟨269,true,(72203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,28,8,65],⟨38,true,(192961/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [48,1,26,15,69],⟨36,true,(16693/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,7,8⟩)) [33,20,7,52,83],⟨189,true,(148097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 7 9)) [51,1,33,91,32,85,62],⟨167,true,(121173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,92,85,33,90,62],⟨178,true,(19143/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 7)) [26,18,93,14,27,84,55],⟨367,true,(9497/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 7 8)) [27,19,94,14,28,18,55],⟨378,true,(156643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,23,45,0,18,21,66],⟨37,true,(13943/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [11,29,43,1,13,27,65],⟨79,true,(268913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,89,27,70],⟨279,true,(40551/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [52,21,92,36,33,37,77],⟨178,true,(19411/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,88,20,40,98,41,64],⟨269,true,(157833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [0,45,21,18,8,87,54],⟨247,true,(246257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,95,77],⟨167,true,(4023/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,49,8,33,1,99,65],⟨79,true,(19517/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [37,8,60],⟨38,true,(400653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [50,18,104],⟨49,true,(265511/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [95,27,103],⟨136,true,(158353/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,101],⟨369,false,(140329/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [102,99,50],⟨249,true,(534211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [96,49,52],⟨389,true,(180563/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (2,8,3,5) [6] false)) [76],⟨235,true,(285569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (3,4,9,6) [7] false)) [81],⟨369,true,(151167/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [53,22,10,3,14,24,34],⟨345,true,(66533/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,22,10,3,104,33,99],⟨579,true,(67951/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,4,9,false⟩) [54,27,97,5,106,30,47],⟨479,true,(139303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [57,111,15,10,7,86,29],⟨159,true,(106893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,102,45],⟨457,true,(111421/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,2,3,true⟩) [62,49,104,97,57,77],⟨237,false,(529813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),7,2,3,false⟩) [63,115,104,18,8,34,38],⟨237,true,(36591/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,9),7,3,8,true⟩) [63,115,104,18,105,46,110],⟨378,true,(90309/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [65,119,27,23,29,38],⟨379,true,(56679/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,119,27,23,30,109,47],⟨479,true,(3491/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,102,87,23,53,55],⟨17,false,(557049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,117,31,87,107,44,48],⟨367,true,(1579/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,2,false⟩) [118,124,40,35,21,23],⟨126,true,(93389/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [118,124,40,35,22,25,31],⟨156,true,(19943/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [77,112,101,35,65,29],⟨136,false,(594281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [108,51,121,124,21,125,86],⟨127,true,(144039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [108,51,121,124,25,126,116],⟨157,true,(84613/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [82,114,122,117,44,48,112],⟨367,true,(126709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [122,18,104],⟨49,true,(34057/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,128,27],⟨237,false,(249341/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [120,27,100],⟨138,true,(214453/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,130],⟨237,true,(312709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [128,1,27,0,65],⟨17,true,(170741/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [100,7,33,6,123],⟨189,true,(77031/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [35,0,125,8,65],⟨26,true,(220703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,128,40,21,132],⟨126,true,(25803/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [38,40,35,99,132],⟨269,true,(79837/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,133,8,65],⟨38,true,(4249/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [134,29,38,27,65],⟨379,true,(14511/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,136,97,33,140,62],⟨178,true,(657/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,128,45,0,18,21,66],⟨37,true,(58527/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [113,128,117,21,45,22,66],⟨357,true,(78581/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,139,27,127],⟨279,true,(85967/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,135,131,27,62],⟨147,true,(56643/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,137,20,40,104,41,64],⟨269,true,(164763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,122,38,18,13,45,62],⟨247,true,(50551/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,130,77],⟨167,true,(8489/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,141,8,33,1,145,65],⟨79,true,(324961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,138],⟨136,false,(36271/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [144,27,129],⟨135,true,(104847/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [130,27,149],⟨136,true,(355533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [120,27,142],⟨138,true,(109467/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,147],⟨369,false,(277193/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [148,145,122],⟨249,true,(564329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,148,45],⟨457,true,(56101/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,153,138,0,8],⟨26,true,(236201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,134,27,128,56,12,61],⟨78,false,(742301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,134,27,128,30,156,47],⟨479,true,(17853/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,148,146,128,53,55],⟨17,false,(551333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,148,146,128,154,37,46],⟨378,true,(48029/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,157,129,146,153,44,48],⟨367,true,(132377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [132,163,40,35,22,152,129],⟨156,true,(42021/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [155,51,141,163,21,138,86],⟨127,true,(293553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [155,51,141,163,152,164,116],⟨157,true,(5379/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [160,18,150],⟨49,true,(112157/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,165,27],⟨237,false,(493207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [162,27,142],⟨138,true,(224683/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,163],⟨237,true,(318377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [165,1,27,0,65],⟨17,true,(346577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [142,7,33,6,161],⟨189,true,(157171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,165,40,21,168],⟨126,true,(52437/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,169,8,65],⟨38,true,(441039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [170,29,38,27,65],⟨379,true,(116863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,172,143,33,174,62],⟨178,true,(168549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,165,45,0,18,21,66],⟨37,true,(235517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [113,165,157,21,45,22,66],⟨357,true,(158717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,147,27,151],⟨279,true,(176881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,171,167,27,62],⟨147,true,(115421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,158,20,40,150,41,159],⟨269,true,(169379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,160,38,18,13,45,62],⟨247,true,(127587/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,163,77],⟨167,true,(13709/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,175,8,33,1,179,65],⟨79,true,(5159/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,173],⟨136,false,(144253/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [178,27,166],⟨135,true,(84769/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [163,27,183],⟨136,true,(362467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [162,27,176],⟨138,true,(90733/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,181],⟨369,false,(54977/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [182,179,160],⟨249,true,(574879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,182,45],⟨457,true,(112493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,187,173,0,8],⟨26,true,(238823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,170,27,165,56,12,61],⟨78,false,(741643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,170,27,165,30,190,47],⟨479,true,(143939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,182,180,165,53,55],⟨17,false,(109841/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,182,180,165,188,37,46],⟨378,true,(12353/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,191,166,180,187,44,48],⟨367,true,(66761/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [168,197,40,35,22,186,166],⟨156,true,(34061/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [189,51,175,197,21,173,86],⟨127,true,(73809/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [189,51,175,197,186,198,116],⟨157,true,(43497/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [194,18,184],⟨49,true,(113423/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,199,27],⟨237,false,(122881/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [196,27,176],⟨138,true,(459197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,197],⟨237,true,(159761/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [199,1,27,0,65],⟨17,true,(21759/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [176,7,33,6,195],⟨189,true,(39627/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,199,40,21,202],⟨126,true,(42157/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,203,8,65],⟨38,true,(89759/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [204,29,38,27,65],⟨379,true,(117019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,206,177,33,208,62],⟨178,true,(84963/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,199,45,0,18,21,66],⟨37,true,(4719/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [113,199,191,21,45,22,66],⟨357,true,(159243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,181,27,185],⟨279,true,(44661/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,205,201,27,62],⟨147,true,(4649/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,192,20,40,184,41,193],⟨269,true,(10657/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,194,38,18,13,45,62],⟨247,true,(128011/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,197,77],⟨167,true,(68673/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,209,8,33,1,213,65],⟨79,true,(16597/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,207],⟨136,false,(23039/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [212,27,200],⟨135,true,(426231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [197,27,217],⟨136,true,(90967/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [196,27,210],⟨138,true,(230287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,215],⟨369,false,(548637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [216,213,194],⟨249,true,(115721/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,216,45],⟨457,true,(22519/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,221,207,0,8],⟨26,true,(239641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,204,27,199,56,12,61],⟨78,false,(741441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,204,27,199,30,224,47],⟨479,true,(144333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,216,214,199,53,55],⟨17,false,(274229/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,216,214,199,222,37,46],⟨378,true,(200007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,225,200,214,221,44,48],⟨367,true,(13377/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [202,231,40,35,22,220,200],⟨156,true,(171373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [223,51,209,231,21,207,86],⟨127,true,(295701/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [223,51,209,231,220,232,116],⟨157,true,(174777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [228,18,218],⟨49,true,(569273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,233,27],⟨237,false,(491059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [230,27,210],⟨138,true,(462933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,231],⟨237,true,(31977/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [233,1,27,0,65],⟨17,true,(10893/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [210,7,33,6,229],⟨189,true,(79479/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,233,40,21,236],⟨126,true,(3298/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,237,8,65],⟨38,true,(225871/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [238,29,38,27,65],⟨379,true,(117053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,240,211,33,242,62],⟨178,true,(170417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,233,45,0,18,21,66],⟨37,true,(23607/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [113,233,225,21,45,22,66],⟨357,true,(9963/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,215,27,219],⟨279,true,(179149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,239,235,27,62],⟨147,true,(116489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,226,20,40,218,41,227],⟨269,true,(85441/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,228,38,18,13,45,62],⟨247,true,(256321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,231,77],⟨167,true,(137401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,243,8,33,1,247,65],⟨79,true,(332437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,241],⟨136,false,(71961/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [246,27,234],⟨135,true,(85437/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [231,27,251],⟨136,true,(364171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [230,27,244],⟨138,true,(7241/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,249],⟨369,false,(548267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [250,247,228],⟨249,true,(579803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [243,231,51],⟨369,true,(343823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,22,10,3,252,33,247],⟨579,true,(142377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,250,45],⟨457,true,(112631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,255,241,0,8],⟨26,true,(239867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,238,27,233,56,12,61],⟨78,false,(148277/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,238,27,233,30,258,47],⟨479,true,(7223/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,250,248,233,53,55],⟨17,false,(109639/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,250,248,233,256,37,46],⟨378,true,(200963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,261,234,248,255,44,48],⟨367,true,(33457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [236,267,40,35,22,254,234],⟨156,true,(171777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [257,51,243,267,21,241,86],⟨127,true,(295841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [257,51,243,267,254,268,116],⟨157,true,(7003/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [82,260,264,261,44,48,259],⟨367,true,(133829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [264,18,252],⟨49,true,(569897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,269,27],⟨237,false,(490919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [266,27,244],⟨138,true,(23219/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,271],⟨237,true,(319829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [269,1,27,0,65],⟨17,true,(348707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [244,7,33,6,265],⟨189,true,(159117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,269,40,21,273],⟨126,true,(211159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,274,8,65],⟨38,true,(452883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [275,29,38,27,65],⟨379,true,(117061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,277,245,33,279,62],⟨178,true,(34119/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,269,45,0,18,21,66],⟨37,true,(118053/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 7)) [113,269,261,21,45,22,66],⟨357,true,(159463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,249,27,253],⟨279,true,(89649/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,276,272,27,62],⟨147,true,(23313/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,262,20,40,252,41,263],⟨269,true,(85493/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,264,38,18,13,45,62],⟨247,true,(256417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,271,77],⟨167,true,(27483/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,280,8,33,1,284,65],⟨79,true,(166291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,278],⟨136,false,(575601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [283,27,270],⟨135,true,(213769/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [271,27,288],⟨136,true,(91061/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [266,27,281],⟨138,true,(232279/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,286],⟨369,false,(548163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [287,284,264],⟨249,true,(23207/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,287,45],⟨457,true,(112643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,292,278,0,8],⟨26,true,(3749/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,275,27,269,56,12,61],⟨78,false,(92671/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,275,27,269,30,295,47],⟨479,true,(144499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,287,285,269,53,55],⟨17,false,(548111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,287,285,269,293,37,46],⟨378,true,(100667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,296,270,285,292,44,48],⟨367,true,(33461/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [273,302,40,35,22,291,270],⟨156,true,(171923/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [294,51,280,302,21,278,86],⟨127,true,(147941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [294,51,280,302,291,303,116],⟨157,true,(8759/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [299,18,289],⟨49,true,(570081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,304,27],⟨237,false,(245439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [301,27,281],⟨138,true,(464929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,302],⟨237,true,(79961/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [304,1,27,0,65],⟨17,true,(69749/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [281,7,33,6,300],⟨189,true,(39793/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,304,40,21,307],⟨126,true,(13199/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,308,8,65],⟨38,true,(113329/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [309,29,38,27,65],⟨379,true,(117063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,311,282,33,313,62],⟨178,true,(8533/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,304,45,0,18,21,66],⟨37,true,(59029/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,286,27,290],⟨279,true,(89671/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,310,306,27,62],⟨147,true,(29147/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,297,20,40,289,41,298],⟨269,true,(21377/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,299,38,18,13,45,62],⟨247,true,(256447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,302,77],⟨167,true,(68709/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,314,8,33,1,317,65],⟨79,true,(2661/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,312],⟨136,false,(71947/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [302,27,321],⟨136,true,(182131/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [301,27,315],⟨138,true,(232497/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,319],⟨369,false,(548133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [320,317,299],⟨249,true,(9067/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [314,302,51],⟨369,true,(343907/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,22,10,3,322,33,317],⟨579,true,(71223/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,320,45],⟨457,true,(56323/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,324,312,0,8],⟨26,true,(59989/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,309,27,304,56,12,61],⟨78,false,(741363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,309,27,304,30,327,47],⟨479,true,(144511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,320,318,304,53,55],⟨17,false,(109617/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,320,318,304,325,37,46],⟨378,true,(100737/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [72,330,305,318,324,44,48],⟨367,true,(133847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [326,51,314,336,21,312,86],⟨127,true,(295893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [82,329,333,330,44,48,328],⟨367,true,(16731/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [333,18,322],⟨49,true,(71267/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,337,27],⟨237,false,(490867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [338,27,321],⟨136,true,(182133/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [335,27,315],⟨138,true,(232567/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,338],⟨237,true,(39981/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [337,1,27,0,65],⟨17,true,(69751/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [315,7,33,6,334],⟨189,true,(15919/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,337,40,21,340],⟨126,true,(211191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,342,8,65],⟨38,true,(226739/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [48,1,341,15,69],⟨36,true,(2843/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [343,29,38,27,65],⟨379,true,(14633/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,345,316,33,347,62],⟨178,true,(170683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,337,45,0,18,21,66],⟨37,true,(236119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,319,27,323],⟨279,true,(89677/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,344,339,27,62],⟨147,true,(23319/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,331,20,40,322,41,332],⟨269,true,(85513/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,333,38,18,13,45,62],⟨247,true,(32057/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [21,51,29,40,86,338,77],⟨167,true,(137419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,349,8,33,1,352,65],⟨79,true,(332637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,346],⟨136,false,(575569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [338,27,356],⟨136,true,(364267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [335,27,350],⟨138,true,(465157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,354],⟨369,false,(548123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [355,352,333],⟨249,true,(580321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [349,338,51],⟨369,true,(42989/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,22,10,3,357,33,352],⟨579,true,(2849/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,4,7,false⟩) [57,111,15,10,18,355,45],⟨457,true,(112647/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,359,346,0,8],⟨26,true,(239961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,true⟩) [65,35,359,346,53,57],⟨26,false,(90669/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,8,true⟩) [65,343,27,337,56,12,61],⟨78,false,(370681/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,343,27,337,30,362,47],⟨479,true,(28903/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,355,353,337,53,55],⟨17,false,(548077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,355,353,337,360,37,46],⟨378,true,(8061/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [361,51,349,338,21,346,86],⟨127,true,(295897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [82,364,369,365,44,48,363],⟨367,true,(2677/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,9) 7)) [369,18,357],⟨49,true,(71269/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,372,27],⟨237,false,(490863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [373,27,356],⟨136,true,(364269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [371,27,350],⟨138,true,(58151/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,40,373],⟨237,true,(6397/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [349,373,51],⟨369,true,(171957/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [372,1,27,0,65],⟨17,true,(348759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [350,7,33,6,370],⟨189,true,(159197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,8,9⟩)) [41,13,354,12,367],⟨289,true,(94113/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [35,372,40,21,375],⟨126,true,(105597/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,377,8,65],⟨38,true,(14173/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,381,351,33,384,62],⟨178,true,(170691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [14,372,45,0,18,21,66],⟨37,true,(5903/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,354,27,358],⟨279,true,(89679/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 9)) [14,33,47,380,374,27,62],⟨147,true,(116597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,366,20,40,357,41,368],⟨269,true,(42757/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,369,38,18,13,45,62],⟨247,true,(256459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,373,8,356,1,40,65],⟨67,true,(300547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,349,8,33,1,387,65],⟨79,true,(2079/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,383],⟨136,false,(287783/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [35,65,376],⟨126,false,(422491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [371,27,385],⟨138,true,(7269/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [77,35,389],⟨369,false,(548121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [390,387,369],⟨249,true,(145083/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,7,false⟩) [57,35,348,366,18,390,45],⟨467,true,(15379/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,376,383,0,8],⟨26,true,(59991/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [65,378,27,372,30,397,47],⟨479,true,(36129/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,390,388,372,53,55],⟨17,false,(274037/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,390,388,372,395,37,46],⟨378,true,(25193/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [77,379,389,35,79,81],⟨469,false,(276539/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [396,51,349,373,21,383,86],⟨127,true,(147949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,8,false⟩) [403,51,400,398,39,41,382],⟨278,true,(118757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,404,27],⟨237,false,(245431/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [65,378,404],⟨137,false,(66003/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [402,27,385],⟨138,true,(93047/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [400,398,51],⟨469,true,(90137/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [404,1,27,0,65],⟨17,true,(8719/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [385,7,33,6,401],⟨189,true,(159199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [378,0,404,8,65],⟨27,true,(242867/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,408,8,65],⟨38,true,(226779/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,411,386,33,413,62],⟨178,true,(85347/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [40,29,51,21,389,27,393],⟨279,true,(179359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [52,399,20,40,392,41,368],⟨269,true,(171029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 2 3 9)) [8,400,38,18,13,45,62],⟨247,true,(12823/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,349,8,33,1,415,65],⟨79,true,(332641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [388,18,410],⟨14,true,(558357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [400,18,418],⟨49,true,(570157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [417,404,388],⟨124,true,(133791/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [402,27,414],⟨138,true,(232619/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [79,415,400],⟨247,false,(89971/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [421],⟨234,false,(66209/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,7,false⟩) [65,35,376,383,404,406],⟨267,false,(204449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [65,378,27,404,54,8],⟨37,false,(417499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,4,true⟩) [65,378,27,404,68,424],⟨347,false,(165221/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,8,false⟩) [65,378,27,404,73,78,46],⟨478,false,(449913/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [66,417,388,404,53,55],⟨17,false,(548073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,417,388,404,422,37,46],⟨378,true,(201551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,4,9,true⟩) [66,417,388,404,74,79],⟨479,false,(6573/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,8,false⟩) [406,373,40,35,78,46,428],⟨468,false,(60459/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [77,379,416,35,79,81],⟨469,false,(553077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [430,27,414],⟨138,true,(93049/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [414,7,33,6,429],⟨189,true,(199/1250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,434,8,65],⟨38,true,(226783/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [52,1,435,386,33,436,62],⟨178,true,(34139/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [427,426,18],⟨34,false,(12243/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [430,27,437],⟨138,true,(232623/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,417,388,404,439,37,46],⟨378,true,(201553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,4,false⟩) [406,373,40,35,58,438,18],⟨46,false,(621361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [440,27,437],⟨138,true,(14539/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [66,417,388,404,442,37,46],⟨378,true,(100777/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [443,27,437],⟨138,true,(465249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [443,349,52],⟨389,true,(205809/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,444,8,65],⟨38,true,(453569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 3 8 9)) [446,400,445,18,20,45,62],⟨478,true,(97089/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [447,388,437],⟨148,true,(48147/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,7,8,9))) [447,400,52],⟨489,true,(215847/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 2 3 9)) [8,449,17,39,13,46,77],⟨48,true,(35369/62500)⟩⟩]

def recordsRootppppmmppmp : Array Endpoint := recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 368

private theorem areaRootppppmmppmpSlice0 :
    runArea tableRootppppmmppmp (seedRecords seedsRootppppmmppmp) ((stepsRootppppmmppmp.drop 0).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 12) := by decide +kernel

private theorem areaRootppppmmppmpSlice1 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 12) ((stepsRootppppmmppmp.drop 12).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 24) := by decide +kernel

private theorem areaRootppppmmppmpSlice2 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 24) ((stepsRootppppmmppmp.drop 24).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 36) := by decide +kernel

private theorem areaRootppppmmppmpSlice3 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 36) ((stepsRootppppmmppmp.drop 36).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 48) := by decide +kernel

private theorem areaRootppppmmppmpSlice4 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 48) ((stepsRootppppmmppmp.drop 48).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 60) := by decide +kernel

private theorem areaRootppppmmppmpSlice5 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 60) ((stepsRootppppmmppmp.drop 60).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 72) := by decide +kernel

private theorem areaRootppppmmppmpSlice6 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 72) ((stepsRootppppmmppmp.drop 72).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 84) := by decide +kernel

private theorem areaRootppppmmppmpSlice7 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 84) ((stepsRootppppmmppmp.drop 84).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 96) := by decide +kernel

private theorem areaRootppppmmppmpSlice8 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 96) ((stepsRootppppmmppmp.drop 96).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 108) := by decide +kernel

private theorem areaRootppppmmppmpSlice9 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 108) ((stepsRootppppmmppmp.drop 108).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 120) := by decide +kernel

private theorem areaRootppppmmppmpSlice10 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 120) ((stepsRootppppmmppmp.drop 120).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 132) := by decide +kernel

private theorem areaRootppppmmppmpSlice11 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 132) ((stepsRootppppmmppmp.drop 132).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 144) := by decide +kernel

private theorem areaRootppppmmppmpSlice12 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 144) ((stepsRootppppmmppmp.drop 144).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 156) := by decide +kernel

private theorem areaRootppppmmppmpSlice13 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 156) ((stepsRootppppmmppmp.drop 156).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 168) := by decide +kernel

private theorem areaRootppppmmppmpSlice14 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 168) ((stepsRootppppmmppmp.drop 168).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 180) := by decide +kernel

private theorem areaRootppppmmppmpSlice15 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 180) ((stepsRootppppmmppmp.drop 180).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 192) := by decide +kernel

private theorem areaRootppppmmppmpSlice16 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 192) ((stepsRootppppmmppmp.drop 192).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 204) := by decide +kernel

private theorem areaRootppppmmppmpSlice17 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 204) ((stepsRootppppmmppmp.drop 204).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 216) := by decide +kernel

private theorem areaRootppppmmppmpSlice18 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 216) ((stepsRootppppmmppmp.drop 216).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 228) := by decide +kernel

private theorem areaRootppppmmppmpSlice19 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 228) ((stepsRootppppmmppmp.drop 228).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 240) := by decide +kernel

private theorem areaRootppppmmppmpSlice20 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 240) ((stepsRootppppmmppmp.drop 240).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 252) := by decide +kernel

private theorem areaRootppppmmppmpSlice21 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 252) ((stepsRootppppmmppmp.drop 252).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 264) := by decide +kernel

private theorem areaRootppppmmppmpSlice22 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 264) ((stepsRootppppmmppmp.drop 264).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 276) := by decide +kernel

private theorem areaRootppppmmppmpSlice23 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 276) ((stepsRootppppmmppmp.drop 276).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 288) := by decide +kernel

private theorem areaRootppppmmppmpSlice24 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 288) ((stepsRootppppmmppmp.drop 288).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 300) := by decide +kernel

private theorem areaRootppppmmppmpSlice25 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 300) ((stepsRootppppmmppmp.drop 300).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 312) := by decide +kernel

private theorem areaRootppppmmppmpSlice26 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 312) ((stepsRootppppmmppmp.drop 312).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 324) := by decide +kernel

private theorem areaRootppppmmppmpSlice27 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 324) ((stepsRootppppmmppmp.drop 324).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 336) := by decide +kernel

private theorem areaRootppppmmppmpSlice28 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 336) ((stepsRootppppmmppmp.drop 336).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 348) := by decide +kernel

private theorem areaRootppppmmppmpSlice29 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 348) ((stepsRootppppmmppmp.drop 348).take 12) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 360) := by decide +kernel

private theorem areaRootppppmmppmpSlice30 :
    runArea tableRootppppmmppmp (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 360) ((stepsRootppppmmppmp.drop 360).take 8) =
      some (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 368) := by decide +kernel

theorem recordsRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : RecordsHold A recordsRootppppmmppmp := by
  have hsigns := signsRootppppmmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmppmp_sound S hp) (ancestorsRootppppmmppmp_sound S hp) seedsRootppppmmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 12) :=
    S.run_area hsigns hbase areaRootppppmmppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 24) :=
    S.run_area hsigns h0 areaRootppppmmppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 36) :=
    S.run_area hsigns h1 areaRootppppmmppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 48) :=
    S.run_area hsigns h2 areaRootppppmmppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 60) :=
    S.run_area hsigns h3 areaRootppppmmppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 72) :=
    S.run_area hsigns h4 areaRootppppmmppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 84) :=
    S.run_area hsigns h5 areaRootppppmmppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 96) :=
    S.run_area hsigns h6 areaRootppppmmppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 108) :=
    S.run_area hsigns h7 areaRootppppmmppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 120) :=
    S.run_area hsigns h8 areaRootppppmmppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 132) :=
    S.run_area hsigns h9 areaRootppppmmppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 144) :=
    S.run_area hsigns h10 areaRootppppmmppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 156) :=
    S.run_area hsigns h11 areaRootppppmmppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 168) :=
    S.run_area hsigns h12 areaRootppppmmppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 180) :=
    S.run_area hsigns h13 areaRootppppmmppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 192) :=
    S.run_area hsigns h14 areaRootppppmmppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 204) :=
    S.run_area hsigns h15 areaRootppppmmppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 216) :=
    S.run_area hsigns h16 areaRootppppmmppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 228) :=
    S.run_area hsigns h17 areaRootppppmmppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 240) :=
    S.run_area hsigns h18 areaRootppppmmppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 252) :=
    S.run_area hsigns h19 areaRootppppmmppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 264) :=
    S.run_area hsigns h20 areaRootppppmmppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 276) :=
    S.run_area hsigns h21 areaRootppppmmppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 288) :=
    S.run_area hsigns h22 areaRootppppmmppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 300) :=
    S.run_area hsigns h23 areaRootppppmmppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 312) :=
    S.run_area hsigns h24 areaRootppppmmppmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 324) :=
    S.run_area hsigns h25 areaRootppppmmppmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 336) :=
    S.run_area hsigns h26 areaRootppppmmppmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 348) :=
    S.run_area hsigns h27 areaRootppppmmppmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 360) :=
    S.run_area hsigns h28 areaRootppppmmppmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootppppmmppmp stepsRootppppmmppmp 368) :=
    S.run_area hsigns h29 areaRootppppmmppmpSlice30
  exact h30

def factorsRootppppmmppmp : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 421 9 0 419,[((-193749879/500000000),[]),((272591/200000),[0,1]),((-272591/200000),[1]),((90597/500000),[1,1]),((409403/500000),[1,3])]⟩,
   ⟨.quadArea (0,8,4,1) true (.original (.scalar 56)) [7] 450 6 419 448,[((-26883214479/100000000000),[]),((624491767871/500000000000),[0,3]),((-624491767871/500000000000),[0,10]),((-10997/12500),[3,11]),((10997/12500),[10])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,65,35,376,383,0,0,8⟩,[((-93/1000),[0,1]),((-105597/500000),[1,2]),((219939802787/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,65,378,27,404,0,0,1⟩,[((-147949/500000),[0]),((-93/1000),[0,1]),((219939802787/250000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,65,378,27,404,0,0,8⟩,[((-6397/20000),[0,1]),((-147949/500000),[1,2]),((219939802787/250000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,0,2,false⟩,66,417,388,404,0,0,9⟩,[((-12823/50000),[0,1]),((-147949/500000),[1]),((10992998497/12500000000),[1,9])]⟩,
   ⟨.endpoint (2,4,7) true 423,[((89971/200000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (2,4,8) false 78,[((714444957/2500000000),[]),(1,[1]),((-1),[1,11]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.endpoint (3,4,9) true 81,[((-42666739671/50000000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (4,7,9) false 431,[((6573/20000),[]),(1,[3,9]),((-1),[3,13]),((-1),[8]),(1,[8,13]),((-1),[9,12]),(1,[12])]⟩,
   ⟨.endpoint (4,6,8) true 432,[((60459/200000),[]),((-1),[3,7]),(1,[3,11]),(1,[6]),((-1),[6,11]),(1,[7,10]),((-1),[10])]⟩,
   ⟨.endpoint (1,3,4) true 68,[((-409403/500000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,3,7) false 407,[((66003/250000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,4,6) false 441,[((621361/1000000),[]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,7) true 378,[((-6397/20000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,6) true 35,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,7) true 417,[((-12823/50000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,7,9) true 415,[((-179359/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 40,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 41,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,9) false 409,[((-90137/250000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) false 27,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 444,[((-465249/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 376,[((-364269/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 30,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,3) true 8,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 412,[((-242867/500000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 399,[((-59991/250000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 446,[((-453569/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,4,7) true 18,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,9) true 420,[((-570157/1000000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,1,2) false 0,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 410,[((-8719/25000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 7,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,6,7) true 391,[((-300547/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (7,8,9) false 52,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,9) true 51,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (8,7,9,1,2) true false (.original (.scalar 80)),[((-8706825679/25000000000),[0,1]),((1023/1000),[0,8]),((-16868174321/25000000000),[0,10]),((1023/1000),[1,9]),((-16868174321/25000000000),[1,11])]⟩,
   ⟨.pentagon (1,2,6,7,9) true false (.original (.scalar 67)),[((342104797467/500000000000),[0,8]),((-342104797467/500000000000),[0,12]),((1023/1000),[1,9]),((-1023/1000),[1,13]),((169395202533/500000000000),[8,13]),((-169395202533/500000000000),[9,12])]⟩,
   ⟨.pentagon (2,7,9,1,0) true true (.original (.scalar 53)),[((-1023/1000),[0,1]),((1023/1000),[0,8]),((9671190683/12500000000),[1,9])]⟩,
   ⟨.pentagon (7,9,0,2,6) true true (.original (.scalar 425)),[((1023/1000),[1,9]),((-1023/1000),[1,13]),((-818551/1000000),[6,9]),((818551/1000000),[6,13]),((818551/1000000),[7,8]),((-818551/1000000),[7,12]),((204449/1000000),[8,13]),((-204449/1000000),[9,12])]⟩,
   ⟨.relation (.quad (0,2,6,7) [5] false) true,[((-449/1000),[]),(1,[1,7]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (7,0,2,6) false (.original (.scalar 59)) [5] (.standard 0),[((2697/5000),[1,7]),((-2697/5000),[1,9]),((17297685691/25000000000),[6,9]),((-17297685691/25000000000),[7,8])]⟩,
   ⟨.quadSupport (3,7,2,8) false (.original (.scalar 406)) [6] (.standard 0),[((-2697/5000),[1,2]),((2697/5000),[1,11]),((24269/500000),[2,8]),((245431/500000),[2,10]),((-24269/500000),[8,11]),((-24269/500000),[9]),((24269/500000),[9,10]),((-245431/500000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),61,8⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 1),(2,4,9),(2,3,9),(3,4,9),true,true,true,(53103/62500),79,38⟩,[((15633969/50000000),[]),((-2432/15625),[1]),((77373/100000),[1,2]),((-309041/500000),[1,13]),((-53103/62500),[2,3]),((37959/500000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-37959/500000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,6,3,4) [7] true (.standard 0),(4,6,9),(3,6,9),(3,4,9),false,false,true,(2697/5000),433,379⟩,[((174594538311/500000000000),[]),((-2697/5000),[2,3]),((553077/1000000),[2,6]),((-13677/1000000),[2,12]),((97743/500000),[3,7]),((171957/500000),[3,13]),((-97743/500000),[6]),((-357591/1000000),[6,13]),((-553077/1000000),[7]),((357591/1000000),[7,12]),((-171957/500000),[12]),((13677/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),394,86⟩,[((-38315286299/500000000000),[]),((419131/1000000),[0,1]),((-420811/500000),[0,6]),((422491/1000000),[0,12]),((90689/500000),[1,7]),((-600509/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmmppmp : List Polynomial := factorsRootppppmmppmp.map PhysicalFactor.polynomial

theorem factorsRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : ∀ p ∈ polynomialsRootppppmmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmppmp_sound S hp) (signsRootppppmmppmp_sound S hp) (recordsRootppppmmppmp_sound S hp)
  decide +kernel

def midRootppppmmppmp : Box := [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)]

def boxRootppppmmppmp : Box := [((820909/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((820909/1000000),(879759/1000000)),((675867/1000000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((676767/1000000),(842381/1000000)),((56769/200000),(50097/100000)),((419729/1000000),(598909/1000000)),((583017/1000000),(19669/25000)),((939519/1000000),1),((105749/1000000),(414511/1000000)),((10571/100000),(210641/1000000)),((189637/200000),1)]

def cutsRootppppmmppmp : List Cut := [
   ⟨31,11,false,(42619/100000)⟩,
   ⟨33,3,true,(675867/1000000)⟩,
   ⟨24,11,false,(414511/1000000)⟩,
   ⟨30,7,true,(13643/50000)⟩,
   ⟨22,7,false,(267007/500000)⟩,
   ⟨16,6,false,(846909/1000000)⟩,
   ⟨29,9,true,(276161/500000)⟩,
   ⟨35,8,true,(198213/500000)⟩,
   ⟨15,8,false,(623691/1000000)⟩,
   ⟨18,8,true,(205217/500000)⟩,
   ⟨12,9,true,(277397/500000)⟩,
   ⟨17,8,false,(31149/50000)⟩,
   ⟨32,8,false,(598909/1000000)⟩,
   ⟨32,9,true,(17889/31250)⟩,
   ⟨25,7,false,(515491/1000000)⟩,
   ⟨51,2,true,(820909/1000000)⟩,
   ⟨51,10,true,(939519/1000000)⟩,
   ⟨52,12,false,(210919/1000000)⟩,
   ⟨53,7,false,(128751/250000)⟩,
   ⟨54,6,true,(337037/500000)⟩,
   ⟨14,0,true,(820909/1000000)⟩,
   ⟨2,7,true,(56769/200000)⟩,
   ⟨3,8,true,(419729/1000000)⟩,
   ⟨4,9,true,(287279/500000)⟩,
   ⟨5,9,true,(575853/1000000)⟩,
   ⟨26,13,true,(189637/200000)⟩,
   ⟨16,6,false,(52769/62500)⟩,
   ⟨32,9,true,(583017/1000000)⟩,
   ⟨52,12,false,(210641/1000000)⟩,
   ⟨53,7,false,(501429/1000000)⟩,
   ⟨54,6,true,(676719/1000000)⟩,
   ⟨16,6,false,(210611/250000)⟩,
   ⟨53,7,false,(50097/100000)⟩,
   ⟨54,6,true,(676767/1000000)⟩,
   ⟨16,6,false,(842381/1000000)⟩]

theorem midRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : midRootppppmmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : boxRootppppmmppmp.Holds x := by
  have hb := midRootppppmmppmp_sound S hp
  have hf := factorsRootppppmmppmp_sound S hp
  have b0 : Box.Holds [((820909/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((820909/1000000),(879759/1000000)),((675867/1000000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((676719/1000000),(210611/250000)),((56769/200000),(501429/1000000)),((419729/1000000),(598909/1000000)),((583017/1000000),(19669/25000)),((939519/1000000),1),((105749/1000000),(414511/1000000)),((10571/100000),(210641/1000000)),((189637/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((820909/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((820909/1000000),(879759/1000000)),((675867/1000000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((676767/1000000),(842381/1000000)),((56769/200000),(50097/100000)),((419729/1000000),(598909/1000000)),((583017/1000000),(19669/25000)),((939519/1000000),1),((105749/1000000),(414511/1000000)),((10571/100000),(210641/1000000)),((189637/200000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmppmp.drop 32).take 3) (by decide +kernel)
  exact b1

def combinationRootppppmmppmp : Combination := ⟨[.coordinate 0 true,.coordinate 1 true,.coordinate 6 false,.coordinate 7 false,.coordinate 9 false,.coordinate 8 false,.coordinate 2 true,.coordinate 11 false,.coordinate 7 true,.coordinate 8 true,.coordinate 13 false,.coordinate 11 true,.physical 42,.physical 40,.physical 41,.coordinate 12 true,.coordinate 10 false,.coordinate 13 true,.coordinate 3 true,.coordinate 6 true,.coordinate 9 true,.coordinate 10 true,.coordinate 0 false,.coordinate 1 false,.coordinate 2 false,.coordinate 12 false,.coordinate 3 false,.physical 28,.physical 34,.physical 36,.physical 7,.physical 8,.physical 11,.physical 20,.physical 21,.physical 9,.physical 27,.physical 37,.physical 18,.physical 39,.physical 38,.physical 23,.physical 6,.physical 19,.physical 32,.physical 13,.physical 10,.physical 0,.physical 1,.physical 51,.physical 47,.physical 49,.physical 48,.physical 50,.physical 45,.physical 46,.physical 44,.physical 43],
   [(13,[0,1,2]),
    (16,[0,1,3]),
    (13,[0,2,4]),
    (1,[0,3,5]),
    (7,[1,1,3]),
    (10,[1,3,6]),
    (9,[1,4,6]),
    (2,[1,6,7]),
    (45,[1,7,8]),
    (15,[1,9,10]),
    (2,[1,11,12]),
    (37,[1,2,4]),
    (11,[1,3,5]),
    (93,[1,3,4]),
    (28,[1,4,5]),
    (24,[1,4,7]),
    (9,[1,4,13]),
    (4,[1,4,14]),
    (16,[1,7,13]),
    (15,[1,10,12]),
    (1,[1,10,14]),
    (23,[4,6,15]),
    (1,[6,15,16]),
    (10,[6,16,17]),
    (13,[3,5,6]),
    (14,[4,6,16]),
    (1,[6,14,16]),
    (2,[10,18,19]),
    (9,[9,10,18]),
    (54,[9,12,18]),
    (99,[10,18,20]),
    (24,[10,18,21]),
    (10,[10,18,22]),
    (5,[10,18,23]),
    (9,[10,18,24]),
    (10,[10,19,20]),
    (10,[7,10,19]),
    (5,[7,13,19]),
    (21,[8,9,10]),
    (63,[8,16,20]),
    (43,[5,8,15]),
    (22,[8,16,23]),
    (9,[8,10,16]),
    (1,[9,10,11]),
    (17,[9,12,17]),
    (6,[9,12,22]),
    (43,[2,9,10]),
    (26,[3,9,13]),
    (4,[5,9,12]),
    (5,[7,9,12]),
    (85,[9,12,25]),
    (2,[15,20,26]),
    (11,[14,15,20]),
    (15,[16,20,23]),
    (38,[10,20,23]),
    (36,[3,13,20]),
    (6,[5,13,20]),
    (8,[14,16,20]),
    (36,[7,13,20]),
    (15,[3,15,21]),
    (22,[13,21,24]),
    (18,[12,21,26]),
    (10,[3,13,21]),
    (19,[3,11,15]),
    (59,[3,5,11]),
    (2,[3,15,26]),
    (2,[16,17,23]),
    (32,[13,17,24]),
    (15,[2,16,17]),
    (10,[3,13,17]),
    (10,[5,13,17]),
    (6,[14,16,17]),
    (2,[16,22,23]),
    (1,[12,22,23]),
    (6,[13,22,24]),
    (17,[16,22,25]),
    (1,[14,16,22]),
    (16,[2,10,23]),
    (28,[3,13,23]),
    (3,[7,10,23]),
    (2,[3,13,24]),
    (20,[5,13,24]),
    (19,[7,13,24]),
    (5,[4,12,26]),
    (21,[2,4,5]),
    (7,[5,10,14]),
    (9,[5,12,13]),
    (45,[4,12,13]),
    (3,[18,27]),
    (8,[8,27]),
    (6,[17,27]),
    (16,[7,27]),
    (13,[19,28]),
    (29,[8,28]),
    (2,[9,28]),
    (4,[21,28]),
    (5,[24,28]),
    (8,[25,28]),
    (5,[29]),
    (17,[21,29]),
    (30,[3,29]),
    (15,[5,29]),
    (4,[10,30]),
    (1,[16,31]),
    (18,[16,32]),
    (29,[33]),
    (5,[18,33]),
    (43,[9,33]),
    (57,[20,33]),
    (5,[23,33]),
    (43,[25,33]),
    (63,[34]),
    (3,[1,34]),
    (41,[17,34]),
    (6,[22,34]),
    (2,[3,34]),
    (19,[7,34]),
    (23,[16,35]),
    (54,[36]),
    (5,[1,36]),
    (26,[8,36]),
    (6,[24,36]),
    (12,[7,36]),
    (5,[13,37]),
    (2,[12,38]),
    (36,[39]),
    (30,[21,39]),
    (13,[11,39]),
    (16,[23,39]),
    (2,[26,39]),
    (43,[1,40]),
    (6,[8,40]),
    (6,[24,40]),
    (43,[2,40]),
    (8,[12,40]),
    (1,[41]),
    (63,[18,41]),
    (12,[23,41]),
    (11,[3,41]),
    (4,[5,41]),
    (100,[25,41]),
    (26,[12,42]),
    (6,[43]),
    (33,[18,43]),
    (21,[9,43]),
    (55,[21,43]),
    (45,[11,43]),
    (10,[17,43]),
    (13,[22,43]),
    (25,[23,43]),
    (43,[25,43]),
    (24,[6,44]),
    (23,[21,44]),
    (58,[17,44]),
    (18,[22,44]),
    (26,[2,44]),
    (34,[3,44]),
    (6,[5,44]),
    (18,[7,44]),
    (14,[16,45]),
    (13,[10,45]),
    (3,[10,46]),
    (6,[10,47]),
    (8,[10,48]),
    (20,[49]),
    (37,[16,50]),
    (48,[16,51]),
    (20,[13,52]),
    (7,[10,53]),
    (30,[10,54]),
    (35,[16,55]),
    (5,[12,56]),
    (4,[10,57]),
    (2,[12,57])]⟩

theorem terminalRootppppmmppmp_checked : combinationRootppppmmppmp.check polynomialsRootppppmmppmp boxRootppppmmppmp = true := by decide +kernel

theorem caseRootppppmmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmppmp) : False :=
  Combination.false_of_check (boxRootppppmmppmp_sound S hp) (factorsRootppppmmppmp_sound S hp) terminalRootppppmmppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
