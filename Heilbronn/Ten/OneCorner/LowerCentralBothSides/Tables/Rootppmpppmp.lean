module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppm

/-! Exact signed and affine deductions for rootppmpppmp. -/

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

def pathRootppmpppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true]

def inputRootppmpppmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((154401/1000000),(617011/1000000)),((105749/1000000),(567789/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((53563/250000),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : inputRootppmpppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp))) (boxRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmp : List SignStep := [
   .box (0,3,7) true (34173953513/500000000000),
   .box (0,7,8) false (1247546603/31250000000),
   .box (1,4,5) false (-38032416757/1000000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-311237097/125000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppmp : List SFact := conclusions (initial ++ pathRootppmpppmp) traceRootppmpppmp

theorem signsRootppmpppmp_checked :
    replaySigns inputRootppmpppmp (initial ++ pathRootppmpppmp) traceRootppmpppmp = some tableRootppmpppmp := by decide +kernel

theorem signsRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : AllHold (SFact.Holds V) tableRootppmpppmp :=
  S.stage_signs hp (inputRootppmpppmp_sound S hp) signsRootppmpppmp_checked

def seedsRootppmpppmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(7867/25000)⟩ 0,(7867/25000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(7867/25000)⟩ 1,(7867/25000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨17,true,(3217/25000)⟩ 2,(3217/25000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 3,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 4,(156869/1000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨79,true,(115379/1000000)⟩ 5,(115379/1000000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 6,(428087/1000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨129,true,(93323/1000000)⟩ 7,(93323/1000000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 8,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 9,(60101/500000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 10,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 11,(121583/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨245,true,(110997/1000000)⟩ 12,(110997/1000000)),
   (.ancestor ⟨247,true,(110997/1000000)⟩ 13,(110997/1000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 14,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 15,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 16,(18341/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨359,true,(290079/1000000)⟩ 17,(290079/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 18,(12089/15625)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,6) true .box,(17297685691/25000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(20706097/25000000)),
   (.cap (0,4,8) false .box,(95117462921/100000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 19,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,4) true .box,(53829/100000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,5) true .box,(67435642279/100000000000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 20,(423169/1000000)),
   (.cap (3,4,8) true .box,(225606406887/500000000000)),
   (.cap (3,5,9) false .box,(793865072259/1000000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmpppmp : Array Endpoint := #[
   ⟨12,true,(7867/25000)⟩,
   ⟨14,true,(7867/25000)⟩,
   ⟨17,true,(3217/25000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨79,true,(115379/1000000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨129,true,(93323/1000000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨245,true,(110997/1000000)⟩,
   ⟨247,true,(110997/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨359,true,(290079/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨347,false,(423169/1000000)⟩]

theorem seedsRootppmpppmp_checked :
    (seedsRootppmpppmp.all (fun (b,v) => b.check inputRootppmpppmp tableRootppmpppmp ancestorsRootppmpppmp v)) = true := by decide +kernel

private theorem ancestorRootppmpppmpValue0 :
    recordAt recordsRootppmpppm 66 = (⟨12,true,(7867/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue1 :
    recordAt recordsRootppmpppm 63 = (⟨14,true,(7867/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue2 :
    recordAt recordsRootppmpppm 59 = (⟨17,true,(3217/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue3 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue4 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue5 :
    recordAt recordsRootppmpppm 62 = (⟨79,true,(115379/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue6 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue7 :
    recordAt recordsRootppmpppm 58 = (⟨129,true,(93323/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue8 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue9 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue10 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue11 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue12 :
    recordAt recordsRootppmpppm 39 = (⟨245,true,(110997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue13 :
    recordAt recordsRootppmpppm 40 = (⟨247,true,(110997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue14 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue15 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue16 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue17 :
    recordAt recordsRootppmpppm 65 = (⟨359,true,(290079/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue18 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue19 :
    recordAt recordsRootppmpppm 45 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpValue20 :
    recordAt recordsRootppmpppm 37 = (⟨347,false,(423169/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : RecordsHold A ancestorsRootppmpppmp := by
  intro i hi
  have h : i < 21 := hi
  interval_cases i
  · change (⟨12,true,(7867/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue0 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 66)
  · change (⟨14,true,(7867/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue1 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 63)
  · change (⟨17,true,(3217/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue2 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 59)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 135)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 124)
  · change (⟨79,true,(115379/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue5 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 62)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 121)
  · change (⟨129,true,(93323/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue7 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 58)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 137)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 131)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 134)
  · change (⟨245,true,(110997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue12 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 39)
  · change (⟨247,true,(110997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue13 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 40)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 127)
  · change (⟨359,true,(290079/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue17 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 65)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue18 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmp) (by decide +kernel) hp)) 120)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue19 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 45)
  · change (⟨347,false,(423169/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpValue20 ▸ (S.area_record (recordsRootppmpppm_sound S (scope_sound (earlier := pathRootppmpppm) (later := pathRootppmpppmp) (by decide +kernel) hp)) 37)

def stepsRootppmpppmp : List AreaStep := [
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,15,31,42],⟨579,true,(9569/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [55,18,8,3,16,32,43],⟨589,true,(161447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,0,8,true⟩) [57,26,13,4,58,64],⟨78,false,(414129/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,1,3,true⟩) [57,26,13,4,1,67],⟨137,false,(399231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,1,8,true⟩) [57,26,13,4,5,69],⟨178,false,(296009/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,3,8,true⟩) [57,26,13,4,11,23,45],⟨378,true,(107623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [60,35,12,8,56,65,20],⟨135,false,(370217/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [61,38,14,8,2,17,25],⟨145,true,(154177/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [61,38,14,8,6,19,30],⟨159,true,(93043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [67,44,26,22,56,63],⟨37,false,(147517/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [67,44,26,22,65,70],⟨237,false,(291517/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,5,false⟩) [67,44,26,22,84,72],⟨357,false,(617307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [68,51,29,26,0,7,9],⟨27,true,(19561/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [88,48,41,33,59,62],⟨26,false,(647877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [88,48,41,33,19,24,31],⟨169,true,(9739/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [88,48,41,33,70,73],⟨346,false,(86813/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,47,78],⟨569,true,(131129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [75,94,49,46,34,39,43],⟨268,true,(49647/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,2,5,6],⟨17,true,(10163/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,85,28,86],⟨157,true,(1253/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [77,54,53,52,37,71],⟨247,false,(277909/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,3,8,false⟩) [77,54,53,52,74,76],⟨378,false,(59579/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,96],⟨14,true,(5447/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,94],⟨359,true,(317129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [9,22,41,1,90,21,65],⟨67,true,(144489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 6)) [12,21,50,1,14,20,84],⟨46,true,(113067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [1,50,20,14,100,46,63],⟨156,true,(129781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,53,7,31,100,42,66],⟨79,true,(118967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [46,21,104],⟨135,true,(315781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [100],⟨12,true,(5447/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,18,8,3,102,29,41],⟨567,true,(99189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,105,31,42],⟨579,true,(96121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,100,17,25],⟨145,true,(315219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,19,92],⟨159,true,(23419/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [91,38,14,8,13,36,51],⟨457,true,(95583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,106,97],⟨156,true,(16711/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,101,109],⟨569,true,(135737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,9,true⟩) [89,108,48,46,24,111,31],⟨169,true,(1523/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,100,5,6],⟨17,true,(167041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,110,28,111],⟨157,true,(25333/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,116],⟨14,true,(353041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,113],⟨135,true,(39961/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,114],⟨359,true,(321737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,107,57],⟨129,true,(48701/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [107,53,7,31,118,42,66],⟨79,true,(7689/62500)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [118],⟨12,true,(353041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,122,31,42],⟨579,true,(3019/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,118,17,25],⟨145,true,(63171/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,121,115],⟨159,true,(94273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,119,117],⟨156,true,(134529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [88,48,41,33,121,24,31],⟨169,true,(98041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,120,124],⟨569,true,(34201/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,118,5,6],⟨17,true,(167621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,125,28,126],⟨157,true,(127189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,130],⟨14,true,(353621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,127],⟨135,true,(320529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,129],⟨359,true,(80701/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,123,57],⟨129,true,(48967/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [123,53,7,31,132,42,66],⟨79,true,(61777/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [132],⟨12,true,(353621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,136,31,42],⟨579,true,(3021/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,132,17,25],⟨145,true,(157969/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,135,128],⟨159,true,(94431/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,133,131],⟨156,true,(67373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [88,48,41,33,135,24,31],⟨169,true,(49063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,134,138],⟨569,true,(68509/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,132,5,6],⟨17,true,(10481/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,139,28,140],⟨157,true,(127317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,144],⟨14,true,(11053/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,141],⟨135,true,(160373/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,143],⟨359,true,(161509/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,137,57],⟨129,true,(24501/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [137,53,7,31,146,42,66],⟨79,true,(123623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [146],⟨12,true,(11053/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,150,31,42],⟨579,true,(2417/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,146,17,25],⟨145,true,(315949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,149,142],⟨159,true,(47227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [68,51,29,26,151,7,9],⟨27,true,(159523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,147,145],⟨156,true,(134801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [88,48,41,33,149,24,31],⟨169,true,(98137/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,148,152],⟨569,true,(137057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,146,5,6],⟨17,true,(83853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,153,28,154],⟨157,true,(25467/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,159],⟨14,true,(176853/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,156],⟨135,true,(320801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,158],⟨359,true,(323057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,151,57],⟨129,true,(98013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [9,22,41,1,155,21,65],⟨67,true,(18159/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,41,22,9,159,33,87],⟨126,true,(122923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [151,53,7,31,161,42,66],⟨79,true,(7727/62500)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [161],⟨12,true,(176853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,18,8,3,167,31,42],⟨579,true,(48341/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,161,17,25],⟨145,true,(6319/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,164,157],⟨159,true,(11807/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,162,160],⟨156,true,(134813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [88,48,41,33,164,24,31],⟨169,true,(49069/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,163,169],⟨569,true,(27413/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,161,5,6],⟨17,true,(167707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,170,28,171],⟨157,true,(127337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,175],⟨14,true,(353707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,172],⟨135,true,(320813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,174],⟨359,true,(64613/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,168,57],⟨129,true,(49007/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [37,168,17,10,60],⟨128,true,(9717/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [91,38,14,8,177,17,25],⟨145,true,(315951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [91,38,14,8,6,180,173],⟨159,true,(94457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,178,176],⟨156,true,(26963/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [88,48,41,33,40,179,169],⟨569,true,(68533/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [77,54,53,52,177,5,6],⟨17,true,(41927/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [77,54,53,52,17,181,180],⟨127,true,(72457/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [77,54,53,52,182,28,183],⟨157,true,(63669/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [26,13,186],⟨14,true,(88427/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,184],⟨135,true,(64163/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [46,49,185],⟨359,true,(161533/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [189],⟨12,true,(88427/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [88,48,41,33,192,1,186],⟨16,true,(254879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [88,48,41,33,18,190,188],⟨156,true,(4213/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,21,194],⟨135,true,(20051/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,6,27,192,57],⟨129,true,(19603/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [192,53,7,31,189,42,66],⟨79,true,(61817/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [54,9,16,41,197,95,80],⟨269,true,(11777/125000)⟩⟩]

def recordsRootppmpppmp : Array Endpoint := recordsThrough seedsRootppmpppmp stepsRootppmpppmp 121

theorem recordsRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : RecordsHold A recordsRootppmpppmp := by
  have hsigns := signsRootppmpppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmp_sound S hp) (ancestorsRootppmpppmp_sound S hp) seedsRootppmpppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpppmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppmpppmp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppmpppmp stepsRootppmpppmp 121) :=
    S.run_area hsigns h4 (ss := (stepsRootppmpppmp.drop 120).take 1) (by decide +kernel)
  exact h5

def factorsRootppmpppmp : List PhysicalFactor := [
   ⟨.endpoint (1,3,5) false 195,[((-20051/62500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,6) false 193,[((-254879/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) true 14,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 169,[((-48341/500000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootppmpppmp : List Polynomial := factorsRootppmpppmp.map PhysicalFactor.polynomial

theorem factorsRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : ∀ p ∈ polynomialsRootppmpppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmp_sound S hp) (signsRootppmpppmp_sound S hp) (recordsRootppmpppmp_sound S hp)
  decide +kernel

def midRootppmpppmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((154401/1000000),(617011/1000000)),((105749/1000000),(567789/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((53563/250000),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmpppmp : List Cut := [
   ⟨1,6,true,(144857/500000)⟩,
   ⟨2,4,true,(78573/500000)⟩,
   ⟨0,5,false,(17467/31250)⟩,
   ⟨3,8,true,(6853/31250)⟩]

theorem midRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : midRootppmpppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmp) : boxRootppmpppmp.Holds x := by
  have hb := midRootppmpppmp_sound S hp
  have hf := factorsRootppmpppmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmp.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
