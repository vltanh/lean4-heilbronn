module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmpmm

/-! Exact signed and affine deductions for rootpmmpmmpmmp. -/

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

def pathRootpmmpmmpmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,6) true]

def inputRootpmmpmmpmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : inputRootpmmpmmpmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))) (boxRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpmmp : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (-3998209733/250000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (3,7,9) false (3230013343/40000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (78810715911/1000000000000),
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,6,7),[],1,Bracket.fact (7,3,1) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (646641822871/1000000000000) .box,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true)]

def tableRootpmmpmmpmmp : List SFact := conclusions (initial ++ pathRootpmmpmmpmmp) traceRootpmmpmmpmmp

theorem signsRootpmmpmmpmmp_checked :
    replaySigns inputRootpmmpmmpmmp (initial ++ pathRootpmmpmmpmmp) traceRootpmmpmmpmmp = some tableRootpmmpmmpmmp := by decide +kernel

theorem signsRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : AllHold (SFact.Holds V) tableRootpmmpmmpmmp :=
  S.stage_signs hp (inputRootpmmpmmpmmp_sound S hp) signsRootpmmpmmpmmp_checked

def seedsRootpmmpmmpmmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.cost (0,1,3) false [6,7],(347/500)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 1,(310879/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [6],(279/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 2,(156869/1000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 3,(444837/1000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨59,true,(98529/1000000)⟩ 4,(98529/1000000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(64659/200000)⟩ 5,(64659/200000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(33609/100000)⟩ 6,(33609/100000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.ancestor ⟨136,true,(57157/500000)⟩ 7,(57157/500000)),
   (.ancestor ⟨137,true,(11179/100000)⟩ 8,(11179/100000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 9,(37697/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 10,(218287/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(286011/1000000)⟩ 11,(286011/1000000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨247,true,(160959/1000000)⟩ 12,(160959/1000000)),
   (.ancestor ⟨249,true,(4741/31250)⟩ 13,(4741/31250)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 14,(123477/1000000)),
   (.ancestor ⟨267,true,(27459/200000)⟩ 15,(27459/200000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 16,(119711/1000000)),
   (.ancestor ⟨458,true,(18399/125000)⟩ 17,(18399/125000)),
   (.ancestor ⟨567,true,(100011/1000000)⟩ 18,(100011/1000000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.ancestor ⟨27,false,(318623/500000)⟩ 19,(318623/500000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,5) false .box,(437071980349/1000000000000)),
   (.cap (0,5,9) true .box,(60583227321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,5) false .box,(481946238949/1000000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 20,(153/500)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨179,false,(74379/250000)⟩ 21,(74379/250000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨237,false,(655547/1000000)⟩ 22,(655547/1000000)),
   (.cap (2,3,8) false .box,(11252789583/25000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,4,5) true .box,(639802445837/1000000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.ancestor ⟨357,false,(557599/1000000)⟩ 23,(557599/1000000)),
   (.cap (3,5,9) false .box,(785266397867/1000000000000)),
   (.cap (4,5,8) true .box,(692228073837/1000000000000))]

def ancestorsRootpmmpmmpmmp : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨59,true,(98529/1000000)⟩,
   ⟨126,true,(64659/200000)⟩,
   ⟨128,true,(33609/100000)⟩,
   ⟨136,true,(57157/500000)⟩,
   ⟨137,true,(11179/100000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨148,true,(218287/1000000)⟩,
   ⟨156,true,(286011/1000000)⟩,
   ⟨247,true,(160959/1000000)⟩,
   ⟨249,true,(4741/31250)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨267,true,(27459/200000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨458,true,(18399/125000)⟩,
   ⟨567,true,(100011/1000000)⟩,
   ⟨27,false,(318623/500000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨179,false,(74379/250000)⟩,
   ⟨237,false,(655547/1000000)⟩,
   ⟨357,false,(557599/1000000)⟩]

theorem seedsRootpmmpmmpmmp_checked :
    (seedsRootpmmpmmpmmp.all (fun (b,v) => b.check inputRootpmmpmmpmmp tableRootpmmpmmpmmp ancestorsRootpmmpmmpmmp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue0 :
    recordAt recordsRootpmmpmmpmm 70 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue1 :
    recordAt recordsRootpmmpmmpmm 60 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue2 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue3 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue4 :
    recordAt recordsRootpmmpmmpmm 61 = (⟨59,true,(98529/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue5 :
    recordAt recordsRootpmmpmmpmm 121 = (⟨126,true,(64659/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue6 :
    recordAt recordsRootpmmpmmpmm 122 = (⟨128,true,(33609/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue7 :
    recordAt recordsRootpmmpmmpmm 98 = (⟨136,true,(57157/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue8 :
    recordAt recordsRootpmmpmmpmm 97 = (⟨137,true,(11179/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue9 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue10 :
    recordAt recordsGlobalFinal 129 = (⟨148,true,(218287/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue11 :
    recordAt recordsRootpmmpmmpmm 86 = (⟨156,true,(286011/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue12 :
    recordAt recordsRootpmmpmmpmm 78 = (⟨247,true,(160959/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue13 :
    recordAt recordsRootpmmpmmpmm 29 = (⟨249,true,(4741/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue14 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue15 :
    recordAt recordsRootpmmpmmpmm 119 = (⟨267,true,(27459/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue16 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue17 :
    recordAt recordsRootpmmpmmpmm 71 = (⟨458,true,(18399/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue18 :
    recordAt recordsRootpmmpmmpmm 82 = (⟨567,true,(100011/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue19 :
    recordAt recordsRootpmmpmmpmm 74 = (⟨27,false,(318623/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue20 :
    recordAt recordsRootpmmpmmpmm 53 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue21 :
    recordAt recordsRootpmmpmmpmm 57 = (⟨179,false,(74379/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue22 :
    recordAt recordsRootpmmpmmpmm 75 = (⟨237,false,(655547/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmpValue23 :
    recordAt recordsRootpmmpmmpmm 76 = (⟨357,false,(557599/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : RecordsHold A ancestorsRootpmmpmmpmmp := by
  intro i hi
  have h : i < 24 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue0 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 70)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue1 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 60)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 124)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 143)
  · change (⟨59,true,(98529/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue4 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 61)
  · change (⟨126,true,(64659/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue5 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 121)
  · change (⟨128,true,(33609/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue6 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 122)
  · change (⟨136,true,(57157/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue7 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 98)
  · change (⟨137,true,(11179/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue8 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 97)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 126)
  · change (⟨148,true,(218287/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 129)
  · change (⟨156,true,(286011/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue11 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 86)
  · change (⟨247,true,(160959/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue12 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 78)
  · change (⟨249,true,(4741/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue13 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 29)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 132)
  · change (⟨267,true,(27459/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue15 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 119)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 138)
  · change (⟨458,true,(18399/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue17 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 71)
  · change (⟨567,true,(100011/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue18 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 82)
  · change (⟨27,false,(318623/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue19 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 74)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue20 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 53)
  · change (⟨179,false,(74379/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue21 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 57)
  · change (⟨237,false,(655547/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue22 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 75)
  · change (⟨357,false,(557599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmpValue23 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp)) 76)

def stepsRootpmmpmmpmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [68,47,23],⟨156,false,(566697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,53],⟨357,true,(286011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,24,0,64],⟨17,true,(56433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [21,31,22,28,70],⟨139,true,(64969/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,23,30,82],⟨137,true,(132651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,9,23,2,56],⟨236,true,(56879/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,86,48,22,79],⟨136,true,(68937/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,3⟩)) [17,8,22,3,57],⟨235,true,(67417/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,10,48,5,74],⟨67,true,(98013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [19,11,33,2,20,10,56],⟨278,true,(15603/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [86,56,84],⟨37,false,(634243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,84,90],⟨16,true,(303879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [89,3,8],⟨23,true,(160417/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,90],⟨37,true,(284013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,86],⟨237,false,(654109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [91,19,33],⟨128,true,(34203/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [87,42,48],⟨237,true,(344053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [94],⟨12,true,(160417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,2,true⟩) [56,88,9,93,99,64],⟨126,false,(299303/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,88,9,93,94,15],⟨236,true,(123643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [61,41,14,3,56,64,85],⟨135,false,(386493/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,2,true⟩) [92,48,90,9,59,60],⟨26,false,(640239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [64,98,86,19,56,94],⟨37,false,(302867/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [100,42,32,19,55,103],⟨27,false,(15819/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,5,true⟩) [102,47,29,88,102],⟨156,false,(16941/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,83,30,86,97,36,40],⟨278,true,(185143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,5,false⟩) [102,83,30,86,102],⟨357,false,(109467/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,1,3,true⟩) [106,53,32,30,22,88],⟨137,true,(142709/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [96,48,42,101,5,95],⟨67,true,(1241/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,50,43,101,39,83,54],⟨567,true,(3561/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,3,true⟩) [108,111,48,47,22,109],⟨136,true,(17771/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,110],⟨37,true,(1783/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [64,19,109],⟨237,false,(644051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [107,19,33],⟨128,true,(371143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [102,47,112],⟨156,false,(268909/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [102,109,30],⟨357,false,(537277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,111],⟨357,true,(18747/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,109,99,64],⟨17,true,(62703/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,112,30,116],⟨137,true,(14459/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,9,112,94,56],⟨236,true,(125209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,120,48,22,117],⟨136,true,(29031/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,113,48,5,114],⟨67,true,(101101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,119,123],⟨16,true,(319507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,123],⟨37,true,(287101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,120],⟨237,false,(64217/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,122],⟨156,false,(534831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [120,102,30],⟨357,false,(133849/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [121,42,48],⟨237,true,(22219/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,2,true⟩) [56,122,9,124,99,64],⟨126,false,(58867/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,122,9,124,94,15],⟨236,true,(63149/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,2,true⟩) [104,48,123,9,59,105],⟨26,false,(633269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [64,129,120,19,56,94],⟨37,false,(589441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [130,42,32,19,55,132],⟨27,false,(3933/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,118,30,120,115,36,40],⟨278,true,(200931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,1,3,true⟩) [127,111,32,30,22,122],⟨137,true,(145917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [126,48,42,131,5,125],⟨67,true,(50893/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,50,43,131,39,118,54],⟨567,true,(57733/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,3,true⟩) [128,138,48,47,22,136],⟨136,true,(18237/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,137],⟨37,true,(143893/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [64,19,136],⟨237,false,(640843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [135,19,33],⟨128,true,(386931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [102,47,139],⟨156,false,(53409/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [102,136,30],⟨357,false,(534069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,138],⟨357,true,(150733/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,136,99,64],⟨17,true,(7911/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,139,30,143],⟨137,true,(146249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,9,139,94,56],⟨236,true,(126569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,147,48,22,144],⟨136,true,(36579/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,140,48,5,141],⟨67,true,(1596/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [36,146,25,5,142,140,64],⟨78,true,(46943/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,146,150],⟨16,true,(8043/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,150],⟨37,true,(18009/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,147],⟨237,false,(640511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,149],⟨156,false,(53367/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [147,102,30],⟨357,false,(533737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [148,42,48],⟨237,true,(5576/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,2,true⟩) [56,149,9,152,99,64],⟨126,false,(117417/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,149,9,152,94,15],⟨236,true,(63361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [58,33,151,146,12,85,51],⟨379,true,(156263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,2,true⟩) [133,48,150,9,59,134],⟨26,false,(628839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [133,48,150,9,12,160],⟨369,true,(94839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [64,157,147,19,56,94],⟨37,false,(587177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [158,42,32,19,55,161],⟨27,false,(157047/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,145,30,147,142,36,40],⟨278,true,(207633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,1,3,true⟩) [155,138,32,30,22,149],⟨137,true,(146437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [154,48,42,159,5,153],⟨67,true,(51137/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,162,43,159,39,145,54],⟨567,true,(11563/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,3,true⟩) [156,168,48,47,22,166],⟨136,true,(3661/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,167],⟨37,true,(144137/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [64,19,166],⟨237,false,(640323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [165,19,33],⟨128,true,(393633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [102,47,169],⟨156,false,(266773/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [102,166,30],⟨357,false,(533549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,168],⟨357,true,(30163/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,166,99,64],⟨17,true,(63383/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,169,30,173],⟨137,true,(146493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,9,169,94,56],⟨236,true,(126767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,177,48,22,174],⟨136,true,(146501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,170,48,5,171],⟨67,true,(25583/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [36,176,25,5,172,170,64],⟨78,true,(190203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,176,180],⟨16,true,(161049/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,180],⟨37,true,(72083/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,177],⟨237,false,(640267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,179],⟨156,false,(106697/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [177,102,30],⟨357,false,(533493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [178,42,48],⟨237,true,(178531/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,2,true⟩) [56,179,9,182,99,64],⟨126,false,(586833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,179,9,182,94,15],⟨236,true,(126789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [58,33,181,176,12,85,51],⟨379,true,(156291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,2,true⟩) [163,48,180,9,59,164],⟨26,false,(628107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [163,48,180,9,12,190],⟨369,true,(95209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [64,187,177,19,56,94],⟨37,false,(146711/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [188,42,32,19,55,191],⟨27,false,(62801/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,175,30,177,172,36,40],⟨278,true,(210311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,1,3,true⟩) [185,168,32,30,22,179],⟨137,true,(3663/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [184,48,42,189,5,183],⟨67,true,(102353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,192,43,189,39,175,54],⟨567,true,(1807/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,3,true⟩) [186,198,48,47,22,196],⟨136,true,(146521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,197],⟨37,true,(288353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [64,19,196],⟨237,false,(8003/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [195,19,33],⟨128,true,(396311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [102,47,199],⟨156,false,(106693/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [102,196,30],⟨357,false,(266733/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,198],⟨357,true,(18853/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,196,99,64],⟨17,true,(31699/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,199,30,203],⟨137,true,(146529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,207,48,22,204],⟨136,true,(14653/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,200,48,5,201],⟨67,true,(51181/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [36,206,25,5,202,200,64],⟨78,true,(191119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [208,9,56],⟨16,false,(64023/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,206,209],⟨16,true,(161079/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,209],⟨37,true,(144181/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,207],⟨237,false,(640231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,208],⟨156,false,(33341/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [207,102,30],⟨357,false,(533457/1000000)⟩⟩,
   ⟨.support (.pentagon (5,7,9,4,3) false) [205,77],⟨457,true,(112991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,208,9,212,94,15],⟨236,true,(317/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [211,32,209,206,7,21,44],⟨347,true,(116719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [58,33,210,206,12,85,51],⟨379,true,(156301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [194,39,13,3,7,35,219],⟨345,true,(33379/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [193,48,209,9,12,220],⟨369,true,(19053/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,4,true⟩) [64,218,208,18,67,73],⟨346,false,(173789/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,205,30,207,202,36,40],⟨278,true,(211363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,1,3,true⟩) [215,198,32,30,22,208],⟨137,true,(146533/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [214,48,42,218,5,213],⟨67,true,(20473/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,222,43,218,39,205,54],⟨567,true,(2313/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,3,true⟩) [216,227,48,47,22,225],⟨136,true,(146533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,226],⟨37,true,(57673/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [64,19,225],⟨237,false,(640227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [224,19,33],⟨128,true,(397363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [102,47,228],⟨156,false,(533453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [102,225,30],⟨357,false,(533453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [217,26,30],⟨145,true,(298991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [30,32,227],⟨156,true,(6033/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [47,48,227],⟨357,true,(6033/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,225,99,64],⟨17,true,(126801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [22,32,228,30,232],⟨137,true,(29307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,9,228,94,56],⟨236,true,(126801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [47,238,48,22,233],⟨136,true,(29307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,5,9⟩)) [46,234,221,28,67],⟨459,true,(16431/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [42,229,48,5,230],⟨67,true,(51183/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [36,237,25,5,231,229,64],⟨78,true,(19147/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [39,85,54,15,41,238,102],⟨279,true,(122537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [240,9,56],⟨16,false,(25609/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [32,237,242],⟨16,true,(322167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [48,9,242],⟨37,true,(144183/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [64,19,238],⟨237,false,(25609/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [244,19,34],⟨129,true,(308537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,240],⟨156,false,(533451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [47,102,235],⟨136,false,(11823/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [236,102,30],⟨137,false,(11823/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [239,42,48],⟨237,true,(44637/125000)⟩⟩,
   ⟨.support (.pentagon (5,7,9,4,3) false) [236,77],⟨457,true,(3531/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,2,3,false⟩) [56,240,9,246,94,15],⟨236,true,(63401/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [58,33,243,237,12,85,51],⟨379,true,(78153/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,8,false⟩) [64,255,240,18,69,75],⟨368,false,(435627/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [64,253,238,19,99,1],⟨17,true,(63401/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [64,253,238,19,56,94],⟨37,false,(293393/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,231,36,40],⟨278,true,(105887/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,6,false⟩) [250,227,32,30,251,47],⟨367,false,(3597/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,true⟩) [248,48,42,255,5,247],⟨67,true,(102367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [32,258,262],⟨16,true,(322169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [48,9,262],⟨37,true,(288367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [260,19,33],⟨128,true,(198887/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [254,26,30],⟨145,true,(18687/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [255,42,48],⟨237,true,(357097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [256,9,48,12,259],⟨369,true,(3811/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [255,43,268],⟨239,true,(315077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,7,false⟩) [259,48,262,9,5,248],⟨267,false,(98267/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,265,36,40],⟨278,true,(105967/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [271,19,33],⟨128,true,(198967/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 8)) [36,258,25,5,272,264,64],⟨78,true,(95829/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [58,33,273,258,12,85,51],⟨379,true,(39077/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,272,36,40],⟨278,true,(211997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [275,19,33],⟨128,true,(397997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,276,36,40],⟨278,true,(106011/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [277,19,33],⟨128,true,(199011/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,278,36,40],⟨278,true,(212031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [279,19,33],⟨128,true,(398031/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,280,36,40],⟨278,true,(42407/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [281,19,33],⟨128,true,(79607/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,282,36,40],⟨278,true,(53009/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [283,19,33],⟨128,true,(99509/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,2,8,false⟩) [102,236,30,238,284,36,40],⟨278,true,(212037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [285,19,33],⟨128,true,(398037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 8)) [36,30,25,39,286,236,64],⟨578,true,(162249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,8))) [33,30,287],⟨158,true,(348249/1000000)⟩⟩]

def recordsRootpmmpmmpmmp : Array Endpoint := recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 207

private theorem areaRootpmmpmmpmmpSlice0 :
    runArea tableRootpmmpmmpmmp (seedRecords seedsRootpmmpmmpmmp) ((stepsRootpmmpmmpmmp.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 20) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice1 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 20) ((stepsRootpmmpmmpmmp.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 40) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice2 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 40) ((stepsRootpmmpmmpmmp.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 60) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice3 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 60) ((stepsRootpmmpmmpmmp.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 80) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice4 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 80) ((stepsRootpmmpmmpmmp.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 100) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice5 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 100) ((stepsRootpmmpmmpmmp.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 120) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice6 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 120) ((stepsRootpmmpmmpmmp.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 140) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice7 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 140) ((stepsRootpmmpmmpmmp.drop 140).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 160) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice8 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 160) ((stepsRootpmmpmmpmmp.drop 160).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 180) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice9 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 180) ((stepsRootpmmpmmpmmp.drop 180).take 20) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 200) := by decide +kernel

private theorem areaRootpmmpmmpmmpSlice10 :
    runArea tableRootpmmpmmpmmp (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 200) ((stepsRootpmmpmmpmmp.drop 200).take 7) =
      some (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 207) := by decide +kernel

theorem recordsRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : RecordsHold A recordsRootpmmpmmpmmp := by
  have hsigns := signsRootpmmpmmpmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpmmp_sound S hp) (ancestorsRootpmmpmmpmmp_sound S hp) seedsRootpmmpmmpmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 20) :=
    S.run_area hsigns hbase areaRootpmmpmmpmmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 40) :=
    S.run_area hsigns h0 areaRootpmmpmmpmmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 60) :=
    S.run_area hsigns h1 areaRootpmmpmmpmmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 80) :=
    S.run_area hsigns h2 areaRootpmmpmmpmmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 100) :=
    S.run_area hsigns h3 areaRootpmmpmmpmmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 120) :=
    S.run_area hsigns h4 areaRootpmmpmmpmmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 140) :=
    S.run_area hsigns h5 areaRootpmmpmmpmmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 160) :=
    S.run_area hsigns h6 areaRootpmmpmmpmmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 180) :=
    S.run_area hsigns h7 areaRootpmmpmmpmmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 200) :=
    S.run_area hsigns h8 areaRootpmmpmmpmmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmp stepsRootpmmpmmpmmp 207) :=
    S.run_area hsigns h9 areaRootpmmpmmpmmpSlice10
  exact h10

def factorsRootpmmpmmpmmp : List PhysicalFactor := [
   ⟨.quadArea (1,2,3,9) false (.original (.scalar 64)) [6,7] 15 249 85 269,[((-20470237613/500000000000),[]),((-411969/500000),[0]),((-13955395383/250000000000),[0,1]),((219939895383/250000000000),[0,12]),((13955395383/250000000000),[1,13]),((-411969/500000),[2,12]),((411969/500000),[13])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 65)) [7] 16 249 28 38,[((-440913/31250000),[]),((-5097724621/12500000000),[0,1]),((-1473818469/3125000000),[0,3]),((10992998497/12500000000),[0,12]),((5097724621/12500000000),[1,13]),((1473818469/3125000000),[3,13]),((-1473818469/3125000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,0,1,false⟩,56,240,263,9,0,56,0⟩,[((437207729/1562500000),[]),((322169/1000000),[0]),((-10997/12500),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,1,3,true⟩,56,240,263,9,1,0,0⟩,[((29329/40000),[0]),((-10997/12500),[0,6]),((10997/12500),[2,6]),((-10997/12500),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,3,true⟩,245,32,258,262,1,240,0⟩,[((420423/1000000),[0]),((63401/500000),[0,6]),((-25609/40000),[0,8]),((-63401/500000),[2,6]),((25609/40000),[2,8]),((63401/500000),[7]),((-25609/40000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,245,32,258,262,263,0,0⟩,[((21889/40000),[0,6]),((-25609/40000),[0,8]),((-25609/40000),[6,9]),((25609/40000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,1,true⟩,64,255,240,18,0,99,1⟩,[((-64659/200000),[0]),((-29307/200000),[0,1]),((219939895383/250000000000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,64,267,238,19,0,99,1⟩,[((-93/1000),[0]),((-29307/200000),[0,1]),((219939895383/250000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,3),6,0,2,false⟩,102,47,240,235,99,3,94⟩,[((-21557493/1000000000),[]),((-93/1000),[0,1]),((-6033/20000),[1,2]),((-29307/200000),[1,5]),((386493/500000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,5,9),7,5,9,false⟩,71,54,34,30,31,0,0⟩,[((93/1000),[0,4]),((-93/1000),[0,12]),((-96703136503/200000000000),[4,9]),((78103136503/200000000000),[4,13]),((96703136503/200000000000),[5,8]),((-78103136503/200000000000),[5,12]),((-96703136503/200000000000),[8,13]),((96703136503/200000000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,1,3,true⟩,248,48,42,255,15,0,238⟩,[((420423/1000000),[0]),((93/1000),[0,1]),((-25609/40000),[0,6]),((63401/500000),[0,8]),((-93/1000),[1,2]),((25609/40000),[2,6]),((-63401/500000),[2,8]),((-25609/40000),[7]),((63401/500000),[9])]⟩,
   ⟨.endpoint (2,6,7) true 270,[((98267/250000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (3,4,5) true 77,[((-360197554163/1000000000000),[]),(1,[2,3]),((-1),[2,4]),((-1),[3,5]),(1,[4]),(1,[5])]⟩,
   ⟨.endpoint (3,6,8) true 257,[((435627/1000000),[]),(1,[2,6]),((-1),[2,10]),((-1),[6,11]),((-1),[7]),(1,[7,10]),(1,[11])]⟩,
   ⟨.endpoint (1,3,5) false 102,[((386493/500000),[]),((-1),[0]),(1,[0,4]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 36,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,7) false 39,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) true 42,[((-27459/200000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (3,4,8) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 46,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,6,7) false 48,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,8) true 49,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,7) true 19,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,6) true 18,[((-64659/200000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 238,[((-29307/200000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,5) false 22,[((-347/500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 240,[((-29307/200000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,8) false 27,[((-218287/1000000),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 28,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 34,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,9) true 31,[((-279/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,5,6) true 235,[((-6033/20000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 32,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 4,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 264,[((-288367/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) false 8,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) true 9,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,6) false 263,[((-322169/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) false 54,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (5,6,7) true 227,[((-2313/20000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (1,7,3,4,9) true false (.original (.scalar 72)),[((181371/250000),[0,3]),((-181371/250000),[0,12]),((-1023/1000),[3,9]),((74379/250000),[3,13]),((1023/1000),[8]),((-1023/1000),[8,13]),((1023/1000),[9,12]),((-74379/250000),[12])]⟩,
   ⟨.pentagon (7,3,4,9,1) true false (.original (.scalar 252)),[((-1023/1000),[0]),((80583/125000),[0,8]),((11823/31250),[0,12]),((-1023/1000),[2,12]),((-80583/125000),[8,13]),((80583/125000),[9,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (3,4,9,1,7) true true (.original (.scalar 252)),[((11823/31250),[]),((-1023/1000),[0]),((1023/1000),[0,3]),((-11823/31250),[2,3]),((-80583/125000),[2,8]),((-80583/125000),[3,9]),((80583/125000),[8]),((80583/125000),[9])]⟩,
   ⟨.pentagon (6,3,4,1,7) true false (.original (.scalar 261)),[((1023/1000),[0]),((-99099/125000),[0,6]),((-3597/15625),[0,8]),((1023/1000),[2,8]),((99099/125000),[6,9]),((-99099/125000),[7,8]),((-1023/1000),[9])]⟩,
   ⟨.pentagon (4,1,7,6,3) true false (.original (.scalar 67)),[((-717/1000),[]),((1023/1000),[0]),((-1023/1000),[0,6]),((717/1000),[2,3]),((153/500),[2,6]),((-717/1000),[3,7]),((717/1000),[6]),((-153/500),[7])]⟩,
   ⟨.pentagon (5,2,3,9,1) true false (.original (.scalar 66)),[((-1023/1000),[0,1]),((541053761051/1000000000000),[0,4]),((481946238949/1000000000000),[0,12]),((1023/1000),[1,13]),((-541053761051/1000000000000),[4,13]),((541053761051/1000000000000),[5,12])]⟩,
   ⟨.pentagon (3,4,9,1,6) true false (.original (.scalar 223)),[((-337711/500000),[0]),((1023/1000),[0,3]),((-173789/500000),[0,6]),((-337711/500000),[2,6]),((-1023/1000),[3,7]),((1023/1000),[6]),((337711/500000),[7])]⟩,
   ⟨.pentagon (0,3,4,9,1) true false (.original (.scalar 56)),[((-1023/1000),[0]),((10997/12500),[0,12]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (4,1,0,8,3) true true (.original (.scalar 78)),[((-251630492443/500000000000),[]),((251630492443/500000000000),[0]),((259869507557/500000000000),[0,3]),((-1023/1000),[0,10]),((251630492443/500000000000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.pentagon (0,5,3,4,9) true false (.original (.scalar 63)),[((-1023/1000),[3,5]),((60583227321/100000000000),[3,13]),((1023/1000),[4]),((-1023/1000),[4,13]),((1023/1000),[5,12]),((-60583227321/100000000000),[12])]⟩,
   ⟨.pentagon (0,5,3,9,1) true false (.original (.scalar 57)),[((-1023/1000),[0,4]),((6785269967/12500000000),[0,12]),((1023/1000),[4,13]),((-1023/1000),[5,12])]⟩,
   ⟨.relation (.quad (0,3,9,1) [6,7] false) true,[((-93/125),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (0,5,6,1) [7] false) true,[((-449/1000),[]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.relation (.quad (1,5,2,6) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,6]),((-1),[1,5]),(1,[1,7])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.spread (0,2,6,1) 5 7 0 6 true (1457/250),[((-135501/250000),[]),(1,[0,6]),(1,[1,7]),((-1),[4,7]),(1,[5,6]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.quadSupport (6,7,0,2) true (.original (.scalar 270)) [5] (.opposite [5] [5] 12),[((279/250),[1,9]),((-180733/250000),[6,9]),((180733/250000),[7,8])]⟩,
   ⟨.quadSupport (5,3,7,0) true (.original (.scalar 62)) [6] (.opposite [] [6] (149/20)),[((-255778019651/1000000000000),[2,4]),((-437071980349/1000000000000),[2,8]),((255778019651/1000000000000),[4,9]),((255778019651/1000000000000),[5]),((-255778019651/1000000000000),[5,8]),((437071980349/1000000000000),[9])]⟩,
   ⟨.quadSupport (8,4,1,5) true (.original (.scalar 81)) [7] (.opposite [7] [7] 12),[((692228073837/1000000000000),[0,3]),((-279/250),[0,4]),((423771926163/1000000000000),[0,10]),((-279/250),[3,5]),((423771926163/1000000000000),[3,11]),((279/250),[4]),((-423771926163/1000000000000),[10])]⟩,
   ⟨.quadSupport (1,5,4,9) false (.original (.scalar 70)) [7] (.standard 0),[((-2697/5000),[0,3]),((-336696307/1562500000),[0,4]),((1179508807/1562500000),[0,12]),((2697/5000),[3,13]),((336696307/1562500000),[4,13]),((-336696307/1562500000),[5,12]),((-2697/5000),[12])]⟩,
   ⟨.quadSupport (3,4,7,2) true (.original (.scalar 73)) [6] (.opposite [6] [] (149/20)),[((-17867988843/250000000000),[]),((13857/20000),[1]),((-13857/20000),[1,9]),((17867988843/250000000000),[2,3]),((-17867988843/250000000000),[2,8]),((155344511157/250000000000),[3,9]),((-155344511157/250000000000),[8]),((17867988843/250000000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,9,7,5) [6] true (.opposite [6] [] (149/20)),(3,5,9),(3,7,9),(3,5,7),false,false,false,(13857/20000),80,274⟩,[((-30685855029448759/250000000000000000),[]),((39077/250000),[2,4]),((92416397867/1000000000000),[2,8]),((-248724397867/1000000000000),[2,12]),((-13857/20000),[4,9]),((268271/500000),[4,13]),((-39077/250000),[5]),((13857/20000),[5,8]),((-268271/500000),[5,12]),((-785266397867/1000000000000),[8,13]),((-92416397867/1000000000000),[9]),((785266397867/1000000000000),[9,12]),((248724397867/1000000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,3,9,7) [6] true (.standard 0),(3,5,7),(3,5,9),(5,7,9),false,false,false,(2697/5000),236,80⟩,[((-4737512178331611/20000000000000000),[]),((547516397867/1000000000000),[2,4]),((-245866397867/1000000000000),[2,8]),((-6033/20000),[2,12]),((-785266397867/1000000000000),[4,9]),((951/4000),[4,13]),((-547516397867/1000000000000),[5]),((785266397867/1000000000000),[5,8]),((-951/4000),[5,12]),((-2697/5000),[8,13]),((245866397867/1000000000000),[9]),((2697/5000),[9,12]),((6033/20000),[13])]⟩]

def polynomialsRootpmmpmmpmmp : List Polynomial := factorsRootpmmpmmpmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : ∀ p ∈ polynomialsRootpmmpmmpmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmpmmp_sound S hp) (signsRootpmmpmmpmmp_sound S hp) (recordsRootpmmpmmpmmp_sound S hp)
  decide +kernel

def midRootpmmpmmpmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmpmmp : Box := [((347/500),(435113/500000)),((52771/100000),(435113/500000)),((568189/1000000),(435113/500000)),((57191/125000),(435113/500000)),((229661/1000000),(617011/1000000)),((5343/50000),(176233/1000000)),((455377/1000000),(164899/200000)),((89383/250000),(359847/500000)),((193607/1000000),(230277/500000)),((99593/250000),(28339/40000)),((356243/500000),1),((5343/50000),(9588/15625)),((153607/1000000),(227731/500000)),((5343/6250),1)]

def cutsRootpmmpmmpmmp : List Cut := [
   ⟨42,0,true,(347/500)⟩,
   ⟨30,3,true,(409631/1000000)⟩,
   ⟨30,13,true,(83653/100000)⟩,
   ⟨33,12,true,(76663/500000)⟩,
   ⟨38,7,true,(317247/1000000)⟩,
   ⟨28,7,false,(29329/40000)⟩,
   ⟨44,8,false,(34447/62500)⟩,
   ⟨27,2,true,(65699/125000)⟩,
   ⟨27,5,false,(1161/6250)⟩,
   ⟨26,9,false,(29329/40000)⟩,
   ⟨34,6,true,(108123/250000)⟩,
   ⟨39,9,true,(19501/50000)⟩,
   ⟨70,8,false,(66969/125000)⟩,
   ⟨71,8,false,(513491/1000000)⟩,
   ⟨2,6,false,(164899/200000)⟩,
   ⟨4,9,false,(722943/1000000)⟩,
   ⟨5,9,false,(717591/1000000)⟩,
   ⟨6,6,true,(218591/500000)⟩,
   ⟨8,7,true,(170181/500000)⟩,
   ⟨9,8,false,(484293/1000000)⟩,
   ⟨10,7,false,(732611/1000000)⟩,
   ⟨30,0,false,(871921/1000000)⟩,
   ⟨30,3,true,(457247/1000000)⟩,
   ⟨30,13,true,(426549/500000)⟩,
   ⟨37,1,true,(100129/200000)⟩,
   ⟨28,7,false,(731849/1000000)⟩,
   ⟨44,8,false,(115567/250000)⟩,
   ⟨22,7,false,(364587/500000)⟩,
   ⟨27,2,true,(138113/250000)⟩,
   ⟨27,5,false,(91379/500000)⟩,
   ⟨39,9,true,(79043/200000)⟩,
   ⟨48,2,false,(871921/1000000)⟩,
   ⟨47,1,false,(871921/1000000)⟩,
   ⟨16,3,false,(871921/1000000)⟩,
   ⟨3,7,false,(181673/250000)⟩,
   ⟨4,9,false,(716501/1000000)⟩,
   ⟨5,9,false,(355599/500000)⟩,
   ⟨6,6,true,(450869/1000000)⟩,
   ⟨8,7,true,(351117/1000000)⟩,
   ⟨10,7,false,(45221/62500)⟩,
   ⟨36,11,true,(106661/1000000)⟩,
   ⟨30,0,false,(870581/1000000)⟩,
   ⟨30,13,true,(85447/100000)⟩,
   ⟨37,1,true,(508869/1000000)⟩,
   ⟨37,5,true,(106661/1000000)⟩,
   ⟨33,12,true,(38391/250000)⟩,
   ⟨40,4,true,(228989/1000000)⟩,
   ⟨44,8,false,(461217/1000000)⟩,
   ⟨22,7,false,(14433/20000)⟩,
   ⟨27,2,true,(282619/500000)⟩,
   ⟨27,5,false,(2772/15625)⟩,
   ⟨39,9,true,(49711/125000)⟩,
   ⟨48,2,false,(870581/1000000)⟩,
   ⟨47,1,false,(870581/1000000)⟩,
   ⟨16,3,false,(870581/1000000)⟩,
   ⟨5,9,false,(11081/15625)⟩,
   ⟨6,6,true,(452239/1000000)⟩,
   ⟨8,7,true,(356329/1000000)⟩,
   ⟨36,11,true,(4273/40000)⟩,
   ⟨30,0,false,(108787/125000)⟩,
   ⟨30,3,true,(91497/200000)⟩,
   ⟨30,13,true,(854801/1000000)⟩,
   ⟨37,1,true,(104843/200000)⟩,
   ⟨37,5,true,(4273/40000)⟩,
   ⟨33,12,true,(153607/1000000)⟩,
   ⟨40,4,true,(22953/100000)⟩,
   ⟨44,8,false,(460693/1000000)⟩,
   ⟨22,7,false,(720163/1000000)⟩,
   ⟨27,2,true,(567629/1000000)⟩,
   ⟨27,5,false,(22059/125000)⟩,
   ⟨39,9,true,(7963/20000)⟩,
   ⟨48,2,false,(108787/125000)⟩,
   ⟨47,1,false,(108787/125000)⟩,
   ⟨16,3,false,(108787/125000)⟩,
   ⟨5,9,false,(354329/500000)⟩,
   ⟨6,6,true,(90959/200000)⟩,
   ⟨8,7,true,(44663/125000)⟩,
   ⟨36,11,true,(5343/50000)⟩,
   ⟨30,0,false,(870237/1000000)⟩,
   ⟨30,3,true,(57191/125000)⟩,
   ⟨30,13,true,(854869/1000000)⟩,
   ⟨37,1,true,(105399/200000)⟩,
   ⟨37,5,true,(5343/50000)⟩,
   ⟨40,4,true,(114823/500000)⟩,
   ⟨44,8,false,(460597/1000000)⟩,
   ⟨22,7,false,(359913/500000)⟩,
   ⟨27,2,true,(142033/250000)⟩,
   ⟨27,5,false,(88137/500000)⟩,
   ⟨39,9,true,(49781/125000)⟩,
   ⟨48,2,false,(870237/1000000)⟩,
   ⟨47,1,false,(870237/1000000)⟩,
   ⟨16,3,false,(870237/1000000)⟩,
   ⟨5,9,false,(708543/1000000)⟩,
   ⟨6,6,true,(227629/500000)⟩,
   ⟨7,8,true,(12093/62500)⟩,
   ⟨8,7,true,(357509/1000000)⟩,
   ⟨30,0,false,(435113/500000)⟩,
   ⟨30,13,true,(5343/6250)⟩,
   ⟨37,1,true,(527587/1000000)⟩,
   ⟨40,4,true,(229661/1000000)⟩,
   ⟨44,8,false,(14393/31250)⟩,
   ⟨22,7,false,(35987/50000)⟩,
   ⟨27,2,true,(568189/1000000)⟩,
   ⟨27,5,false,(176233/1000000)⟩,
   ⟨39,9,true,(12447/31250)⟩,
   ⟨48,2,false,(435113/500000)⟩,
   ⟨47,1,false,(435113/500000)⟩,
   ⟨16,3,false,(435113/500000)⟩,
   ⟨5,9,false,(708501/1000000)⟩,
   ⟨6,6,true,(455357/1000000)⟩,
   ⟨7,8,true,(96793/500000)⟩,
   ⟨8,7,true,(89383/250000)⟩,
   ⟨37,1,true,(52771/100000)⟩,
   ⟨44,8,false,(92113/200000)⟩,
   ⟨22,7,false,(89963/125000)⟩,
   ⟨39,9,true,(9959/25000)⟩,
   ⟨5,9,false,(28339/40000)⟩,
   ⟨6,6,true,(455377/1000000)⟩,
   ⟨7,8,true,(193607/1000000)⟩,
   ⟨44,8,false,(230277/500000)⟩,
   ⟨22,7,false,(359847/500000)⟩,
   ⟨39,9,true,(99593/250000)⟩]

theorem midRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : midRootpmmpmmpmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmpmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmpmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : boxRootpmmpmmpmmp.Holds x := by
  have hb := midRootpmmpmmpmmp_sound S hp
  have hf := factorsRootpmmpmmpmmp_sound S hp
  have b0 : Box.Holds [((347/500),(871921/1000000)),((100129/200000),(879439/1000000)),((138113/250000),(871921/1000000)),((457247/1000000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(91379/500000)),((218591/500000),(164899/200000)),((170181/500000),(364587/500000)),((3022/15625),(115567/250000)),((79043/200000),(717591/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((76663/500000),(227731/500000)),((426549/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmpmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(108787/125000)),((104843/200000),(870581/1000000)),((282619/500000),(870581/1000000)),((91497/200000),(870581/1000000)),((228989/1000000),(617011/1000000)),((4273/40000),(2772/15625)),((452239/1000000),(164899/200000)),((356329/1000000),(14433/20000)),((3022/15625),(461217/1000000)),((49711/125000),(11081/15625)),((356243/500000),1),((4273/40000),(9588/15625)),((38391/250000),(227731/500000)),((854801/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmpmmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(870237/1000000)),((105399/200000),(870237/1000000)),((142033/250000),(870237/1000000)),((57191/125000),(870237/1000000)),((114823/500000),(617011/1000000)),((5343/50000),(88137/500000)),((227629/500000),(164899/200000)),((357509/1000000),(359913/500000)),((12093/62500),(460597/1000000)),((49781/125000),(708543/1000000)),((356243/500000),1),((5343/50000),(9588/15625)),((153607/1000000),(227731/500000)),((854869/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmmpmmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((347/500),(435113/500000)),((52771/100000),(435113/500000)),((568189/1000000),(435113/500000)),((57191/125000),(435113/500000)),((229661/1000000),(617011/1000000)),((5343/50000),(176233/1000000)),((455377/1000000),(164899/200000)),((89383/250000),(359847/500000)),((193607/1000000),(230277/500000)),((99593/250000),(28339/40000)),((356243/500000),1),((5343/50000),(9588/15625)),((153607/1000000),(227731/500000)),((5343/6250),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmmpmmp.drop 96).take 26) (by decide +kernel)
  exact b3

def combinationRootpmmpmmpmmp : Combination := ⟨[.coordinate 0 true,.coordinate 8 true,.coordinate 7 false,.coordinate 12 true,.physical 48,.coordinate 0 false,.physical 46,.coordinate 2 false,.coordinate 1 true,.coordinate 5 true,.coordinate 10 true,.coordinate 3 false,.coordinate 13 false,.coordinate 4 false,.coordinate 3 true,.coordinate 1 false,.physical 47,.coordinate 4 true,.coordinate 8 false,.coordinate 9 false,.coordinate 5 false,.coordinate 6 true,.coordinate 11 true,.coordinate 7 true,.coordinate 9 true,.coordinate 12 false,.coordinate 11 false,.coordinate 13 true,.coordinate 6 false,.coordinate 10 false,.physical 17,.physical 20,.physical 29,.physical 21,.physical 30,.coordinate 2 true,.physical 37,.physical 12,.physical 33,.physical 23,.physical 13,.physical 43,.physical 25,.physical 32,.physical 24,.physical 28,.physical 44,.physical 31,.physical 35,.physical 22,.physical 41,.physical 27,.physical 14,.physical 26,.physical 18,.physical 19,.physical 11,.physical 39,.physical 45,.physical 64,.physical 60,.physical 61,.physical 65,.physical 66,.physical 0,.physical 1,.physical 62,.physical 63,.physical 67,.physical 68,.physical 69,.physical 15,.physical 16,.physical 57,.physical 56,.physical 59,.physical 58,.physical 54,.physical 52,.physical 53,.physical 55,.physical 49,.physical 50,.physical 51],
   [(1,[0,1,2]),
    (2,[0,3,4]),
    (5,[0,5,6]),
    (6,[0,6,7]),
    (3,[5,8,9]),
    (6,[4,8,10]),
    (13,[8,11,12]),
    (2,[8,12,13]),
    (28,[9,12,14]),
    (22,[12,14,15]),
    (1,[12,14,16]),
    (7,[9,12,17]),
    (7,[5,12,17]),
    (6,[12,15,17]),
    (2,[11,12,17]),
    (9,[12,17,18]),
    (7,[9,9,18]),
    (27,[3,5,9]),
    (7,[3,9,15]),
    (19,[3,7,9]),
    (1,[3,9,11]),
    (10,[3,9,18]),
    (4,[3,9,19]),
    (2,[5,9,13]),
    (7,[5,9,18]),
    (3,[9,15,20]),
    (9,[9,15,18]),
    (1,[7,9,11]),
    (4,[7,9,18]),
    (7,[9,13,19]),
    (4,[9,12,18]),
    (1,[1,4,21]),
    (13,[4,10,21]),
    (6,[5,21,22]),
    (9,[4,5,21]),
    (2,[11,15,23]),
    (2,[13,16,23]),
    (2,[16,16,23]),
    (9,[1,1,12]),
    (2,[1,4,24]),
    (3,[1,4,10]),
    (12,[1,5,7]),
    (5,[1,7,7]),
    (8,[1,4,18]),
    (9,[1,19,25]),
    (4,[1,12,19]),
    (13,[5,15,24]),
    (14,[5,11,24]),
    (6,[7,15,24]),
    (1,[11,15,24]),
    (4,[16,18,24]),
    (3,[6,24,26]),
    (36,[5,7,10]),
    (17,[5,15,22]),
    (19,[5,11,22]),
    (9,[3,3,5]),
    (17,[3,5,15]),
    (33,[3,5,11]),
    (2,[3,5,13]),
    (7,[3,5,19]),
    (2,[3,11,19]),
    (1,[3,13,19]),
    (7,[6,27,27]),
    (4,[6,18,27]),
    (3,[6,16,27]),
    (27,[5,5,13]),
    (2,[2,5,5]),
    (19,[5,7,15]),
    (20,[5,11,15]),
    (2,[5,13,15]),
    (19,[5,7,13]),
    (2,[5,11,13]),
    (21,[5,11,16]),
    (11,[5,13,18]),
    (21,[5,13,19]),
    (1,[5,19,28]),
    (9,[5,26,28]),
    (5,[5,12,18]),
    (3,[5,6,18]),
    (1,[4,5,25]),
    (8,[7,13,15]),
    (9,[11,15,20]),
    (1,[2,6,15]),
    (3,[12,15,18]),
    (3,[4,15,29]),
    (1,[4,7,11]),
    (1,[2,6,7]),
    (1,[6,7,18]),
    (5,[6,7,19]),
    (26,[6,7,25]),
    (7,[11,12,20]),
    (1,[11,12,19]),
    (8,[11,12,25]),
    (1,[12,13,25]),
    (1,[2,6,16]),
    (4,[19,19,25]),
    (3,[5,30]),
    (10,[28,30]),
    (11,[18,30]),
    (12,[19,30]),
    (19,[5,31]),
    (5,[28,31]),
    (3,[19,31]),
    (4,[12,32]),
    (18,[33]),
    (8,[17,33]),
    (1,[9,33]),
    (24,[34]),
    (20,[34,35]),
    (12,[24,34]),
    (8,[3,34]),
    (28,[27,34]),
    (5,[15,34]),
    (10,[13,34]),
    (6,[18,34]),
    (31,[16,34]),
    (5,[36]),
    (9,[14,36]),
    (7,[5,36]),
    (2,[28,36]),
    (2,[2,36]),
    (10,[18,36]),
    (18,[19,36]),
    (18,[12,37]),
    (27,[5,38]),
    (17,[7,38]),
    (14,[8,39]),
    (100,[1,39]),
    (5,[6,40]),
    (7,[4,41]),
    (32,[18,42]),
    (1,[3,43]),
    (5,[5,43]),
    (22,[44]),
    (54,[21,44]),
    (4,[24,44]),
    (20,[10,44]),
    (14,[22,44]),
    (6,[3,44]),
    (9,[27,44]),
    (5,[5,44]),
    (5,[15,44]),
    (23,[7,44]),
    (1,[11,44]),
    (11,[13,44]),
    (9,[20,44]),
    (14,[18,44]),
    (93,[1,45]),
    (11,[46]),
    (7,[9,46]),
    (4,[24,46]),
    (1,[3,46]),
    (4,[27,46]),
    (8,[15,46]),
    (9,[18,46]),
    (11,[8,47]),
    (14,[7,47]),
    (100,[28,47]),
    (33,[48]),
    (35,[8,48]),
    (2,[24,48]),
    (57,[10,48]),
    (14,[22,48]),
    (6,[7,48]),
    (8,[18,48]),
    (61,[49]),
    (7,[0,49]),
    (12,[8,49]),
    (7,[35,49]),
    (8,[1,49]),
    (29,[10,49]),
    (2,[27,49]),
    (2,[19,49]),
    (14,[26,49]),
    (33,[50]),
    (8,[35,50]),
    (2,[27,50]),
    (7,[15,50]),
    (2,[19,50]),
    (14,[26,50]),
    (1,[0,51]),
    (16,[8,51]),
    (8,[25,51]),
    (8,[6,52]),
    (27,[29,53]),
    (9,[1,54]),
    (4,[19,54]),
    (5,[16,55]),
    (10,[29,56]),
    (4,[9,57]),
    (1,[16,57]),
    (2,[16,58]),
    (1,[4,59]),
    (13,[6,60]),
    (1,[4,61]),
    (2,[12,62]),
    (1,[6,63]),
    (2,[6,64]),
    (18,[12,65]),
    (2,[9,66]),
    (22,[18,66]),
    (1,[5,67]),
    (24,[19,67]),
    (14,[12,68]),
    (20,[12,69]),
    (25,[12,70]),
    (19,[21,71]),
    (2,[15,72]),
    (2,[12,73]),
    (8,[6,74]),
    (2,[6,75]),
    (1,[12,76]),
    (3,[6,77]),
    (30,[29,78]),
    (6,[29,79]),
    (1,[4,80]),
    (4,[12,81]),
    (3,[6,82]),
    (3,[4,83])]⟩

theorem terminalRootpmmpmmpmmp_checked : combinationRootpmmpmmpmmp.check polynomialsRootpmmpmmpmmp boxRootpmmpmmpmmp = true := by decide +kernel

theorem caseRootpmmpmmpmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmp) : False :=
  Combination.false_of_check (boxRootpmmpmmpmmp_sound S hp) (factorsRootpmmpmmpmmp_sound S hp) terminalRootpmmpmmpmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
