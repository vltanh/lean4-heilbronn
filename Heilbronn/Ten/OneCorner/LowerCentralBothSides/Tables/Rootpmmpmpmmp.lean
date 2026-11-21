module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpmm

/-! Exact signed and affine deductions for rootpmmpmpmmp. -/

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

def pathRootpmmpmpmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) false,Bracket.fact (1,6,7) true]

def inputRootpmmpmpmmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

theorem inputRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : inputRootpmmpmpmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))) (boxRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmmp : List SignStep := [
   .box (0,4,5) false (266476533/12500000000),
   .box (0,4,6) false (-3751310949/200000000000),
   .box (0,5,9) true (-7208938391/125000000000),
   .box (0,6,9) true (-179504285381/1000000000000),
   .box (0,7,8) false (48401952257/1000000000000),
   .box (1,3,5) false (-110250965187/500000000000),
   .box (1,4,5) false (-2668242483/12500000000),
   .box (1,5,6) true (30450373233/500000000000),
   .box (1,5,8) true (9949688679/500000000000),
   .box (2,3,5) true (-56100366813/500000000000),
   .box (2,4,5) true (-218767623/3125000000),
   .box (2,5,6) false (30833418539/1000000000000),
   .box (2,5,9) false (1875604529/31250000000),
   .box (3,5,9) false (-255570669313/1000000000000),
   .box (4,5,6) true (45476420187/500000000000),
   .box (4,5,8) true (-82615953287/500000000000),
   .box (5,6,9) true (36174368881/1000000000000),
   .box (5,7,8) false (88355504637/1000000000000),
   .box (5,8,9) true (-61628305953/1000000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,3,4,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmpmmp : List SFact := conclusions (initial ++ pathRootpmmpmpmmp) traceRootpmmpmpmmp

theorem signsRootpmmpmpmmp_checked :
    replaySigns inputRootpmmpmpmmp (initial ++ pathRootpmmpmpmmp) traceRootpmmpmpmmp = some tableRootpmmpmpmmp := by decide +kernel

theorem signsRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : AllHold (SFact.Holds V) tableRootpmmpmpmmp :=
  S.stage_signs hp (inputRootpmmpmpmmp_sound S hp) signsRootpmmpmpmmp_checked

def seedsRootpmmpmpmmp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(7169367/25000000)),
   (.floor (0,1,5) false,(16500197/100000000)),
   (.floor (0,1,6) false,(49812197/125000000)),
   (.floor (0,1,7) false,(81465537/500000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(164841/500000)⟩ 0,(164841/500000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(21839/125000)⟩ 1,(21839/125000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(75278477949/200000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.floor (0,3,9) true,(509435818301/1000000000000)),
   (.ancestor ⟨45,true,(68749/500000)⟩ 2,(68749/500000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨79,true,(35811/250000)⟩ 4,(35811/250000)),
   (.floor (1,2,3) true,(499403249687/1000000000000)),
   (.floor (1,2,4) true,(22754622031/50000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(20363/125000)⟩ 5,(20363/125000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(149129/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(30377/250000)⟩ 6,(30377/250000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.floor (2,3,9) true,(164930129037/500000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.ancestor ⟨249,true,(163291/1000000)⟩ 7,(163291/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.ancestor ⟨269,true,(109383/1000000)⟩ 8,(109383/1000000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.ancestor ⟨379,true,(124143/1000000)⟩ 9,(124143/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,5,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(723981458641/1000000000000)),
   (.cap (0,1,4) false .box,(124721522051/200000000000)),
   (.cap (0,1,6) false .box,(145889490789/200000000000)),
   (.cap (0,1,9) false .box,(357084181699/1000000000000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,5) true .box,(18798293003/62500000000)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (0,3,4) true .box,(40386498683/50000000000)),
   (.cap (0,3,9) true .box,(949143503197/1000000000000)),
   (.cap (0,4,6) false .box,(38622364887/50000000000)),
   (.cap (0,4,9) true .box,(311803/500000)),
   (.cap (1,2,3) true .box,(850871/1000000)),
   (.ancestor ⟨124,false,(721/1000)⟩ 10,(721/1000)),
   (.cap (1,2,9) true .box,(137904203/250000000)),
   (.cap (1,3,4) true .box,(94723514443/200000000000)),
   (.cap (1,3,9) true .box,(401979559307/1000000000000)),
   (.cap (1,4,9) true .box,(47705859/250000000)),
   (.cap (1,6,9) true .box,(467410661223/1000000000000)),
   (.cap (2,3,4) true .box,(27245377969/50000000000)),
   (.ancestor ⟨235,false,(268991/500000)⟩ 11,(268991/500000)),
   (.cap (2,3,7) true .box,(651111164459/1000000000000)),
   (.cap (2,3,9) true .box,(803505124571/1000000000000)),
   (.cap (2,5,9) false .box,(282993026301/500000000000)),
   (.cap (3,4,5) true .box,(24658687787/40000000000)),
   (.ancestor ⟨346,false,(89727/250000)⟩ 12,(89727/250000)),
   (.cap (3,4,9) true .box,(184547919809/500000000000)),
   (.cap (3,5,9) false .box,(774191756577/1000000000000))]

def ancestorsRootpmmpmpmmp : Array Endpoint := #[
   ⟨23,true,(164841/500000)⟩,
   ⟨26,true,(21839/125000)⟩,
   ⟨45,true,(68749/500000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨79,true,(35811/250000)⟩,
   ⟨126,true,(20363/125000)⟩,
   ⟨156,true,(30377/250000)⟩,
   ⟨249,true,(163291/1000000)⟩,
   ⟨269,true,(109383/1000000)⟩,
   ⟨379,true,(124143/1000000)⟩,
   ⟨124,false,(721/1000)⟩,
   ⟨235,false,(268991/500000)⟩,
   ⟨346,false,(89727/250000)⟩]

theorem seedsRootpmmpmpmmp_checked :
    (seedsRootpmmpmpmmp.all (fun (b,v) => b.check inputRootpmmpmpmmp tableRootpmmpmpmmp ancestorsRootpmmpmpmmp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue0 :
    recordAt recordsRootpmmpmpmm 75 = (⟨23,true,(164841/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue1 :
    recordAt recordsRootpmmpmpmm 69 = (⟨26,true,(21839/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue2 :
    recordAt recordsRootpmmpmpmm 40 = (⟨45,true,(68749/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue4 :
    recordAt recordsRootpmmpmpmm 46 = (⟨79,true,(35811/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue5 :
    recordAt recordsRootpmmpmpmm 43 = (⟨126,true,(20363/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue6 :
    recordAt recordsRootpmmpmpmm 54 = (⟨156,true,(30377/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue7 :
    recordAt recordsRootpmmpmpmm 59 = (⟨249,true,(163291/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue8 :
    recordAt recordsRootpmmpmpmm 71 = (⟨269,true,(109383/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue9 :
    recordAt recordsRootpmmpmpmm 72 = (⟨379,true,(124143/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue10 :
    recordAt recordsRootpmmpmpmm 50 = (⟨124,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue11 :
    recordAt recordsRootpmmpmpmm 37 = (⟨235,false,(268991/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmpValue12 :
    recordAt recordsRootpmmpmpmm 39 = (⟨346,false,(89727/250000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : RecordsHold A ancestorsRootpmmpmpmmp := by
  intro i hi
  have h : i < 13 := hi
  interval_cases i
  · change (⟨23,true,(164841/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue0 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 75)
  · change (⟨26,true,(21839/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue1 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 69)
  · change (⟨45,true,(68749/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue2 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 40)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 123)
  · change (⟨79,true,(35811/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue4 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 46)
  · change (⟨126,true,(20363/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue5 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 43)
  · change (⟨156,true,(30377/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue6 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 54)
  · change (⟨249,true,(163291/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue7 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 59)
  · change (⟨269,true,(109383/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue8 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 71)
  · change (⟨379,true,(124143/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue9 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 72)
  · change (⟨124,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue10 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 50)
  · change (⟨235,false,(268991/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue11 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 37)
  · change (⟨346,false,(89727/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmpValue12 ▸ (S.area_record (recordsRootpmmpmpmm_sound S (scope_sound (earlier := pathRootpmmpmpmm) (later := pathRootpmmpmpmmp) (by decide +kernel) hp)) 39)

def stepsRootpmmpmpmmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [11,13,9,14,55],⟨59,true,(38647/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,38,7,58],⟨235,true,(36039/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 2 5 7 9)) [49,22,40,29,38,30,69],⟨257,true,(112101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,5,10,27,61],⟨127,true,(62103/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [26,40,30,36,27,39,65],⟨467,true,(93009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,23,17,6,81,58],⟨157,true,(95389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,84,24,81,64],⟨357,true,(24903/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [80,9,13],⟨23,true,(82539/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,82,31],⟨129,true,(155103/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [83,27,30],⟨146,true,(279009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [40,81,49],⟨259,true,(298101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [55,80,13,9,56,32],⟨245,false,(596433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [58,89,79,9,52,64,28],⟨145,false,(597909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,89,79,9,86,34],⟨235,true,(151723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [63,33,25,22,6,58,60],⟨69,false,(824497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,9,false⟩) [63,33,25,22,65,67],⟨169,false,(462677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,33,25,22,28,36,42],⟨469,true,(50341/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,82,88,35,95],⟨467,true,(126089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [91,46,84,27,22,35,37],⟨267,true,(103873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [94,50,31,30,0,10,11],⟨27,true,(21299/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,50,31,30,21,37,89],⟨257,true,(67113/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,4,false⟩) [70,41,35,33,56,59],⟨46,false,(698289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,4,false⟩) [70,41,35,33,64,66],⟨146,false,(277863/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,45,48],⟨679,true,(19663/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [72,43,97,33,36,42,48],⟨469,true,(103039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,2,3,true⟩) [74,49,40,99,71,73],⟨237,false,(78481/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,45,85,1,3,6],⟨17,true,(8837/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [92,9,13],⟨23,true,(337723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [96,27,30],⟨146,true,(312089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [101,27,30],⟨467,false,(184863/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,99,49],⟨259,true,(160113/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,106,70],⟨26,true,(35217/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,109,106,58],⟨235,true,(32631/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [36,9,109,8,58],⟨245,true,(55807/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,112,42,75],⟨249,true,(42091/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,105,110,27,100],⟨127,true,(69709/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,87,17,6,99,58],⟨157,true,(101219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,115,24,99,64],⟨357,true,(131347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [106,48,32,18,12,40,56],⟨379,true,(62511/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [8,49,15,40,9,48,90],⟨79,true,(72077/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [111,9,13],⟨23,true,(69831/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [40,58,118],⟨27,false,(613717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,114,31],⟨129,true,(162709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [58,109,79,9,52,64,28],⟨145,false,(595377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,109,79,9,119,34],⟨235,true,(83729/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,1,2,true⟩) [58,40,118,98,0,65],⟨127,false,(86307/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [58,40,118,98,12,32,42],⟨347,true,(77743/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,114,107,35,103],⟨467,true,(66237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [122,46,115,27,22,35,37],⟨267,true,(103919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [101,126,30,27,66,76],⟨347,false,(187581/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,102,31,30,21,37,109],⟨257,true,(138673/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,117,48],⟨679,true,(19693/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [104,43,127,33,55,120],⟨26,false,(600409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,2,true⟩) [104,43,127,33,63,124],⟨126,false,(324969/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [104,43,127,33,113,42,48],⟨469,true,(104163/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,117,116,1,3,6],⟨17,true,(88411/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [123,9,13],⟨23,true,(176729/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [126,27,30],⟨146,true,(159237/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,129,49],⟨259,true,(324673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,135,70],⟨26,true,(17877/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,137,135,58],⟨235,true,(6837/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [113,9,137,8,58],⟨245,true,(17701/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,140,42,75],⟨249,true,(33799/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,134,138,27,100],⟨127,true,(139787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,121,17,6,129,58],⟨157,true,(103367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,143,24,129,64],⟨357,true,(66549/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [135,48,32,118,12,40,56],⟨379,true,(397/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [139,9,13],⟨23,true,(14277/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,142,31],⟨129,true,(325787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [58,137,79,9,52,64,28],⟨145,false,(148717/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,137,79,9,146,34],⟨235,true,(21531/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,142,136,35,133],⟨467,true,(66921/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [148,46,143,27,22,35,37],⟨267,true,(12991/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,130,31,30,21,37,137],⟨257,true,(139567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,145,48],⟨679,true,(98809/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [104,43,151,33,141,42,48],⟨469,true,(1629/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,145,144,1,3,6],⟨17,true,(17701/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [149,9,13],⟨23,true,(44781/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [150,27,30],⟨146,true,(159921/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,152,49],⟨259,true,(325567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,156,70],⟨26,true,(44897/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,158,156,58],⟨235,true,(173129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [141,9,158,8,58],⟨245,true,(142007/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,161,42,75],⟨249,true,(33823/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,155,159,27,100],⟨127,true,(139921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,147,17,6,152,58],⟨157,true,(20701/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,164,24,152,64],⟨357,true,(16667/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [156,48,32,118,12,40,56],⟨379,true,(31891/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [160,9,13],⟨23,true,(359129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,163,31],⟨129,true,(325921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [58,158,79,9,52,64,28],⟨145,false,(118953/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,158,79,9,167,34],⟨235,true,(86733/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,163,157,35,154],⟨467,true,(134099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [169,46,164,27,22,35,37],⟨267,true,(10393/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,153,31,30,21,37,158],⟨257,true,(69873/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,166,48],⟨679,true,(98899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [104,43,172,33,162,42,48],⟨469,true,(52137/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,166,165,1,3,6],⟨17,true,(177059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [170,9,13],⟨23,true,(179733/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [171,27,30],⟨146,true,(320099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,172,43],⟨237,true,(28993/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,173,49],⟨259,true,(162873/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,177,70],⟨26,true,(44949/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,180,177,58],⟨235,true,(17367/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [162,9,180,8,58],⟨245,true,(142087/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,183,42,75],⟨249,true,(169139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,176,181,27,100],⟨127,true,(27991/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,168,17,6,173,58],⟨157,true,(103539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,186,24,173,64],⟨357,true,(133387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [177,48,32,118,12,40,56],⟨379,true,(127697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [182,9,13],⟨23,true,(35967/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,185,31],⟨129,true,(65191/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,180,79,9,189,34],⟨235,true,(173749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,185,178,35,175],⟨467,true,(33537/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,174,31,30,21,37,180],⟨257,true,(69891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,188,48],⟨679,true,(98921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [104,43,172,33,184,42,48],⟨469,true,(52139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,188,187,1,3,6],⟨17,true,(177071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [191,9,13],⟨23,true,(359749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [192,27,30],⟨146,true,(80037/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,193,49],⟨259,true,(162891/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,197,70],⟨26,true,(44961/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,199,197,58],⟨235,true,(86897/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [184,9,199,8,58],⟨245,true,(56841/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,202,42,75],⟨249,true,(21143/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,196,200,27,100],⟨127,true,(139963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,190,17,6,193,58],⟨157,true,(103547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,205,24,193,64],⟨357,true,(133397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [197,48,32,118,12,40,56],⟨379,true,(7983/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [201,9,13],⟨23,true,(179897/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,204,31],⟨129,true,(325963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,9,true⟩) [56,202,15,9,6,209,28],⟨159,true,(65323/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,199,79,9,208,34],⟨235,true,(173811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,3,4,false⟩) [58,199,79,9,12,32,42],⟨345,true,(117649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,204,198,35,195],⟨467,true,(134157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,194,31,30,21,37,199],⟨257,true,(13979/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,207,48],⟨679,true,(98927/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,207,206,1,3,6],⟨17,true,(88537/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [211,9,13],⟨23,true,(359811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [213,27,30],⟨146,true,(320157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,214,49],⟨259,true,(32579/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,217,70],⟨26,true,(35971/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,219,217,58],⟨235,true,(173821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [203,9,219,8,58],⟨245,true,(284213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,9⟩)) [32,47,222,42,75],⟨249,true,(33829/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,216,220,27,100],⟨127,true,(27993/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 3 4 5 9)) [212,40,47,179,42,214,78],⟨247,true,(149541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [0,49,209,17,6,214,58],⟨157,true,(103549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [19,46,32,226,24,214,64],⟨357,true,(667/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [217,48,32,118,12,40,56],⟨379,true,(63867/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [221,9,13],⟨23,true,(359821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,27,226],⟨145,true,(289549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,0,1,false⟩) [58,219,79,9,51,54],⟨15,false,(16267/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [58,219,79,9,52,64,28],⟨145,false,(29737/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,219,79,9,229,34],⟨235,true,(6953/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [65,40,31,224,218,35,195],⟨467,true,(134159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [232,46,226,27,52,231],⟨17,false,(123043/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [94,215,31,30,21,37,219],⟨257,true,(139791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [70,41,35,33,40,228,48],⟨679,true,(6183/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [233,9,13],⟨23,true,(14393/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [234,27,30],⟨146,true,(320159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [31,30,237],⟨169,true,(4452/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [94,30,237],⟨179,false,(270749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [40,236,49],⟨259,true,(325791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,238,70],⟨26,true,(179857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [34,9,242,238,58],⟨235,true,(173827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,6⟩)) [35,2,239,8,64],⟨46,true,(8629/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [0,237,11,30,6,172,65],⟨67,true,(27613/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [238,48,32,118,12,40,56],⟨379,true,(15967/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [13,1,231],⟨135,true,(15213/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [244,9,13],⟨23,true,(359827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [242,58,9],⟨59,false,(5401/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [118,246,237],⟨69,true,(231993/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [247,227,49],⟨359,true,(44267/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [58,242,79,9,249,34],⟨235,true,(43457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,3,4,false⟩) [58,242,79,9,12,32,42],⟨345,true,(235301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,4,6,true⟩) [58,242,79,9,245,35,195],⟨456,true,(95391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [94,237,31,30,0,243,11],⟨27,true,(347727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,5,false⟩) [70,41,35,33,21,248,230],⟨156,true,(175583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [78,49,247,227,1,3,6],⟨17,true,(7083/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [253,9,13],⟨23,true,(89957/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [33,8,35,259,70],⟨26,true,(89929/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [8,30,35,258,260,27,100],⟨127,true,(69983/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [40,261,31],⟨129,true,(162983/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,5,9,false⟩) [58,40,118,256,79,74],⟨579,false,(10237/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [64,262,68],⟨249,false,(292929/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,4,9,true⟩) [58,242,79,9,62,264],⟨459,false,(137147/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,4,9,true⟩) [70,41,35,33,264,77],⟨469,false,(224437/500000)⟩⟩]

def recordsRootpmmpmpmmp : Array Endpoint := recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 188

private theorem areaRootpmmpmpmmpSlice0 :
    runArea tableRootpmmpmpmmp (seedRecords seedsRootpmmpmpmmp) ((stepsRootpmmpmpmmp.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 20) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice1 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 20) ((stepsRootpmmpmpmmp.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 40) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice2 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 40) ((stepsRootpmmpmpmmp.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 60) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice3 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 60) ((stepsRootpmmpmpmmp.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 80) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice4 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 80) ((stepsRootpmmpmpmmp.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 100) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice5 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 100) ((stepsRootpmmpmpmmp.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 120) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice6 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 120) ((stepsRootpmmpmpmmp.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 140) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice7 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 140) ((stepsRootpmmpmpmmp.drop 140).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 160) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice8 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 160) ((stepsRootpmmpmpmmp.drop 160).take 20) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 180) := by decide +kernel

private theorem areaRootpmmpmpmmpSlice9 :
    runArea tableRootpmmpmpmmp (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 180) ((stepsRootpmmpmpmmp.drop 180).take 8) =
      some (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 188) := by decide +kernel

theorem recordsRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : RecordsHold A recordsRootpmmpmpmmp := by
  have hsigns := signsRootpmmpmpmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmmp_sound S hp) (ancestorsRootpmmpmpmmp_sound S hp) seedsRootpmmpmpmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 20) :=
    S.run_area hsigns hbase areaRootpmmpmpmmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 40) :=
    S.run_area hsigns h0 areaRootpmmpmpmmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 60) :=
    S.run_area hsigns h1 areaRootpmmpmpmmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 80) :=
    S.run_area hsigns h2 areaRootpmmpmpmmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 100) :=
    S.run_area hsigns h3 areaRootpmmpmpmmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 120) :=
    S.run_area hsigns h4 areaRootpmmpmpmmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 140) :=
    S.run_area hsigns h5 areaRootpmmpmpmmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 160) :=
    S.run_area hsigns h6 areaRootpmmpmpmmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 180) :=
    S.run_area hsigns h7 areaRootpmmpmpmmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmpmmp stepsRootpmmpmpmmp 188) :=
    S.run_area hsigns h8 areaRootpmmpmpmmpSlice9
  exact h9

def factorsRootpmmpmpmmp : List PhysicalFactor := [
   ⟨.quadArea (7,0,2,6) false (.original (.scalar 120)) [5] 256 246 172 260,[((-934632097/50000000000),[]),((451657/1000000),[1,7]),((-451657/1000000),[1,9]),((613717/1000000),[6,9]),((-613717/1000000),[7,8])]⟩,
   ⟨.quadArea (6,4,1,5) false (.original (.scalar 101)) [7] 239 255 257 230,[((-50839882067/1000000000000),[]),((-247871/500000),[0,4]),((247871/500000),[0,6]),((3749/62500),[3,5]),((-3749/62500),[3,7]),((-3749/62500),[4]),((277863/500000),[4,7]),((-277863/500000),[5,6]),((3749/62500),[6])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,55,253,13,9,0,259,0⟩,[((-93/1000),[1,2]),((723981458641/1000000000000),[2,4]),((-723981458641/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,0,2,true⟩,58,40,118,256,0,0,58⟩,[((22632317729/100000000000),[]),((-850871/1000000),[1,9]),((347727/1000000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,1,6,false⟩,58,40,118,256,53,132,240⟩,[((3880514565496611/20000000000000000),[]),((-72077/500000),[0,1]),((-26599/100000),[0,6]),((850871/1000000),[0,8]),((-347727/1000000),[0,12]),((72077/500000),[1,7]),((850871/1000000),[6,9]),((-347727/1000000),[6,13]),((-850871/1000000),[7,8]),((347727/1000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,1,7,true⟩,58,40,118,256,258,261,241⟩,[((7201652651/100000000000),[]),((72077/500000),[0,1]),((-584881/1000000),[0,8]),((347727/1000000),[0,12]),((-72077/500000),[1,9]),((347727/1000000),[8,13]),((-347727/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,4,false⟩,58,40,118,256,8,0,223⟩,[((12817/31250),[1]),((-850871/1000000),[1,9]),((347727/1000000),[1,13]),((850871/1000000),[3,9]),((-347727/1000000),[3,13]),((-850871/1000000),[8]),((347727/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,9,false⟩,58,40,118,256,11,0,0⟩,[((-850871/1000000),[1,9]),((757871/1000000),[1,13]),((-850871/1000000),[8,13]),((850871/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,4,9,false⟩,58,40,118,256,16,223,0⟩,[((-72077/500000),[1]),((72077/500000),[1,13]),((-850871/1000000),[3,9]),((613717/1000000),[3,13]),((850871/1000000),[8]),((-850871/1000000),[8,13]),((850871/1000000),[9,12]),((-613717/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,4,5,true⟩,232,46,27,226,230,0,0⟩,[((-93/1000),[0,3]),((93/1000),[0,4]),((-25087/50000),[3,5]),((29737/50000),[3,9]),((25087/50000),[4]),((-29737/50000),[4,9]),((29737/50000),[5,8]),((-29737/50000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,0,2,false⟩,101,234,27,30,0,260,8⟩,[((-21184304743/500000000000),[]),((-134159/1000000),[0,1]),((-93/1000),[1]),((-93/1000),[1,7]),((277863/500000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,4,false⟩,101,234,27,30,0,101,0⟩,[((65455353321/500000000000),[]),((-231363/500000),[0,3]),((-93/1000),[0,6]),((277863/500000),[0,8]),((-93/1000),[3,7]),((277863/500000),[3,9]),((93/1000),[6]),((-277863/500000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,3,6,true⟩,94,237,31,30,25,0,44⟩,[((-6183/62500),[0]),((6183/62500),[0,6]),((270749/1000000),[2,6]),((-462677/1000000),[2,8]),((93/1000),[2,12]),((-462677/1000000),[6,9]),((93/1000),[6,13]),((-270749/1000000),[7]),((462677/1000000),[7,8]),((-93/1000),[7,12]),((462677/1000000),[9]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,4),6,0,2,false⟩,70,41,35,33,0,259,8⟩,[((-93/1000),[1]),((-93/1000),[1,2]),((27245377969/50000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(2,3,4),6,4,9,false⟩,70,41,35,33,223,42,0⟩,[((-93/1000),[]),((-93/1000),[1]),((93/1000),[1,13]),((93/1000),[2,3]),((-93/1000),[2,12]),((-27245377969/50000000000),[3,7]),((17945377969/50000000000),[3,13]),((27245377969/50000000000),[6]),((-27245377969/50000000000),[6,13]),((27245377969/50000000000),[7,12]),((-17945377969/50000000000),[12]),((93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,4,9,false⟩,104,43,172,33,223,42,48⟩,[((-67678187/500000000),[]),((-93/1000),[1]),((93/1000),[1,13]),((10393/100000),[2,3]),((-10393/100000),[2,12]),((-78481/125000),[3,7]),((93/1000),[3,9]),((168959/500000),[3,13]),((78481/125000),[6]),((-78481/125000),[6,13]),((78481/125000),[7,12]),((-93/1000),[8]),((93/1000),[8,13]),((-93/1000),[9,12]),((-168959/500000),[12]),((10393/100000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,0,2,true⟩,74,49,236,40,0,58,57⟩,[((102187502301258171/500000000000000000),[]),((93/1000),[1,5]),((-282993026301/500000000000),[1,9]),((139791/1000000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,0,5,true⟩,74,49,236,40,9,250,0⟩,[((648646739551701/6250000000000000),[]),((-93/1000),[1,5]),((-282993026301/500000000000),[4,9]),((139791/1000000),[4,13]),((282993026301/500000000000),[5,8]),((-139791/1000000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,0,9,true⟩,74,49,236,40,11,0,79⟩,[((-93/1000),[1,13]),((-93/1000),[4,13]),((93/1000),[5,12]),((282993026301/500000000000),[8,13]),((-282993026301/500000000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,1,2,true⟩,74,49,236,40,0,65,21⟩,[((16561953646810943103/125000000000000000000),[]),((166597526301/500000000000),[0,1]),((93/1000),[0,4]),((-282993026301/500000000000),[0,8]),((139791/1000000),[0,12]),((93/1000),[1,5]),((-282993026301/500000000000),[1,9]),((139791/1000000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,1,9,true⟩,74,49,236,40,262,0,210⟩,[((93/1000),[0,1]),((93/1000),[0,4]),((-282993026301/500000000000),[0,8]),((189993026301/500000000000),[0,12]),((-93/1000),[1,13]),((-93/1000),[4,13]),((93/1000),[5,12]),((282993026301/500000000000),[8,13]),((-282993026301/500000000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,3,4,false⟩,74,49,236,40,32,42,254⟩,[((108928456355007/500000000000000),[]),((93/1000),[1]),((-93/1000),[1,2]),((-120097526301/500000000000),[2,3]),((-93/1000),[2,4]),((282993026301/500000000000),[2,8]),((-139791/1000000),[2,12]),((-93/1000),[3,5]),((282993026301/500000000000),[3,9]),((-139791/1000000),[3,13]),((93/1000),[4]),((93/1000),[5]),((-282993026301/500000000000),[8]),((-282993026301/500000000000),[9]),((139791/1000000),[12]),((139791/1000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,4,9,false⟩,74,49,236,40,223,0,47⟩,[((-93/1000),[1]),((93/1000),[1,13]),((93/1000),[3,5]),((-282993026301/500000000000),[3,9]),((189993026301/500000000000),[3,13]),((-93/1000),[4]),((93/1000),[4,13]),((-93/1000),[5,12]),((282993026301/500000000000),[8]),((-282993026301/500000000000),[8,13]),((282993026301/500000000000),[9,12]),((-189993026301/500000000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,5),7,0,1,true⟩,78,49,227,247,1,6,3⟩,[((-39065185361661/1000000000000000),[]),((-93/1000),[0]),((-15967/125000),[0,4]),((774191756577/1000000000000),[0,8]),((-667/5000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,5),7,0,5,false⟩,78,49,227,247,13,79,0⟩,[((-93/1000),[2,4]),((774191756577/1000000000000),[4,9]),((-667/5000),[4,13]),((93/1000),[5]),((-774191756577/1000000000000),[5,8]),((667/5000),[5,12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,6) true 33,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,6) false 35,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,7,9) false 40,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 242,[((-325791/1000000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,4,9) true 42,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,5,7) false 46,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 47,[((-279/1000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,9) true 28,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 239,[((-320159/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,7) true 30,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 240,[((-4452/15625),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 256,[((-347727/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 9,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 260,[((-89929/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 13,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) true 49,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,5,2,6,4) true true (.original (.scalar 108)),[((326637/500000),[3,5]),((-326637/500000),[3,9]),((-326637/500000),[4]),((1023/1000),[4,7]),((-184863/500000),[4,9]),((-1023/1000),[5,6]),((184863/500000),[5,8]),((1023/1000),[6,9]),((-1023/1000),[7,8]),((326637/500000),[8])]⟩,
   ⟨.pentagon (4,9,1,6,3) true true (.original (.scalar 76)),[((-166023/250000),[]),((166023/250000),[2,3]),((-166023/250000),[2,12]),((-1023/1000),[3,7]),((89727/250000),[3,13]),((1023/1000),[6]),((-1023/1000),[6,13]),((1023/1000),[7,12]),((-89727/250000),[12]),((166023/250000),[13])]⟩,
   ⟨.pentagon (2,6,4,9,0) true false (.original (.scalar 131)),[((-422591/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.pentagon (4,1,0,5,3) true false (.original (.scalar 66)),[((-109876485557/200000000000),[]),((1023/1000),[0]),((-1023/1000),[0,4]),((109876485557/200000000000),[2,3]),((94723514443/200000000000),[2,4]),((-109876485557/200000000000),[3,5]),((109876485557/200000000000),[4]),((-94723514443/200000000000),[5])]⟩,
   ⟨.pentagon (9,1,0,5,7) true false (.original (.scalar 241)),[((-1023/1000),[0,4]),((1023/1000),[0,8]),((270749/1000000),[4,9]),((752251/1000000),[4,13]),((-270749/1000000),[5,8]),((-752251/1000000),[5,12]),((-752251/1000000),[8,13]),((752251/1000000),[9,12])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 64)) [7] (.standard 0),[((-227/1250),[0,1]),((-2697/5000),[0,3]),((721/1000),[0,12]),((227/1250),[1,13]),((2697/5000),[3,13]),((-2697/5000),[12])]⟩,
   ⟨.quadSupport (3,4,1,6) true (.original (.scalar 76)) [7] (.opposite [] [7] (149/20)),[((-166971/500000),[]),((166971/500000),[0]),((89727/250000),[0,3]),((-13857/20000),[0,6]),((166971/500000),[2,3]),((-13857/20000),[3,7]),((13857/20000),[6])]⟩,
   ⟨.quadSupport (3,4,7,2) false (.original (.scalar 128)) [6] (.opposite [6] [] (149/20)),[((-39711/125000),[]),((39711/125000),[1]),((187581/500000),[1,2]),((-13857/20000),[1,9]),((39711/125000),[2,3]),((-13857/20000),[2,8]),((13857/20000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,6,4,1) [7] true (.opposite [] [7] (149/20)),(0,1,6),(0,4,6),(0,1,4),false,false,false,(13857/20000),53,245⟩,[((-1258880416018281/5000000000000000),[]),((13857/20000),[0,3]),((-34769/100000),[0,6]),((-145889490789/200000000000),[3,7]),((145889490789/200000000000),[6])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,9,1,0) [7] true (.standard 0),(0,6,9),(1,6,9),(0,1,6),true,true,false,(2697/5000),251,94⟩,[((-107337825261/500000000000),[]),((37707/500000),[0,6]),((231993/500000),[0,12]),((387263/1000000),[6,13]),((-387263/1000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,0,6,9) [7] true (.opposite [7] [7] 12),(0,1,9),(0,1,6),(1,6,9),false,false,true,(279/250),54,4⟩,[((-17787147604374382703/125000000000000000000),[]),((-758915818301/1000000000000),[0,6]),((49812197/125000000),[0,12]),((279/250),[6,13]),((-279/250),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,6,4,9) [7] true (.standard 0),(0,6,9),(0,4,6),(0,4,9),true,false,true,(2697/5000),93,245⟩,[((-7114584613/25000000000),[]),((-824497/1000000),[3,7]),((2697/5000),[3,13]),((824497/1000000),[6]),((-607/3125),[6,13]),((607/3125),[7,12]),((-2697/5000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,0,6,4) [7] true (.standard 0),(0,4,9),(0,6,9),(4,6,9),true,true,false,(2697/5000),62,251⟩,[((-72336113379/250000000000),[]),((-2697/5000),[3,7]),((231993/500000),[3,13]),((2697/5000),[6]),((42103/500000),[6,13]),((-42103/500000),[7,12]),((-231993/500000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,1,5) [6] true (.standard 0),(2,3,5),(1,2,3),(1,2,5),true,true,false,(2697/5000),71,19⟩,[((-134334979536555817/500000000000000000),[]),((268991/500000),[0]),((709/500000),[0,1]),((-2697/5000),[0,4]),((497985249687/1000000000000),[1,2]),((-499403249687/1000000000000),[1,5]),((39996750313/1000000000000),[2,4]),((-39996750313/1000000000000),[5])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,9,7) [6] true (.standard 0),(2,3,7),(2,3,9),(2,7,9),true,true,false,(2697/5000),104,34⟩,[((-12943881456952797/62500000000000000),[]),((209154129037/500000000000),[1,2]),((-164930129037/500000000000),[1,9]),((-1382/15625),[1,13]),((104769870963/500000000000),[2,8]),((-78481/125000),[2,12]),((-2697/5000),[8,13]),((-104769870963/500000000000),[9]),((2697/5000),[9,12]),((78481/125000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,5,2,4) [7] true (.standard 0),(4,5,9),(2,5,9),(2,4,9),false,false,true,(2697/5000),265,242⟩,[((-44681258277/250000000000),[]),((2697/5000),[1]),((-137147/250000),[1,5]),((2297/250000),[1,13]),((213609/1000000),[3,5]),((325791/1000000),[3,13]),((-213609/1000000),[4]),((-334979/1000000),[4,13]),((334979/1000000),[5,12]),((-325791/1000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,1) true,(0,1,2),(0,1,7),(0,2,7),false,false,true,(1023/1000),0,235⟩,[((-14815484587/62500000000),[]),((-132707/250000),[0,1]),((120409/250000),[0,8]),((1023/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (9,1,0,5,3) true,(1,3,9),(3,5,9),(1,5,9),true,false,true,(1023/1000),67,252⟩,[((-17794429151842969/125000000000000000),[]),((10451/15625),[0]),((-1023/1000),[0,4]),((44267/125000),[0,12]),((401979559307/1000000000000),[2,4]),((266884440693/1000000000000),[2,12]),((621020440693/1000000000000),[4,13]),((-401979559307/1000000000000),[5]),((-621020440693/1000000000000),[5,12]),((-266884440693/1000000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,1,0,5) true,(4,5,9),(0,4,5),(0,4,9),false,false,true,(1023/1000),265,15⟩,[((-9428719103/125000000000),[]),((168457/500000),[3,5]),((68749/500000),[3,13]),((-168457/500000),[4]),((442751/500000),[4,13]),((-442751/500000),[5,12]),((-68749/500000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,1,0,6) true,(4,6,9),(0,4,6),(0,4,9),false,false,true,(1023/1000),266,245⟩,[((-1936666873/12500000000),[]),((114483/500000),[3,7]),((8629/25000),[3,13]),((-114483/500000),[6]),((8473/12500),[6,13]),((-8473/12500),[7,12]),((-8629/25000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (7,9,1,0,5) true,(5,7,9),(0,5,7),(0,7,9),true,true,true,(1023/1000),263,17⟩,[((-952041/40000000),[]),((-26963/40000),[4,9]),((93/100),[4,13]),((26963/40000),[5,8]),((-93/100),[5,12]),((93/1000),[8,13]),((-93/1000),[9,12])]⟩]

def polynomialsRootpmmpmpmmp : List Polynomial := factorsRootpmmpmpmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : ∀ p ∈ polynomialsRootpmmpmpmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmmp_sound S hp) (signsRootpmmpmpmmp_sound S hp) (recordsRootpmmpmpmmp_sound S hp)
  decide +kernel

def midRootpmmpmpmmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(262371/500000)),((109299/1000000),(22093/62500)),((143551/250000),(171459/200000)),((205333/1000000),(757871/1000000)),((234771/1000000),(593641/1000000)),((327899/1000000),(850871/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

def boxRootpmmpmpmmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(477951/1000000)),((109299/1000000),(12547/40000)),((153573/250000),(171459/200000)),((250083/1000000),(6151/10000)),((60929/250000),(34799/62500)),((233171/500000),(791943/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)]

def cutsRootpmmpmpmmp : List Cut := [
   ⟨39,7,true,(211381/1000000)⟩,
   ⟨36,7,false,(640159/1000000)⟩,
   ⟨34,7,false,(6151/10000)⟩,
   ⟨37,9,true,(408671/1000000)⟩,
   ⟨28,8,false,(145413/250000)⟩,
   ⟨27,6,true,(153573/250000)⟩,
   ⟨29,4,false,(477951/1000000)⟩,
   ⟨61,9,true,(102271/250000)⟩,
   ⟨2,5,false,(330821/1000000)⟩,
   ⟨3,9,false,(791943/1000000)⟩,
   ⟨6,8,false,(581603/1000000)⟩,
   ⟨7,8,false,(290737/500000)⟩,
   ⟨9,8,false,(572443/1000000)⟩,
   ⟨10,9,true,(91973/200000)⟩,
   ⟨13,7,true,(250083/1000000)⟩,
   ⟨23,8,true,(237489/1000000)⟩,
   ⟨28,8,false,(559577/1000000)⟩,
   ⟨40,5,false,(12547/40000)⟩,
   ⟨41,8,true,(60929/250000)⟩,
   ⟨10,9,true,(233171/500000)⟩,
   ⟨28,8,false,(34799/62500)⟩]

theorem midRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : midRootpmmpmpmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : boxRootpmmpmpmmp.Holds x := by
  have hb := midRootpmmpmpmmp_sound S hp
  have hf := factorsRootpmmpmpmmp_sound S hp
  have b0 : Box.Holds [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((465297/1000000),(850871/1000000)),((20661/50000),(146581/200000)),((47551/200000),(477951/1000000)),((109299/1000000),(12547/40000)),((153573/250000),(171459/200000)),((250083/1000000),(6151/10000)),((60929/250000),(34799/62500)),((233171/500000),(791943/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(419669/1000000)),((21663/25000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmmp.drop 0).take 21) (by decide +kernel)
  exact b0

def combinationRootpmmpmpmmp : Combination := ⟨[.coordinate 1 false,.physical 43,.coordinate 0 true,.coordinate 12 false,.coordinate 1 true,.coordinate 2 false,.coordinate 7 false,.coordinate 8 false,.coordinate 13 false,.coordinate 8 true,.coordinate 9 true,.coordinate 3 false,.coordinate 12 true,.physical 44,.physical 42,.coordinate 9 false,.coordinate 3 true,.coordinate 5 true,.coordinate 7 true,.coordinate 0 false,.coordinate 2 true,.coordinate 4 true,.coordinate 13 true,.coordinate 4 false,.coordinate 5 false,.coordinate 6 true,.coordinate 6 false,.physical 30,.physical 33,.physical 38,.physical 32,.physical 26,.physical 28,.physical 40,.physical 41,.physical 27,.physical 31,.physical 35,.physical 53,.physical 54,.physical 55,.physical 0,.physical 56,.physical 57,.physical 58,.physical 50,.physical 51,.physical 1,.physical 52,.physical 59,.physical 60,.physical 62,.physical 63,.physical 64,.physical 65,.physical 25,.physical 4,.physical 5,.physical 8,.physical 11,.physical 12,.physical 14,.physical 15,.physical 16,.physical 17,.physical 18,.physical 19,.physical 20,.physical 21,.physical 22,.physical 24,.physical 48,.physical 49,.physical 47,.physical 46,.physical 45],
   [(10,[0,1]),
    (16,[2,2,3]),
    (1,[2,4,5]),
    (48,[2,4,6]),
    (17,[2,4,7]),
    (35,[2,3,4]),
    (13,[2,4,8]),
    (6,[2,8,9]),
    (37,[2,10,11]),
    (3,[2,12,13]),
    (13,[0,1,2]),
    (16,[2,3,7]),
    (1,[2,7,13]),
    (5,[2,7,14]),
    (2,[2,3,14]),
    (28,[4,4,6]),
    (7,[4,4,15]),
    (1,[4,4,8]),
    (5,[4,8,16]),
    (25,[4,15,17]),
    (19,[4,18,19]),
    (1,[4,5,18]),
    (9,[4,10,11]),
    (7,[4,10,13]),
    (12,[4,12,13]),
    (6,[4,8,13]),
    (1,[0,1,20]),
    (9,[15,16,18]),
    (35,[9,13,21]),
    (18,[13,21,22]),
    (5,[5,19,21]),
    (59,[15,19,21]),
    (2,[13,19,21]),
    (39,[0,15,21]),
    (4,[0,13,21]),
    (17,[11,13,21]),
    (6,[13,21,23]),
    (4,[13,21,24]),
    (7,[3,13,21]),
    (59,[9,17,19]),
    (8,[8,9,17]),
    (26,[0,3,17]),
    (41,[3,15,17]),
    (2,[1,3,17]),
    (1,[1,22,25]),
    (16,[8,19,25]),
    (15,[11,13,25]),
    (16,[7,8,25]),
    (16,[3,13,25]),
    (2,[8,14,25]),
    (5,[13,14,25]),
    (1,[0,8,18]),
    (48,[13,14,18]),
    (12,[5,9,26]),
    (5,[10,11,26]),
    (7,[10,13,26]),
    (11,[5,12,26]),
    (1,[6,12,13]),
    (2,[12,13,14]),
    (78,[1,22,23]),
    (1,[1,11,19]),
    (1,[8,19,23]),
    (21,[1,7,19]),
    (1,[0,5,15]),
    (1,[0,8,11]),
    (55,[0,8,23]),
    (18,[0,1,15]),
    (37,[0,3,13]),
    (5,[0,13,14]),
    (7,[6,11,11]),
    (24,[6,7,11]),
    (8,[3,6,11]),
    (4,[1,8,11]),
    (33,[7,8,24]),
    (2,[3,13,24]),
    (8,[1,8,26]),
    (20,[3,6,7]),
    (7,[1,6,7]),
    (9,[7,13,14]),
    (1,[8,14,15]),
    (1,[6,27]),
    (25,[28]),
    (21,[20,28]),
    (79,[22,28]),
    (17,[23,28]),
    (8,[24,28]),
    (11,[29]),
    (2,[19,29]),
    (16,[0,29]),
    (50,[23,29]),
    (6,[24,29]),
    (16,[15,29]),
    (61,[3,29]),
    (17,[2,30]),
    (27,[4,30]),
    (38,[31]),
    (15,[16,31]),
    (12,[9,31]),
    (8,[10,31]),
    (27,[12,31]),
    (1,[19,31]),
    (68,[32]),
    (16,[25,32]),
    (19,[22,32]),
    (41,[24,32]),
    (34,[6,32]),
    (13,[33]),
    (3,[12,33]),
    (40,[22,33]),
    (7,[19,33]),
    (26,[23,33]),
    (4,[24,33]),
    (4,[7,33]),
    (81,[34]),
    (4,[22,34]),
    (7,[35]),
    (13,[2,35]),
    (32,[4,35]),
    (48,[20,35]),
    (10,[16,35]),
    (27,[9,35]),
    (9,[12,35]),
    (48,[22,35]),
    (43,[15,35]),
    (37,[2,36]),
    (23,[4,36]),
    (47,[37]),
    (18,[4,37]),
    (1,[20,37]),
    (42,[22,37]),
    (16,[3,37]),
    (14,[14,37]),
    (24,[8,38]),
    (25,[8,39]),
    (10,[1,40]),
    (40,[8,41]),
    (11,[1,41]),
    (6,[8,42]),
    (29,[1,43]),
    (13,[8,44]),
    (100,[8,45]),
    (13,[1,46]),
    (3,[8,47]),
    (8,[1,48]),
    (14,[1,49]),
    (61,[8,50]),
    (2,[8,51]),
    (2,[13,52]),
    (5,[1,53]),
    (1,[13,54]),
    (5,[13,55]),
    (16,[8,56]),
    (22,[1,57]),
    (1,[17,58]),
    (2,[8,59]),
    (18,[14,60]),
    (6,[8,61]),
    (9,[17,62]),
    (68,[21,63]),
    (41,[1,64]),
    (7,[21,65]),
    (13,[1,66]),
    (63,[21,67]),
    (69,[21,68]),
    (25,[0,68]),
    (69,[21,69]),
    (61,[18,69]),
    (1,[13,70]),
    (37,[8,71]),
    (20,[8,72]),
    (4,[1,73]),
    (14,[1,74]),
    (4,[8,75])]⟩

theorem terminalRootpmmpmpmmp_checked : combinationRootpmmpmpmmp.check polynomialsRootpmmpmpmmp boxRootpmmpmpmmp = true := by decide +kernel

theorem caseRootpmmpmpmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmp) : False :=
  Combination.false_of_check (boxRootpmmpmpmmp_sound S hp) (factorsRootpmmpmpmmp_sound S hp) terminalRootpmmpmpmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
