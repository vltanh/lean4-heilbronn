module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpmmm

/-! Exact signed and affine deductions for rootpmmpmpmmmm. -/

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

def pathRootpmmpmpmmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) false,Bracket.fact (1,6,7) false,Bracket.fact (0,3,6) false]

def inputRootpmmpmpmmmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)]

theorem inputRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : inputRootpmmpmpmmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))) (boxRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmmmm : List SignStep := [
   .box (0,3,7) true (45815913781/500000000000),
   .box (0,4,5) false (3714678683/200000000000),
   .box (0,4,6) false (-9729710949/200000000000),
   .box (0,5,9) true (-73326618657/1000000000000),
   .box (0,6,9) true (-235924250649/1000000000000),
   .box (0,7,8) false (-3612408521/200000000000),
   .box (0,7,9) true (10068989061/200000000000),
   .box (1,3,5) false (-481665817/1562500000),
   .box (1,3,7) false (1859633403/31250000000),
   .box (1,4,5) false (-228584747877/1000000000000),
   .box (1,5,6) true (-1490120893/250000000000),
   .box (1,5,8) true (14169960341/1000000000000),
   .box (2,3,5) true (-1774422739/12500000000),
   .box (2,4,5) true (-89253374123/1000000000000),
   .box (2,4,7) true (7783568711/200000000000),
   .box (2,5,6) false (-1476359301/100000000000),
   .box (2,5,7) false (86694250779/1000000000000),
   .box (2,5,9) false (54015218643/1000000000000),
   .box (2,6,7) true (8756624991/100000000000),
   .box (3,5,9) false (-286648024391/1000000000000),
   .box (3,6,9) false (84007884299/1000000000000),
   .box (3,7,9) false (-26155128651/1000000000000),
   .box (4,5,6) true (3953884639/62500000000),
   .box (4,5,8) true (-20954633333/125000000000),
   .box (4,6,7) false (18713352379/500000000000),
   .box (4,7,8) true (-15251215769/1000000000000),
   .box (5,6,9) true (-12607317067/500000000000),
   .box (5,7,8) false (13101185967/250000000000),
   .box (5,8,9) true (-13541566251/200000000000),
   .extreme 8 3 true ⟨(0,5,7),[],3,Bracket.fact (5,7,3) false⟩,
   .extreme 8 3 true ⟨(0,6,7),[],3,Bracket.fact (6,7,3) false⟩,
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,6,7),[],9,Bracket.fact (6,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .plucker ⟨5,1,4,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootpmmpmpmmmm : List SFact := conclusions (initial ++ pathRootpmmpmpmmmm) traceRootpmmpmpmmmm

theorem signsRootpmmpmpmmmm_checked :
    replaySigns inputRootpmmpmpmmmm (initial ++ pathRootpmmpmpmmmm) traceRootpmmpmpmmmm = some tableRootpmmpmpmmmm := by decide +kernel

theorem signsRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : AllHold (SFact.Holds V) tableRootpmmpmpmmmm :=
  S.stage_signs hp (inputRootpmmpmpmmmm_sound S hp) signsRootpmmpmpmmmm_checked

def seedsRootpmmpmpmmmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(157073367/500000000)),
   (.ancestor ⟨17,true,(181867/1000000)⟩ 0,(181867/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(75278477949/200000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.floor (0,3,9) true,(543698691729/1000000000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨79,true,(74873/500000)⟩ 1,(74873/500000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(488651643731/1000000000000)),
   (.ancestor ⟨126,true,(313111/1000000)⟩ 2,(313111/1000000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(149129/1000000)),
   (.ancestor ⟨139,true,(18403/125000)⟩ 3,(18403/125000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(10595320103/25000000000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.ancestor ⟨267,true,(127111/1000000)⟩ 4,(127111/1000000)),
   (.ancestor ⟨269,true,(16817/100000)⟩ 5,(16817/100000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.ancestor ⟨357,true,(146191/1000000)⟩ 6,(146191/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨459,true,(314867/1000000)⟩ 7,(314867/1000000)),
   (.ancestor ⟨479,true,(128867/1000000)⟩ 8,(128867/1000000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(723981458641/1000000000000)),
   (.cap (0,1,4) false .box,(124721522051/200000000000)),
   (.cap (0,1,9) false .box,(322821308271/1000000000000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (0,3,8) false .box,(185393/250000)),
   (.cap (0,3,9) true .box,(14557913863/15625000000)),
   (.cap (1,2,3) true .box,(850871/1000000)),
   (.ancestor ⟨124,false,(721/1000)⟩ 9,(721/1000)),
   (.ancestor ⟨134,false,(153/500)⟩ 10,(153/500)),
   (.cap (1,3,5) false .box,(185393/250000)),
   (.ancestor ⟨235,false,(268991/500000)⟩ 11,(268991/500000)),
   (.cap (2,5,9) false .box,(56158480047/100000000000)),
   (.cap (3,5,9) false .box,(774191756577/1000000000000))]

def ancestorsRootpmmpmpmmmm : Array Endpoint := #[
   ⟨17,true,(181867/1000000)⟩,
   ⟨79,true,(74873/500000)⟩,
   ⟨126,true,(313111/1000000)⟩,
   ⟨139,true,(18403/125000)⟩,
   ⟨267,true,(127111/1000000)⟩,
   ⟨269,true,(16817/100000)⟩,
   ⟨357,true,(146191/1000000)⟩,
   ⟨459,true,(314867/1000000)⟩,
   ⟨479,true,(128867/1000000)⟩,
   ⟨124,false,(721/1000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨235,false,(268991/500000)⟩]

theorem seedsRootpmmpmpmmmm_checked :
    (seedsRootpmmpmpmmmm.all (fun (b,v) => b.check inputRootpmmpmpmmmm tableRootpmmpmpmmmm ancestorsRootpmmpmpmmmm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue0 :
    recordAt recordsRootpmmpmpmmm 152 = (⟨17,true,(181867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue1 :
    recordAt recordsRootpmmpmpmmm 133 = (⟨79,true,(74873/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue2 :
    recordAt recordsRootpmmpmpmmm 141 = (⟨126,true,(313111/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue3 :
    recordAt recordsRootpmmpmpmmm 58 = (⟨139,true,(18403/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue4 :
    recordAt recordsRootpmmpmpmmm 138 = (⟨267,true,(127111/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue5 :
    recordAt recordsRootpmmpmpmmm 145 = (⟨269,true,(16817/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue6 :
    recordAt recordsRootpmmpmpmmm 110 = (⟨357,true,(146191/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue7 :
    recordAt recordsRootpmmpmpmmm 153 = (⟨459,true,(314867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue8 :
    recordAt recordsRootpmmpmpmmm 150 = (⟨479,true,(128867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue9 :
    recordAt recordsRootpmmpmpmmm 50 = (⟨124,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue10 :
    recordAt recordsRootpmmpmpmmm 64 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmmValue11 :
    recordAt recordsRootpmmpmpmmm 53 = (⟨235,false,(268991/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : RecordsHold A ancestorsRootpmmpmpmmmm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨17,true,(181867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue0 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 152)
  · change (⟨79,true,(74873/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue1 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 133)
  · change (⟨126,true,(313111/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue2 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 141)
  · change (⟨139,true,(18403/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue3 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 58)
  · change (⟨267,true,(127111/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue4 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 138)
  · change (⟨269,true,(16817/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue5 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 145)
  · change (⟨357,true,(146191/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue6 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 110)
  · change (⟨459,true,(314867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue7 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 153)
  · change (⟨479,true,(128867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue8 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 150)
  · change (⟨124,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue9 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 50)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue10 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 64)
  · change (⟨235,false,(268991/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmmValue11 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp)) 53)

def stepsRootpmmpmpmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [44,26,11],⟨26,false,(268991/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [26,31,36],⟨237,true,(313111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [8,10,6,13,44],⟨59,true,(15899/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,0,18,5,50],⟨26,true,(154013/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [28,6,30,5,47],⟨235,true,(68471/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,30,12,49],⟨257,true,(26601/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,24,26,3,11,19,57],⟨137,true,(83743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 9)) [1,40,22,14,4,35,49],⟨157,true,(308/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 2 3 4)) [5,37,25,14,9,62,45],⟨357,true,(153417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,39,25,15,9,33,45],⟨379,true,(195349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,66,54],⟨79,true,(21227/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [27,5,46],⟨38,true,(367/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,62,40],⟨259,true,(73101/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [5],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [44,61,10,6,70,1],⟨15,true,(178297/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,2,true⟩) [44,26,11,60,70,50],⟨126,false,(543123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [44,26,11,60,2,17,21],⟨146,true,(10697/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [47,69,59,6,42,51,23],⟨145,false,(598561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,69,59,6,5,28],⟨235,true,(284817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,69,59,6,60,32],⟨256,true,(62117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [50,58,63,19,70,1],⟨17,true,(212461/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [72,31,24,19,41,57],⟨27,false,(142041/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,1,4,true⟩) [72,31,24,19,17,73],⟨147,true,(60153/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,65,64,63,23,34,38],⟨479,true,(143109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [74,37,64,79,16,25,75],⟨237,true,(43081/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [74,37,64,79,18,29,76],⟨267,true,(133477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [82,19,24],⟨126,true,(319477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [80,37,40],⟨459,true,(329109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,83,5,50],⟨26,true,(33643/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [81,70,19,5,50],⟨27,true,(2231/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [50,47,20,5,70],⟨239,false,(764201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,69,12,49],⟨257,true,(53871/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,24,26,77,11,19,57],⟨137,true,(6911/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 4 9)) [34,83,23,26,22,29,52],⟨269,true,(34021/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [70,40,20,14,4,88,47],⟨157,true,(29531/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [16,37,25,91,21,88,51],⟨357,true,(157511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,80,25,67,9,33,45],⟨379,true,(106773/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,93,54],⟨79,true,(86481/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [17,45,70],⟨14,true,(16589/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [20,47,70],⟨19,true,(122129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [47,70,43],⟨129,false,(479693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,9))) [87,5,47],⟨39,false,(57567/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,88,40],⟨259,true,(146871/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [44,75,10,6,96,20,22],⟨159,true,(145503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [44,26,11,85,95,17,21],⟨146,true,(43241/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [47,99,59,6,42,51,23],⟨145,false,(74801/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,99,59,6,5,28],⟨235,true,(71477/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,99,59,6,85,90],⟨256,true,(8421/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,94,86,9,25,34],⟨347,true,(20223/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,1,4,true⟩) [72,82,24,19,17,101],⟨147,true,(120693/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,92,91,89,23,34,84],⟨479,true,(148009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [102,37,91,106,16,25,103],⟨237,true,(344889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [102,37,91,106,83,29,104],⟨267,true,(27323/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [55,40,33,88,70,71,96],⟨17,true,(226133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [109,19,24],⟨126,true,(64523/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [107,37,40],⟨459,true,(334009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,111,5,50],⟨26,true,(33899/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [108,70,19,5,50],⟨27,true,(357157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,99,12,98],⟨257,true,(109121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,24,26,110,11,19,57],⟨137,true,(87569/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [70,40,20,14,96,115,47],⟨157,true,(122011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [16,37,25,117,21,115,51],⟨357,true,(159301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,105,100,116,112,56],⟨147,true,(123879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,107,25,94,9,33,45],⟨379,true,(8743/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,120,54],⟨79,true,(173831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,115,40],⟨259,true,(295121/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [111,97],⟨269,true,(85669/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [47,122,59,6,42,51,23],⟨145,false,(2393/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,122,59,6,5,28],⟨235,true,(287033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,122,59,6,113,123],⟨256,true,(8519/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,121,114,9,25,34],⟨347,true,(80987/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,118,117,116,23,34,112],⟨479,true,(149919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [124,37,117,119,16,25,125],⟨237,true,(43147/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [124,37,117,119,111,29,126],⟨267,true,(137661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [130,19,24],⟨126,true,(323661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [128,37,40],⟨459,true,(335919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,131,5,50],⟨26,true,(339843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [129,70,19,5,50],⟨27,true,(357391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,122,12,98],⟨257,true,(109261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [70,40,20,14,96,135,47],⟨157,true,(122031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [16,37,25,136,21,135,51],⟨357,true,(159337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,127,100,116,132,56],⟨147,true,(124347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,128,25,121,9,33,45],⟨379,true,(220417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,139,54],⟨79,true,(3483/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,135,40],⟨259,true,(295261/1000000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [131,97],⟨269,true,(171893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [47,141,59,6,42,51,23],⟨145,false,(299117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,141,59,6,5,28],⟨235,true,(287147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,141,59,6,133,142],⟨256,true,(34179/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,140,134,9,25,34],⟨347,true,(162043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,137,136,116,23,34,132],⟨479,true,(15037/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [143,37,136,138,16,25,144],⟨237,true,(43151/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [143,37,136,138,131,29,145],⟨267,true,(17243/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [149,19,24],⟨126,true,(40493/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [147,37,40],⟨459,true,(33637/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,150,5,50],⟨26,true,(170037/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [148,70,19,5,50],⟨27,true,(357417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,141,12,98],⟨257,true,(4371/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [70,40,20,14,96,154,47],⟨157,true,(122033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 4)) [16,37,25,155,21,154,51],⟨357,true,(159341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,146,100,116,151,56],⟨147,true,(62231/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,147,25,140,9,33,45],⟨379,true,(22089/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,158,54],⟨79,true,(21779/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,154,40],⟨259,true,(11811/40000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [150,97],⟨269,true,(43011/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [47,160,59,6,42,51,23],⟨145,false,(598233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,160,59,6,5,28],⟨235,true,(287159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,160,59,6,152,161],⟨256,true,(136819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,159,153,9,25,34],⟨347,true,(162061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,156,155,116,23,34,151],⟨479,true,(150477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [162,37,155,157,16,25,163],⟨237,true,(86303/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [162,37,155,157,150,29,164],⟨267,true,(69009/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [168,19,24],⟨126,true,(162009/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [166,37,40],⟨459,true,(336477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,169,5,50],⟨26,true,(170067/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [167,70,19,5,50],⟨27,true,(17871/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [40,5,33,10,160,12,98],⟨257,true,(27319/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,165,100,116,170,56],⟨147,true,(12449/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,166,25,159,9,33,45],⟨379,true,(55251/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,175,54],⟨79,true,(174251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [33,173,40],⟨259,true,(73819/250000)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [169,97],⟨269,true,(172083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [47,177,59,6,5,28],⟨235,true,(7179/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,177,59,6,171,178],⟨256,true,(34211/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,176,172,9,25,34],⟨347,true,(32413/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,156,155,116,23,34,170],⟨479,true,(75251/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [162,37,155,174,16,25,179],⟨237,true,(345213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [162,37,155,174,169,29,180],⟨267,true,(138037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [184,19,24],⟨126,true,(324037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [182,37,40],⟨459,true,(168251/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,185,5,50],⟨26,true,(340149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [183,70,19,5,50],⟨27,true,(357421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,181,100,116,186,56],⟨147,true,(7781/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [5,182,25,176,9,33,45],⟨379,true,(221031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,40,10,33,6,190,54],⟨79,true,(10891/62500)⟩⟩,
   ⟨.support (.pentagon (2,6,4,9,1) true) [185,97],⟨269,true,(172093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [47,177,59,6,187,192],⟨256,true,(2737/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [47,33,191,188,9,25,34],⟨347,true,(162067/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,4,9,false⟩) [53,156,155,116,23,34,186],⟨479,true,(37627/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [162,37,155,189,185,29,193],⟨267,true,(138041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [196,19,24],⟨126,true,(324041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [195,37,40],⟨459,true,(84127/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,197,5,50],⟨26,true,(340153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [177,199,192,6,47],⟨256,true,(34213/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 4 7)) [21,40,194,100,116,198,56],⟨147,true,(62249/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [162,37,155,201,197,29,200],⟨267,true,(138043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [202,19,24],⟨126,true,(324043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [26,70,203,5,50],⟨26,true,(170077/500000)⟩⟩]

def recordsRootpmmpmpmmmm : Array Endpoint := recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 148

theorem recordsRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : RecordsHold A recordsRootpmmpmpmmmm := by
  have hsigns := signsRootpmmpmpmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmmmm_sound S hp) (ancestorsRootpmmpmpmmmm_sound S hp) seedsRootpmmpmpmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpmmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpmmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmpmmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmpmmmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmpmmmm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmpmpmmmm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmm stepsRootpmmpmpmmmm 148) :=
    S.run_area hsigns h5 (ss := (stepsRootpmmpmpmmmm.drop 144).take 4) (by decide +kernel)
  exact h6

def factorsRootpmmpmpmmmm : List PhysicalFactor := [
   ⟨.quadArea (1,0,2,7) false (.original (.scalar 41)) [5] 70 110 19 188,[((-33240153/1000000000),[]),((-787/1000),[0,1]),((723981458641/1000000000000),[0,8]),((787/1000),[1,9])]⟩,
   ⟨.endpoint (0,2,7) true 78,[((142041/250000),[]),((-1),[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 57,[((268991/500000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (2,3,4) true 25,[((721/1000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 27,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) false 29,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,7,9) false 33,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 177,[((-73819/250000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,2,9) true 20,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,7) false 116,[((-87569/500000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,9) true 22,[((-18403/125000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 5,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 188,[((-357421/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 204,[((-170077/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 68,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,6) false 11,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,2) false 70,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 110,[((-226133/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 96,[((-122129/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (5,7,9) true 40,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.quadSupport (3,0,2,8) false (.original (.scalar 44)) [5,6] (.standard 1),[((-53103/62500),[1,2]),((53103/62500),[1,11]),((723981458641/1000000000000),[2,10]),((-723981458641/1000000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),48,5⟩,[((-64331371/125000000),[]),((-27019/250000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩]

def polynomialsRootpmmpmpmmmm : List Polynomial := factorsRootpmmpmpmmmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : ∀ p ∈ polynomialsRootpmmpmpmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmmmm_sound S hp) (signsRootpmmpmpmmmm_sound S hp) (recordsRootpmmpmpmmmm_sound S hp)
  decide +kernel

def midRootpmmpmpmmmm : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)]

def boxRootpmmpmpmmmm : Box := [((407817/500000),(52021/62500)),((407817/500000),(52021/62500)),((407817/500000),(52021/62500)),((130833/200000),(352207/500000)),((47551/200000),(242227/500000)),((109299/1000000),(349743/1000000)),((80213/100000),(171459/200000)),((399771/1000000),(19889/31250)),((284129/1000000),(484457/1000000)),((421753/1000000),(333089/500000)),((240707/250000),1),((109299/1000000),(8661/25000)),((74867/500000),(199983/1000000)),((30839/31250),1)]

def cutsRootpmmpmpmmmm : List Cut := [
   ⟨13,1,true,(407817/500000)⟩,
   ⟨13,2,true,(407817/500000)⟩,
   ⟨18,0,true,(407817/500000)⟩,
   ⟨16,11,false,(483871/1000000)⟩,
   ⟨20,12,true,(71767/500000)⟩,
   ⟨4,10,true,(118577/125000)⟩,
   ⟨4,11,false,(8661/25000)⟩,
   ⟨3,3,false,(352207/500000)⟩,
   ⟨8,12,true,(74867/500000)⟩,
   ⟨10,13,true,(481429/500000)⟩,
   ⟨11,0,false,(52021/62500)⟩,
   ⟨11,3,true,(130833/200000)⟩,
   ⟨11,12,false,(199983/1000000)⟩,
   ⟨11,13,true,(30839/31250)⟩,
   ⟨15,7,true,(399771/1000000)⟩,
   ⟨2,7,false,(164897/250000)⟩,
   ⟨14,9,true,(13127/31250)⟩,
   ⟨1,9,false,(43537/62500)⟩,
   ⟨19,8,true,(67921/250000)⟩,
   ⟨6,8,false,(484457/1000000)⟩,
   ⟨21,8,true,(284129/1000000)⟩,
   ⟨5,6,true,(80213/100000)⟩,
   ⟨12,9,false,(666603/1000000)⟩,
   ⟨17,7,false,(19889/31250)⟩,
   ⟨9,9,false,(333089/500000)⟩,
   ⟨7,4,false,(242227/500000)⟩,
   ⟨23,2,false,(52021/62500)⟩,
   ⟨22,1,false,(52021/62500)⟩,
   ⟨0,9,true,(421753/1000000)⟩,
   ⟨24,10,true,(240707/250000)⟩]

theorem midRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : midRootpmmpmpmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : boxRootpmmpmpmmmm.Holds x := by
  have hb := midRootpmmpmpmmmm_sound S hp
  have hf := factorsRootpmmpmpmmmm_sound S hp
  have b0 : Box.Holds [((407817/500000),(52021/62500)),((407817/500000),(52021/62500)),((407817/500000),(52021/62500)),((130833/200000),(352207/500000)),((47551/200000),(242227/500000)),((109299/1000000),(349743/1000000)),((80213/100000),(171459/200000)),((399771/1000000),(19889/31250)),((284129/1000000),(484457/1000000)),((421753/1000000),(333089/500000)),((240707/250000),1),((109299/1000000),(8661/25000)),((74867/500000),(199983/1000000)),((30839/31250),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmmmm.drop 0).take 30) (by decide +kernel)
  exact b0

theorem terminalRootpmmpmpmmmm_checked : emptyBox polynomialsRootpmmpmpmmmm[25]! boxRootpmmpmpmmmm = true := by decide +kernel

theorem caseRootpmmpmpmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmm) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmpmmmm_checked (boxRootpmmpmpmmmm_sound S hp)
  apply factorsRootpmmpmpmmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmpmmmm) (n := 25) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
