module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpmmm

/-! Exact signed and affine deductions for rootpmmpmpmmmp. -/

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

def pathRootpmmpmpmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) false,Bracket.fact (4,5,7) false,Bracket.fact (1,6,7) false,Bracket.fact (0,3,6) true]

def inputRootpmmpmpmmmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)]

theorem inputRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : inputRootpmmpmpmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))) (boxRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpmmmp : List SignStep := [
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
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,6,7),[],9,Bracket.fact (6,7,9) false⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,5,6) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRootpmmpmpmmmp : List SFact := conclusions (initial ++ pathRootpmmpmpmmmp) traceRootpmmpmpmmmp

theorem signsRootpmmpmpmmmp_checked :
    replaySigns inputRootpmmpmpmmmp (initial ++ pathRootpmmpmpmmmp) traceRootpmmpmpmmmp = some tableRootpmmpmpmmmp := by decide +kernel

theorem signsRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : AllHold (SFact.Holds V) tableRootpmmpmpmmmp :=
  S.stage_signs hp (inputRootpmmpmpmmmp_sound S hp) signsRootpmmpmpmmmp_checked

def seedsRootpmmpmpmmmp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [6,7],(347/500)),
   (.floor (0,1,5) false,(16500197/100000000)),
   (.floor (0,1,6) false,(3275333/7812500)),
   (.ancestor ⟨17,true,(181867/1000000)⟩ 0,(181867/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(3387761/7812500)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,9) true [6,7],(347/500)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(488651643731/1000000000000)),
   (.ancestor ⟨126,true,(313111/1000000)⟩ 1,(313111/1000000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(149129/1000000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(18403/125000)⟩ 2,(18403/125000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(96749/1000000)⟩ 3,(96749/1000000)),
   (.ancestor ⟨159,true,(61929/500000)⟩ 4,(61929/500000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨169,true,(133999/1000000)⟩ 5,(133999/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.ancestor ⟨456,true,(124481/1000000)⟩ 6,(124481/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨459,true,(314867/1000000)⟩ 7,(314867/1000000)),
   (.ancestor ⟨469,true,(5361/50000)⟩ 8,(5361/50000)),
   (.ancestor ⟨567,true,(51039/500000)⟩ 9,(51039/500000)),
   (.ancestor ⟨569,true,(154461/500000)⟩ 10,(154461/500000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(850871/1000000)),
   (.cap (0,1,4) false .box,(124721522051/200000000000)),
   (.cap (0,2,3) true .box,(723981458641/1000000000000)),
   (.cap (0,2,4) true .box,(850871/1000000)),
   (.cap (0,2,6) true .box,(644850455641/1000000000000)),
   (.cap (0,2,9) true .box,(850871/1000000)),
   (.cap (0,3,9) true .box,(14557913863/15625000000)),
   (.cap (0,4,9) true .box,(311803/500000)),
   (.ancestor ⟨59,false,(478871/1000000)⟩ 11,(478871/1000000)),
   (.cap (1,2,3) true .box,(850871/1000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 12,(153/500)),
   (.cap (1,3,5) false .box,(185393/250000)),
   (.ancestor ⟨145,false,(18753/31250)⟩ 13,(18753/31250)),
   (.cap (1,4,9) true .box,(47705859/250000000)),
   (.cap (2,3,4) true .box,(511348356269/1000000000000)),
   (.cap (2,3,9) true .box,(803505124571/1000000000000)),
   (.cap (3,4,5) true .box,(568141248847/1000000000000)),
   (.cap (3,5,9) false .box,(774191756577/1000000000000))]

def ancestorsRootpmmpmpmmmp : Array Endpoint := #[
   ⟨17,true,(181867/1000000)⟩,
   ⟨126,true,(313111/1000000)⟩,
   ⟨139,true,(18403/125000)⟩,
   ⟨157,true,(96749/1000000)⟩,
   ⟨159,true,(61929/500000)⟩,
   ⟨169,true,(133999/1000000)⟩,
   ⟨456,true,(124481/1000000)⟩,
   ⟨459,true,(314867/1000000)⟩,
   ⟨469,true,(5361/50000)⟩,
   ⟨567,true,(51039/500000)⟩,
   ⟨569,true,(154461/500000)⟩,
   ⟨59,false,(478871/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨145,false,(18753/31250)⟩]

theorem seedsRootpmmpmpmmmp_checked :
    (seedsRootpmmpmpmmmp.all (fun (b,v) => b.check inputRootpmmpmpmmmp tableRootpmmpmpmmmp ancestorsRootpmmpmpmmmp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue0 :
    recordAt recordsRootpmmpmpmmm 152 = (⟨17,true,(181867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue1 :
    recordAt recordsRootpmmpmpmmm 141 = (⟨126,true,(313111/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue2 :
    recordAt recordsRootpmmpmpmmm 58 = (⟨139,true,(18403/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue3 :
    recordAt recordsRootpmmpmpmmm 109 = (⟨157,true,(96749/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue4 :
    recordAt recordsRootpmmpmpmmm 65 = (⟨159,true,(61929/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue5 :
    recordAt recordsRootpmmpmpmmm 72 = (⟨169,true,(133999/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue6 :
    recordAt recordsRootpmmpmpmmm 137 = (⟨456,true,(124481/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue7 :
    recordAt recordsRootpmmpmpmmm 153 = (⟨459,true,(314867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue8 :
    recordAt recordsRootpmmpmpmmm 86 = (⟨469,true,(5361/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue9 :
    recordAt recordsRootpmmpmpmmm 116 = (⟨567,true,(51039/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue10 :
    recordAt recordsRootpmmpmpmmm 151 = (⟨569,true,(154461/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue11 :
    recordAt recordsRootpmmpmpmmm 48 = (⟨59,false,(478871/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue12 :
    recordAt recordsRootpmmpmpmmm 64 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpmmmpValue13 :
    recordAt recordsRootpmmpmpmmm 67 = (⟨145,false,(18753/31250)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : RecordsHold A ancestorsRootpmmpmpmmmp := by
  intro i hi
  have h : i < 14 := hi
  interval_cases i
  · change (⟨17,true,(181867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue0 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 152)
  · change (⟨126,true,(313111/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue1 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 141)
  · change (⟨139,true,(18403/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue2 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 58)
  · change (⟨157,true,(96749/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue3 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 109)
  · change (⟨159,true,(61929/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue4 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 65)
  · change (⟨169,true,(133999/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue5 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 72)
  · change (⟨456,true,(124481/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue6 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 137)
  · change (⟨459,true,(314867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue7 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 153)
  · change (⟨469,true,(5361/50000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue8 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 86)
  · change (⟨567,true,(51039/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue9 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 116)
  · change (⟨569,true,(154461/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue10 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 151)
  · change (⟨59,false,(478871/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue11 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 48)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue12 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 64)
  · change (⟨145,false,(18753/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpmmmpValue13 ▸ (S.area_record (recordsRootpmmpmpmmm_sound S (scope_sound (earlier := pathRootpmmpmpmmm) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp)) 67)

def stepsRootpmmpmpmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [46,22,11],⟨16,false,(664871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [57,37,22],⟨156,false,(138893/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [35,37,39],⟨345,true,(310481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [9,10,7,12,48],⟨59,true,(178297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [21,27,22,25,65],⟨137,true,(132367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [15,11,22,5,46],⟨236,true,(493/4000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [38,22,37,23,57],⟨369,true,(105497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,9⟩)) [33,10,38,7,54],⟨235,true,(188963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,6,9⟩)) [33,13,7,44,54],⟨256,true,(57089/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,7⟩)) [66,25,40,21,58],⟨357,true,(157609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,7,9⟩)) [73,26,21,45,63],⟨157,true,(108581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [66,29,41,68,36,74,63],⟨147,true,(52087/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [41,69,38,31,36,72,62],⟨269,true,(200597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [71,42,38,31,33,35,61],⟨456,true,(137833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [72,7,13],⟨26,true,(150089/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [74,27,43],⟨156,true,(303659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [69,31,35],⟨234,true,(1237/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [69,76,70],⟨239,true,(13417/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,77],⟨345,true,(323833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [80],⟨124,false,(2763/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,9,false⟩) [46,22,11,2,4,52],⟨69,false,(44867/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [64,27,14,3,10,21,37],⟨357,true,(35413/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [50,72,13,7,4,19,28],⟨159,true,(125737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,4,true⟩) [50,72,13,7,49,31],⟨245,false,(118407/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,4,false⟩) [51,33,67,7,47,83,24],⟨145,false,(583071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,33,67,7,5,81],⟨235,true,(37823/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,78,76],⟨256,true,(120353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [57,37,79,22,24,36,41],⟨469,true,(15103/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,74,75,17,31,90],⟨267,true,(66497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [65,43,27,74,23,38,70],⟨379,true,(52919/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [65,43,27,74,24,41,91],⟨479,true,(135577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,9,true⟩) [60,35,31,69,19,23,24],⟨169,true,(13669/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,7,true⟩) [60,35,31,69,32,85,40],⟨567,true,(108289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,41],⟨569,true,(363121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,97,70,37,5,7,9],⟨26,true,(324963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,97,70,37,21,86],⟨156,true,(85153/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,5,false⟩) [63,45,93,85,21,86],⟨157,true,(28031/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [92,18,27],⟨126,true,(159497/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [94,40,45],⟨459,true,(321577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [15,24,19,20,83],⟨139,true,(19209/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [21,27,22,100,65],⟨137,true,(134941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [33,98,76,7,51],⟨256,true,(803/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [80,24,36,16,56],⟨249,true,(242499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [82,29,102,104,36,100,63],⟨147,true,(5421/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [102,69,38,31,36,105,62],⟨269,true,(102197/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [89,91,38,31,33,35,61],⟨456,true,(28211/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [83,19,59],⟨249,false,(301287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,109],⟨345,true,(65411/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [50,105,13,7,4,19,95],⟨159,true,(1009/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [51,33,67,7,46,55,103],⟨135,false,(29643/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,98,108],⟨256,true,(25779/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,4,9,true⟩) [51,33,67,7,53,110],⟨459,false,(551039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,5,true⟩) [113,37,99,22,113],⟨156,false,(22203/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,3,9,false⟩) [113,37,99,22,103,38],⟨369,true,(106377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,99,22,24,36,102],⟨469,true,(30421/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,100,107,101,31,114],⟨267,true,(3393/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [116,96,27,100,103,38,117],⟨379,true,(26757/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,100,24,102,118],⟨479,true,(137091/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,9,true⟩) [60,35,31,69,19,103,24],⟨169,true,(68931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,102],⟨569,true,(364739/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,123,117,37,5,7,9],⟨26,true,(13027/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,123,117,37,21,112],⟨156,true,(342109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,1,true⟩) [63,45,120,85,0,1,4],⟨17,true,(185103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,5,false⟩) [63,45,120,85,21,112],⟨157,true,(28053/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,0,2,false⟩) [115,45,121,40,6,7,9],⟨27,true,(36983/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [119,18,27],⟨126,true,(8043/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [69,108,117],⟨239,true,(434021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [121,40,45],⟨459,true,(323091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [11,126,0,14,64],⟨37,true,(61483/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [21,27,22,127,116],⟨137,true,(33769/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [130,7,33,5,51],⟨235,true,(94813/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [33,124,108,7,51],⟨256,true,(16141/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [111,29,131,133,36,127,63],⟨147,true,(109137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [131,69,38,31,36,135,62],⟨269,true,(204829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [134,118,38,31,33,35,61],⟨456,true,(28267/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [69,137,117],⟨239,true,(54307/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,138],⟨345,true,(65467/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [50,135,13,7,4,19,122],⟨159,true,(63147/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,33,67,7,5,139],⟨235,true,(94837/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,124,137],⟨256,true,(16147/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,125,22,24,36,131],⟨469,true,(60937/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,127,136,129,31,143],⟨267,true,(34063/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,127,24,131,144],⟨479,true,(137387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,131],⟨569,true,(22819/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,147,117,37,5,7,9],⟨26,true,(65167/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,147,117,37,21,141],⟨156,true,(342457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,5,false⟩) [63,45,120,85,21,141],⟨157,true,(112251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [145,18,27],⟨126,true,(80563/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [146,40,45],⟨459,true,(323387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [21,27,22,150,116],⟨137,true,(135083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [33,148,137,7,51],⟨256,true,(32307/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [140,29,152,153,36,150,63],⟨147,true,(10923/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [152,69,38,31,36,154,62],⟨269,true,(204909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [142,144,38,31,33,35,61],⟨456,true,(141387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [69,156,117],⟨239,true,(54317/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,157],⟨345,true,(327387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,33,67,7,5,158],⟨235,true,(94841/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,148,156],⟨256,true,(129237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,149,22,24,36,152],⟨469,true,(15239/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,150,155,151,31,161],⟨267,true,(68177/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,150,24,152,162],⟨479,true,(68723/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,152],⟨569,true,(14607/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,165,117,37,5,7,9],⟨26,true,(325867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,165,117,37,21,141],⟨156,true,(8563/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [163,18,27],⟨126,true,(161177/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [164,40,45],⟨459,true,(161723/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [33,166,156,7,51],⟨256,true,(4039/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [159,29,169,153,36,150,63],⟨147,true,(109247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [169,69,38,31,36,170,62],⟨269,true,(8197/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 2 3 9)) [5,162,12,31,9,35,61],⟨46,true,(56611/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [160,162,38,31,33,35,61],⟨456,true,(141397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [35,11,173],⟨34,true,(103111/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [69,172,117],⟨239,true,(54319/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,174],⟨345,true,(327397/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,4,true⟩) [48,160,10,7,6,175],⟨45,true,(142129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,33,67,7,5,176],⟨235,true,(47421/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,166,172],⟨256,true,(129249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,167,22,24,36,169],⟨469,true,(121919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,150,171,168,31,180],⟨267,true,(136373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,150,24,169,181],⟨479,true,(68729/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,169],⟨569,true,(365189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,184,117,37,5,7,9],⟨26,true,(325873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,184,117,37,21,141],⟨156,true,(342533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [182,18,27],⟨126,true,(322373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [183,40,45],⟨459,true,(161729/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [33,185,172,7,51],⟨256,true,(129251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [177,29,188,153,36,150,63],⟨147,true,(437/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [188,69,38,31,36,189,62],⟨269,true,(3202/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 5 9)) [179,181,38,31,33,35,61],⟨456,true,(141399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [6,45,178,34,7,183,87],⟨79,true,(19117/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [35,37,192],⟨345,true,(327399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,6,false⟩) [51,33,67,7,185,191],⟨256,true,(32313/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,186,22,24,36,188],⟨469,true,(381/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,150,190,187,31,195],⟨267,true,(136377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,150,24,188,196],⟨479,true,(6873/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,188],⟨569,true,(45649/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,5,false⟩) [63,199,117,37,21,141],⟨156,true,(42817/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [197,18,27],⟨126,true,(322377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [198,40,45],⟨459,true,(16173/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 3 4 5 9)) [194,29,202,153,36,150,63],⟨147,true,(109251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 4 5 9)) [202,69,38,31,36,195,62],⟨269,true,(204929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [69,204,117],⟨239,true,(108639/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,4,9,false⟩) [113,37,200,22,24,36,202],⟨469,true,(121921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [88,40,150,203,201,31,195],⟨267,true,(68189/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [116,96,27,150,24,202,206],⟨479,true,(137461/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,5,9,true⟩) [60,35,31,69,33,38,202],⟨569,true,(365193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,0,2,false⟩) [63,209,117,37,5,7,9],⟨26,true,(2607/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [207,18,27],⟨126,true,(161189/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [208,40,45],⟨459,true,(323461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,3,4,9⟩)) [194,141,212,21,63],⟨145,true,(68673/200000)⟩⟩]

def recordsRootpmmpmpmmmp : Array Endpoint := recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 150

private theorem areaRootpmmpmpmmmpSlice0 :
    runArea tableRootpmmpmpmmmp (seedRecords seedsRootpmmpmpmmmp) ((stepsRootpmmpmpmmmp.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 20) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice1 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 20) ((stepsRootpmmpmpmmmp.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 40) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice2 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 40) ((stepsRootpmmpmpmmmp.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 60) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice3 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 60) ((stepsRootpmmpmpmmmp.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 80) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice4 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 80) ((stepsRootpmmpmpmmmp.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 100) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice5 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 100) ((stepsRootpmmpmpmmmp.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 120) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice6 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 120) ((stepsRootpmmpmpmmmp.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 140) := by decide +kernel

private theorem areaRootpmmpmpmmmpSlice7 :
    runArea tableRootpmmpmpmmmp (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 140) ((stepsRootpmmpmpmmmp.drop 140).take 10) =
      some (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 150) := by decide +kernel

theorem recordsRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : RecordsHold A recordsRootpmmpmpmmmp := by
  have hsigns := signsRootpmmpmpmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpmmmp_sound S hp) (ancestorsRootpmmpmpmmmp_sound S hp) seedsRootpmmpmpmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 20) :=
    S.run_area hsigns hbase areaRootpmmpmpmmmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 40) :=
    S.run_area hsigns h0 areaRootpmmpmpmmmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 60) :=
    S.run_area hsigns h1 areaRootpmmpmpmmmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 80) :=
    S.run_area hsigns h2 areaRootpmmpmpmmmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 100) :=
    S.run_area hsigns h3 areaRootpmmpmpmmmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 120) :=
    S.run_area hsigns h4 areaRootpmmpmpmmmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 140) :=
    S.run_area hsigns h5 areaRootpmmpmpmmmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmpmmmp stepsRootpmmpmpmmmp 150) :=
    S.run_area hsigns h6 areaRootpmmpmpmmmpSlice7
  exact h7

def factorsRootpmmpmpmmmp : List PhysicalFactor := [
   ⟨.quadArea (6,0,2,3) false (.original (.scalar 50)) [5] 210 11 69 5,[((-242451/8000000),[]),((8228647/15625000),[1,2]),((-8228647/15625000),[1,7]),((-644850455641/1000000000000),[2,6]),((644850455641/1000000000000),[7])]⟩,
   ⟨.quadArea (1,5,4,9) false (.original (.scalar 88)) [7] 213 141 24 212,[((-30081873/1000000000),[]),((-89951/200000),[0,3]),((-33329/250000),[0,4]),((583071/1000000),[0,12]),((89951/200000),[3,13]),((33329/250000),[4,13]),((-33329/250000),[5,12]),((-89951/200000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,0,1,false⟩,46,22,2,11,0,46,0⟩,[((26124757739437/125000000000000),[]),((3275333/7812500),[0]),((-850871/1000000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,0,3,false⟩,46,22,2,11,0,0,0⟩,[((-93/1000),[0]),((-850871/1000000),[2,6]),((850871/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,1,3,true⟩,46,22,2,11,0,0,0⟩,[((757871/1000000),[0]),((-850871/1000000),[0,6]),((850871/1000000),[2,6]),((-850871/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,1,3,true⟩,46,153,126,132,0,0,0⟩,[((178947/250000),[0]),((-850871/1000000),[0,8]),((850871/1000000),[2,8]),((-850871/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,3,true⟩,64,27,126,14,0,22,0⟩,[((24173/62500),[0]),((185103/1000000),[0,6]),((-664871/1000000),[0,8]),((-185103/1000000),[2,6]),((664871/1000000),[2,8]),((185103/1000000),[7]),((-664871/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,64,27,126,14,2,0,0⟩,[((571871/1000000),[0,6]),((-664871/1000000),[0,8]),((-664871/1000000),[6,9]),((664871/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,3,false⟩,51,33,67,7,5,0,205⟩,[((478871/1000000),[1,2]),((-850871/1000000),[1,5]),((93/1000),[1,13]),((-850871/1000000),[2,4]),((93/1000),[2,12]),((850871/1000000),[5]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,4,false⟩,51,33,67,7,6,0,106⟩,[((478871/1000000),[1]),((-850871/1000000),[1,5]),((93/1000),[1,13]),((850871/1000000),[3,5]),((-93/1000),[3,13]),((-850871/1000000),[4]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,9,false⟩,51,34,193,128,9,0,0⟩,[((-850871/1000000),[1,9]),((757871/1000000),[1,13]),((-850871/1000000),[8,13]),((850871/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(4,9,5),7,0,2,false⟩,115,45,40,208,6,9,7⟩,[((-10582377/500000000),[]),((-93/1000),[1]),((-137461/1000000),[1,5]),((551039/1000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (0,6,9) true 84,[((44867/62500),[]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.relation (.anchorQuad false) true,[(1,[0,1]),((-1),[0,3]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,4) true 80,[((2763/4000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 30,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) false 31,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,7,9) false 34,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 33,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,4,9) true 36,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 35,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,9) false 38,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (4,5,7) false 40,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 212,[((-323461/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,9) true 19,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 211,[((-161189/500000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,5) false 21,[((-347/500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 22,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 24,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 27,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 210,[((-2607/8000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 10,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) true 11,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (5,7,9) true 45,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,5,2,6) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,6]),((-1),[1,5]),(1,[1,7])]⟩,
   ⟨.relation (.quad (3,4,7,5) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,9]),((-1),[4,9]),((-1),[5]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,3,9,1) [6,7] true (.standard 2),(1,3,5),(3,5,9),(1,5,9),false,false,true,(897/1000),113,38⟩,[((-10286121/20000000),[]),((-203/1000),[0]),((-347/500),[0,4]),((897/1000),[0,12]),((21523/40000),[2,4]),((-29643/40000),[2,12]),((6237/40000),[4,13]),((-21523/40000),[5]),((-6237/40000),[5,12]),((29643/40000),[13])]⟩]

def polynomialsRootpmmpmpmmmp : List Polynomial := factorsRootpmmpmpmmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : ∀ p ∈ polynomialsRootpmmpmpmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpmmmp_sound S hp) (signsRootpmmpmpmmmp_sound S hp) (recordsRootpmmpmpmmmp_sound S hp)
  decide +kernel

def midRootpmmpmpmmmp : Box := [((347/500),(850871/1000000)),((347/500),(850871/1000000)),((9763/15625),(850871/1000000)),((452661/1000000),(146581/200000)),((47551/200000),(26017/50000)),((109299/1000000),(349743/1000000)),((9439/15625),(171459/200000)),((61157/200000),(757871/1000000)),((254847/1000000),(280211/500000)),((77043/200000),(142949/200000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(379401/1000000)),((21663/25000),1)]

def boxRootpmmpmpmmmp : Box := [((772433/1000000),(419281/500000)),((347/500),(419281/500000)),((350031/500000),(419281/500000)),((16331/31250),(690131/1000000)),((243127/1000000),(490371/1000000)),((110889/1000000),(144587/1000000)),((659197/1000000),(162143/200000)),((55437/100000),(372801/500000)),((263497/1000000),(494677/1000000)),((200841/500000),(691053/1000000)),((845359/1000000),1),((110889/1000000),(53469/100000)),((5703/50000),(1071/5000)),((29523/31250),1)]

def cutsRootpmmpmpmmmp : List Cut := [
   ⟨16,3,false,(690181/1000000)⟩,
   ⟨30,0,false,(839899/1000000)⟩,
   ⟨30,13,true,(438603/500000)⟩,
   ⟨25,3,true,(232397/500000)⟩,
   ⟨25,12,false,(81757/250000)⟩,
   ⟨34,7,true,(382989/1000000)⟩,
   ⟨19,8,false,(556079/1000000)⟩,
   ⟨29,7,false,(378153/500000)⟩,
   ⟨18,6,true,(12273/20000)⟩,
   ⟨24,8,false,(33211/62500)⟩,
   ⟨31,9,false,(706569/1000000)⟩,
   ⟨36,7,true,(119107/250000)⟩,
   ⟨28,0,true,(187923/250000)⟩,
   ⟨28,2,true,(685959/1000000)⟩,
   ⟨28,5,false,(151609/1000000)⟩,
   ⟨20,4,false,(64327/125000)⟩,
   ⟨23,12,false,(217437/1000000)⟩,
   ⟨23,13,true,(178959/200000)⟩,
   ⟨40,2,false,(839899/1000000)⟩,
   ⟨39,1,false,(839899/1000000)⟩,
   ⟨43,13,true,(459041/500000)⟩,
   ⟨42,8,false,(65167/125000)⟩,
   ⟨2,6,false,(81949/100000)⟩,
   ⟨3,7,true,(251549/500000)⟩,
   ⟨4,7,false,(748099/1000000)⟩,
   ⟨5,9,false,(353279/500000)⟩,
   ⟨6,9,false,(34843/50000)⟩,
   ⟨7,9,false,(693869/1000000)⟩,
   ⟨8,4,false,(508427/1000000)⟩,
   ⟨9,4,false,(496463/1000000)⟩,
   ⟨10,8,false,(508317/1000000)⟩,
   ⟨11,9,true,(198357/500000)⟩,
   ⟨32,11,true,(110727/1000000)⟩,
   ⟨37,12,true,(110727/1000000)⟩,
   ⟨17,10,true,(211267/250000)⟩,
   ⟨17,11,false,(267989/500000)⟩,
   ⟨16,3,false,(690131/1000000)⟩,
   ⟨30,0,false,(839491/1000000)⟩,
   ⟨30,3,true,(485261/1000000)⟩,
   ⟨30,13,true,(57893/62500)⟩,
   ⟨33,5,true,(110727/1000000)⟩,
   ⟨19,8,false,(12499/25000)⟩,
   ⟨29,7,false,(373413/500000)⟩,
   ⟨35,4,true,(242561/1000000)⟩,
   ⟨38,8,true,(26069/100000)⟩,
   ⟨18,6,true,(157777/250000)⟩,
   ⟨36,7,true,(262957/500000)⟩,
   ⟨28,0,true,(770049/1000000)⟩,
   ⟨28,2,true,(69617/100000)⟩,
   ⟨28,5,false,(72847/500000)⟩,
   ⟨20,4,false,(61497/125000)⟩,
   ⟨23,12,false,(214543/1000000)⟩,
   ⟨40,2,false,(839491/1000000)⟩,
   ⟨39,1,false,(839491/1000000)⟩,
   ⟨43,13,true,(92919/100000)⟩,
   ⟨42,8,false,(498437/1000000)⟩,
   ⟨2,6,false,(8117/10000)⟩,
   ⟨7,9,false,(138461/200000)⟩,
   ⟨11,9,true,(398967/1000000)⟩,
   ⟨32,11,true,(110781/1000000)⟩,
   ⟨37,12,true,(110781/1000000)⟩,
   ⟨17,10,true,(845161/1000000)⟩,
   ⟨17,11,false,(53557/100000)⟩,
   ⟨26,12,true,(55813/500000)⟩,
   ⟨30,0,false,(839241/1000000)⟩,
   ⟨30,3,true,(516059/1000000)⟩,
   ⟨30,13,true,(941999/1000000)⟩,
   ⟨33,5,true,(110781/1000000)⟩,
   ⟨19,8,false,(248579/500000)⟩,
   ⟨29,7,false,(186611/250000)⟩,
   ⟨35,4,true,(242743/1000000)⟩,
   ⟨38,8,true,(130791/500000)⟩,
   ⟨18,6,true,(654177/1000000)⟩,
   ⟨36,7,true,(274209/500000)⟩,
   ⟨28,0,true,(771167/1000000)⟩,
   ⟨28,2,true,(2179/3125)⟩,
   ⟨28,5,false,(36341/250000)⟩,
   ⟨20,4,false,(491259/1000000)⟩,
   ⟨23,12,false,(21443/100000)⟩,
   ⟨40,2,false,(839241/1000000)⟩,
   ⟨39,1,false,(839241/1000000)⟩,
   ⟨42,8,false,(123731/250000)⟩,
   ⟨2,6,false,(811237/1000000)⟩,
   ⟨7,9,false,(691929/1000000)⟩,
   ⟨11,9,true,(100289/250000)⟩,
   ⟨32,11,true,(55407/500000)⟩,
   ⟨17,10,true,(422609/500000)⟩,
   ⟨17,11,false,(13383/25000)⟩,
   ⟨26,12,true,(28189/250000)⟩,
   ⟨30,0,false,(838927/1000000)⟩,
   ⟨30,3,true,(103833/200000)⟩,
   ⟨30,13,true,(943311/1000000)⟩,
   ⟨33,5,true,(55407/500000)⟩,
   ⟨29,7,false,(373091/500000)⟩,
   ⟨35,4,true,(48571/200000)⟩,
   ⟨38,8,true,(13121/50000)⟩,
   ⟨18,6,true,(656541/1000000)⟩,
   ⟨36,7,true,(68849/125000)⟩,
   ⟨28,0,true,(77157/100000)⟩,
   ⟨28,2,true,(34923/50000)⟩,
   ⟨28,5,false,(72541/500000)⟩,
   ⟨20,4,false,(122751/250000)⟩,
   ⟨23,12,false,(214359/1000000)⟩,
   ⟨40,2,false,(838927/1000000)⟩,
   ⟨39,1,false,(838927/1000000)⟩,
   ⟨42,8,false,(494837/1000000)⟩,
   ⟨2,6,false,(811071/1000000)⟩,
   ⟨7,9,false,(345787/500000)⟩,
   ⟨11,9,true,(401403/1000000)⟩,
   ⟨32,11,true,(22171/200000)⟩,
   ⟨17,10,true,(84529/100000)⟩,
   ⟨17,11,false,(267503/500000)⟩,
   ⟨26,12,true,(28307/250000)⟩,
   ⟨30,0,false,(167759/200000)⟩,
   ⟨30,3,true,(260177/500000)⟩,
   ⟨30,13,true,(235951/250000)⟩,
   ⟨33,5,true,(22171/200000)⟩,
   ⟨29,7,false,(745903/1000000)⟩,
   ⟨35,4,true,(121497/500000)⟩,
   ⟨38,8,true,(65709/250000)⟩,
   ⟨18,6,true,(164369/250000)⟩,
   ⟨36,7,true,(27611/50000)⟩,
   ⟨28,0,true,(771987/1000000)⟩,
   ⟨28,2,true,(8739/12500)⟩,
   ⟨28,5,false,(7243/50000)⟩,
   ⟨20,4,false,(490691/1000000)⟩,
   ⟨23,12,false,(3348/15625)⟩,
   ⟨40,2,false,(167759/200000)⟩,
   ⟨39,1,false,(167759/200000)⟩,
   ⟨42,8,false,(494769/1000000)⟩,
   ⟨2,6,false,(810899/1000000)⟩,
   ⟨7,9,false,(691359/1000000)⟩,
   ⟨11,9,true,(401503/1000000)⟩,
   ⟨32,11,true,(110873/1000000)⟩,
   ⟨17,10,true,(21133/25000)⟩,
   ⟨17,11,false,(267437/500000)⟩,
   ⟨26,12,true,(113659/1000000)⟩,
   ⟨30,0,false,(419337/500000)⟩,
   ⟨30,3,true,(52153/100000)⟩,
   ⟨30,13,true,(188859/200000)⟩,
   ⟨33,5,true,(110873/1000000)⟩,
   ⟨29,7,false,(745773/1000000)⟩,
   ⟨35,4,true,(121527/500000)⟩,
   ⟨38,8,true,(65793/250000)⟩,
   ⟨18,6,true,(82297/125000)⟩,
   ⟨36,7,true,(553283/1000000)⟩,
   ⟨28,0,true,(772191/1000000)⟩,
   ⟨28,2,true,(349803/500000)⟩,
   ⟨28,5,false,(72367/500000)⟩,
   ⟨20,4,false,(490553/1000000)⟩,
   ⟨23,12,false,(107117/500000)⟩,
   ⟨40,2,false,(419337/500000)⟩,
   ⟨39,1,false,(419337/500000)⟩,
   ⟨42,8,false,(494723/1000000)⟩,
   ⟨2,6,false,(162163/200000)⟩,
   ⟨7,9,false,(69121/100000)⟩,
   ⟨11,9,true,(401597/1000000)⟩,
   ⟨32,11,true,(110889/1000000)⟩,
   ⟨17,10,true,(211337/250000)⟩,
   ⟨17,11,false,(534753/1000000)⟩,
   ⟨26,12,true,(56943/500000)⟩,
   ⟨30,0,false,(838611/1000000)⟩,
   ⟨30,3,true,(261061/500000)⟩,
   ⟨30,13,true,(944541/1000000)⟩,
   ⟨33,5,true,(110889/1000000)⟩,
   ⟨29,7,false,(745663/1000000)⟩,
   ⟨35,4,true,(60777/250000)⟩,
   ⟨38,8,true,(263363/1000000)⟩,
   ⟨18,6,true,(164709/250000)⟩,
   ⟨36,7,true,(22157/40000)⟩,
   ⟨28,0,true,(193089/250000)⟩,
   ⟨28,2,true,(349949/500000)⟩,
   ⟨28,5,false,(72321/500000)⟩,
   ⟨20,4,false,(490431/1000000)⟩,
   ⟨23,12,false,(1071/5000)⟩,
   ⟨40,2,false,(838611/1000000)⟩,
   ⟨39,1,false,(838611/1000000)⟩,
   ⟨42,8,false,(123673/250000)⟩,
   ⟨2,6,false,(810747/1000000)⟩,
   ⟨7,9,false,(172779/250000)⟩,
   ⟨11,9,true,(200823/500000)⟩,
   ⟨17,10,true,(845359/1000000)⟩,
   ⟨17,11,false,(53469/100000)⟩,
   ⟨26,12,true,(5703/50000)⟩,
   ⟨30,0,false,(419281/500000)⟩,
   ⟨30,3,true,(16331/31250)⟩,
   ⟨30,13,true,(29523/31250)⟩,
   ⟨29,7,false,(372801/500000)⟩,
   ⟨35,4,true,(243127/1000000)⟩,
   ⟨38,8,true,(263497/1000000)⟩,
   ⟨18,6,true,(659197/1000000)⟩,
   ⟨36,7,true,(55437/100000)⟩,
   ⟨28,0,true,(772433/1000000)⟩,
   ⟨28,2,true,(350031/500000)⟩,
   ⟨28,5,false,(144587/1000000)⟩,
   ⟨20,4,false,(490371/1000000)⟩,
   ⟨40,2,false,(419281/500000)⟩,
   ⟨39,1,false,(419281/500000)⟩,
   ⟨42,8,false,(494677/1000000)⟩,
   ⟨2,6,false,(162143/200000)⟩,
   ⟨7,9,false,(691053/1000000)⟩,
   ⟨11,9,true,(200841/500000)⟩]

theorem midRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : midRootpmmpmpmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : boxRootpmmpmpmmmp.Holds x := by
  have hb := midRootpmmpmpmmmp_sound S hp
  have hf := factorsRootpmmpmpmmmp_sound S hp
  have b0 : Box.Holds [((187923/250000),(839899/1000000)),((347/500),(839899/1000000)),((685959/1000000),(839899/1000000)),((232397/500000),(690181/1000000)),((47551/200000),(496463/1000000)),((109299/1000000),(151609/1000000)),((12273/20000),(81949/100000)),((251549/500000),(748099/1000000)),((254847/1000000),(508317/1000000)),((198357/500000),(693869/1000000)),((842607/1000000),1),((109299/1000000),(10939/20000)),((109299/1000000),(217437/1000000)),((459041/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpmmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((770049/1000000),(839491/1000000)),((347/500),(839491/1000000)),((69617/100000),(839491/1000000)),((485261/1000000),(690131/1000000)),((242561/1000000),(61497/125000)),((110727/1000000),(72847/500000)),((157777/250000),(8117/10000)),((262957/500000),(373413/500000)),((26069/100000),(498437/1000000)),((398967/1000000),(138461/200000)),((845161/1000000),1),((110781/1000000),(53557/100000)),((55813/500000),(214543/1000000)),((92919/100000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmpmmmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((771167/1000000),(838927/1000000)),((347/500),(839241/1000000)),((2179/3125),(839241/1000000)),((103833/200000),(690131/1000000)),((48571/200000),(491259/1000000)),((55407/500000),(36341/250000)),((654177/1000000),(811237/1000000)),((274209/500000),(373091/500000)),((13121/50000),(123731/250000)),((100289/250000),(691929/1000000)),((422609/500000),1),((55407/500000),(13383/25000)),((28189/250000),(21443/100000)),((943311/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmpmmmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((771987/1000000),(167759/200000)),((347/500),(838927/1000000)),((8739/12500),(167759/200000)),((260177/500000),(690131/1000000)),((121497/500000),(490691/1000000)),((22171/200000),(7243/50000)),((164369/250000),(811071/1000000)),((27611/50000),(745903/1000000)),((65709/250000),(494837/1000000)),((401403/1000000),(345787/500000)),((84529/100000),1),((22171/200000),(267503/500000)),((28307/250000),(3348/15625)),((235951/250000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmpmmmp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((772191/1000000),(419337/500000)),((347/500),(419337/500000)),((349803/500000),(419337/500000)),((52153/100000),(690131/1000000)),((121527/500000),(490553/1000000)),((110873/1000000),(72367/500000)),((82297/125000),(162163/200000)),((553283/1000000),(745773/1000000)),((65793/250000),(494723/1000000)),((401597/1000000),(69121/100000)),((211337/250000),1),((110889/1000000),(534753/1000000)),((113659/1000000),(107117/500000)),((188859/200000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmpmpmmmp.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((193089/250000),(419281/500000)),((347/500),(838611/1000000)),((349949/500000),(838611/1000000)),((16331/31250),(690131/1000000)),((243127/1000000),(490431/1000000)),((110889/1000000),(72321/500000)),((659197/1000000),(810747/1000000)),((55437/100000),(372801/500000)),((263497/1000000),(123673/250000)),((200823/500000),(172779/250000)),((845359/1000000),1),((110889/1000000),(53469/100000)),((5703/50000),(1071/5000)),((29523/31250),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootpmmpmpmmmp.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((772433/1000000),(419281/500000)),((347/500),(419281/500000)),((350031/500000),(419281/500000)),((16331/31250),(690131/1000000)),((243127/1000000),(490371/1000000)),((110889/1000000),(144587/1000000)),((659197/1000000),(162143/200000)),((55437/100000),(372801/500000)),((263497/1000000),(494677/1000000)),((200841/500000),(691053/1000000)),((845359/1000000),1),((110889/1000000),(53469/100000)),((5703/50000),(1071/5000)),((29523/31250),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootpmmpmpmmmp.drop 192).take 10) (by decide +kernel)
  exact b6

def combinationRootpmmpmpmmmp : Combination := ⟨[.coordinate 2 true,.physical 39,.coordinate 3 true,.coordinate 5 true,.coordinate 13 false,.coordinate 0 true,.coordinate 1 false,.coordinate 6 false,.coordinate 7 false,.coordinate 12 true,.coordinate 0 false,.coordinate 2 false,.coordinate 12 false,.coordinate 1 true,.coordinate 6 true,.physical 40,.coordinate 13 true,.coordinate 3 false,.coordinate 4 true,.coordinate 7 true,.coordinate 4 false,.coordinate 5 false,.physical 26,.physical 21,.physical 30,.physical 33,.physical 22,.physical 27,.physical 18,.physical 36,.physical 12,.physical 28,.physical 0,.physical 41,.physical 1,.physical 13,.physical 14,.physical 15],
   [(17,[0,1]),
    (3,[1,2]),
    (7,[1,3]),
    (27,[1,4]),
    (4,[5,5,6]),
    (2,[5,5,7]),
    (43,[2,5,7]),
    (34,[2,5,8]),
    (20,[3,5,6]),
    (4,[5,9,10]),
    (26,[5,9,11]),
    (60,[5,8,10]),
    (59,[4,5,6]),
    (79,[4,5,7]),
    (39,[4,5,12]),
    (26,[13,14,15]),
    (110,[4,13,16]),
    (29,[10,13,15]),
    (16,[13,15,17]),
    (55,[0,4,6]),
    (9,[0,1,6]),
    (33,[2,2,8]),
    (25,[2,15,18]),
    (122,[2,3,6]),
    (42,[2,14,15]),
    (67,[2,4,10]),
    (9,[1,2,10]),
    (7,[2,4,6]),
    (25,[2,4,17]),
    (61,[2,4,8]),
    (6,[1,2,8]),
    (114,[15,16,18]),
    (87,[12,15,18]),
    (133,[3,4,9]),
    (27,[14,15,16]),
    (23,[10,14,15]),
    (60,[1,10,19]),
    (3,[1,6,19]),
    (3,[1,12,19]),
    (23,[9,11,17]),
    (15,[4,16,17]),
    (133,[4,16,20]),
    (25,[1,6,10]),
    (241,[4,10,20]),
    (36,[10,12,15]),
    (117,[4,6,21]),
    (71,[4,6,8]),
    (3,[1,4,7]),
    (16,[22]),
    (28,[0,22]),
    (2,[14,22]),
    (110,[16,22]),
    (32,[10,22]),
    (7,[17,22]),
    (212,[21,22]),
    (23,[23]),
    (76,[18,23]),
    (2,[14,23]),
    (25,[17,23]),
    (69,[24]),
    (33,[0,24]),
    (2,[19,24]),
    (434,[16,24]),
    (76,[20,24]),
    (2,[7,24]),
    (72,[25]),
    (122,[2,25]),
    (221,[16,25]),
    (192,[10,25]),
    (54,[26]),
    (16,[13,26]),
    (25,[2,26]),
    (116,[16,26]),
    (32,[10,26]),
    (2,[12,26]),
    (25,[1,27]),
    (15,[28]),
    (13,[13,28]),
    (179,[16,28]),
    (38,[10,28]),
    (36,[11,28]),
    (8,[17,28]),
    (2,[12,28]),
    (13,[29]),
    (89,[16,29]),
    (20,[10,29]),
    (18,[17,29]),
    (1,[1,30]),
    (52,[31]),
    (41,[13,31]),
    (102,[2,31]),
    (114,[16,31]),
    (164,[12,31]),
    (17,[1,32]),
    (108,[4,33]),
    (1000,[4,34]),
    (41,[18,35]),
    (1,[15,36]),
    (83,[16,37]),
    (36,[8,37])]⟩

theorem terminalRootpmmpmpmmmp_checked : combinationRootpmmpmpmmmp.check polynomialsRootpmmpmpmmmp boxRootpmmpmpmmmp = true := by decide +kernel

theorem caseRootpmmpmpmmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpmmmp) : False :=
  Combination.false_of_check (boxRootpmmpmpmmmp_sound S hp) (factorsRootpmmpmpmmmp_sound S hp) terminalRootpmmpmpmmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
