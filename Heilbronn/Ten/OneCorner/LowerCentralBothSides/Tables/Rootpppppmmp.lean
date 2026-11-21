module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppmm

/-! Exact signed and affine deductions for rootpppppmmp. -/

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

def pathRootpppppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) false,Bracket.fact (2,6,7) true]

def inputRootpppppmmp : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((198303/500000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(507593/1000000)),((7133/20000),(197451/250000)),((37733/200000),(30209/62500)),((67223/250000),(45441/62500)),((329273/1000000),(84243/100000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

theorem inputRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : inputRootpppppmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmp) (by decide +kernel) hp))) (boxRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmmp : List SignStep := [
   .box (0,4,6) false (-1928637227/31250000000),
   .box (0,5,8) false (46415333217/500000000000),
   .box (0,5,9) true (19492917159/1000000000000),
   .box (0,6,9) true (-98771555533/500000000000),
   .box (0,7,9) true (-1140999637/31250000000),
   .box (1,3,5) false (-1393/62500),
   .box (1,3,6) false (-46537/1000000),
   .box (1,4,5) false (-62652666101/1000000000000),
   .box (1,5,8) true (504163807/12500000000),
   .box (1,6,8) true (83217635859/1000000000000),
   .box (2,3,5) true (-27087784203/250000000000),
   .box (2,4,5) true (-13061500917/500000000000),
   .box (2,5,6) false (42751531251/500000000000),
   .box (3,5,9) false (-7159836247/31250000000),
   .box (3,6,9) false (-53816942687/500000000000),
   .box (4,5,8) true (-243921623389/1000000000000),
   .box (4,6,8) true (-12870421449/500000000000),
   .box (5,8,9) true (-81049560451/500000000000),
   .box (6,8,9) true (2948496237/125000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨8,0,2,5,7⟩ (Bracket.fact (8,0,7) false)]

def tableRootpppppmmp : List SFact := conclusions (initial ++ pathRootpppppmmp) traceRootpppppmmp

theorem signsRootpppppmmp_checked :
    replaySigns inputRootpppppmmp (initial ++ pathRootpppppmmp) traceRootpppppmmp = some tableRootpppppmmp := by decide +kernel

theorem signsRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : AllHold (SFact.Holds V) tableRootpppppmmp :=
  S.stage_signs hp (inputRootpppppmmp_sound S hp) signsRootpppppmmp_checked

def seedsRootpppppmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(529881/1000000)),
   (.floor (0,1,4) false,(105076991943/500000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,8) false,(490625825877/1000000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(55434560577/250000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.floor (0,2,8) true,(38704000703/250000000000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,4) true,(252138281909/500000000000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.floor (0,3,9) true,(340775594021/500000000000)),
   (.floor (0,4,8) false,(8616913053/15625000000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.floor (1,2,3) true,(529881/1000000)),
   (.floor (1,2,4) true,(200353622807/500000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(25119/200000)⟩ 2,(25119/200000)),
   (.floor (1,3,4) true,(187597/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 3,(37697/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.floor (1,4,8) false,(10101320907/40000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(194903/500000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨279,true,(25117/200000)⟩ 4,(25117/200000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.ancestor ⟨346,true,(156151/1000000)⟩ 5,(156151/1000000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(58101/200000)⟩ 6,(58101/200000)),
   (.ancestor ⟨379,true,(103883/1000000)⟩ 7,(103883/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨468,true,(83233/500000)⟩ 8,(83233/500000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 9,(59437/500000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.ancestor ⟨689,true,(279471/1000000)⟩ 10,(279471/1000000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(247861718091/500000000000)),
   (.cap (0,1,3) false .box,(812403/1000000)),
   (.cap (0,1,4) false .box,(247861718091/500000000000)),
   (.cap (0,1,8) false .box,(812403/1000000)),
   (.cap (0,1,9) false .box,(95532905979/500000000000)),
   (.cap (0,2,4) true .box,(305097/500000)),
   (.cap (0,2,8) true .box,(731317509/1953125000)),
   (.cap (0,2,9) true .box,(305097/500000)),
   (.cap (0,3,8) false .box,(110611/250000)),
   (.cap (0,3,9) true .box,(939346111573/1000000000000)),
   (.cap (0,4,9) true .box,(495727/1000000)),
   (.cap (0,8,9) true .box,(957651903147/1000000000000)),
   (.cap (1,2,3) true .box,(812403/1000000)),
   (.cap (1,2,4) true .box,(305097/500000)),
   (.cap (1,2,8) true .box,(182305924293/250000000000)),
   (.cap (1,2,9) true .box,(12858887061/31250000000)),
   (.cap (1,3,4) true .box,(470119/1000000)),
   (.cap (1,3,9) true .box,(470119/1000000)),
   (.cap (2,3,4) true .box,(299646377193/500000000000)),
   (.cap (2,3,8) false .box,(16080959013/62500000000)),
   (.cap (2,3,9) true .box,(828503324403/1000000000000)),
   (.cap (2,4,8) false .box,(2324012589/3906250000)),
   (.cap (2,4,9) true .box,(495727/1000000)),
   (.cap (2,8,9) true .box,(750074943/976562500)),
   (.cap (3,4,9) true .box,(282705339211/1000000000000)),
   (.cap (3,5,9) false .box,(375286228801/500000000000)),
   (.cap (4,5,8) true .box,(137838454347/200000000000)),
   (.cap (4,6,9) false .box,(17003197047/40000000000)),
   (.cap (4,8,9) false .box,(72396598501/200000000000))]

def ancestorsRootpppppmmp : Array Endpoint := #[
   ⟨29,true,(374863/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨127,true,(25119/200000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨279,true,(25117/200000)⟩,
   ⟨346,true,(156151/1000000)⟩,
   ⟨369,true,(58101/200000)⟩,
   ⟨379,true,(103883/1000000)⟩,
   ⟨468,true,(83233/500000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨689,true,(279471/1000000)⟩]

theorem seedsRootpppppmmp_checked :
    (seedsRootpppppmmp.all (fun (b,v) => b.check inputRootpppppmmp tableRootpppppmmp ancestorsRootpppppmmp v)) = true := by decide +kernel

private theorem ancestorRootpppppmmpValue0 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue2 :
    recordAt recordsRootpppppmm 77 = (⟨127,true,(25119/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue3 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue4 :
    recordAt recordsRootpppppmm 44 = (⟨279,true,(25117/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue5 :
    recordAt recordsRootpppppmm 121 = (⟨346,true,(156151/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue6 :
    recordAt recordsRootpppppmm 124 = (⟨369,true,(58101/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue7 :
    recordAt recordsRootpppppmm 87 = (⟨379,true,(103883/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue8 :
    recordAt recordsRootpppppmm 117 = (⟨468,true,(83233/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue9 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppppmmpValue10 :
    recordAt recordsRootpppppmm 122 = (⟨689,true,(279471/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : RecordsHold A ancestorsRootpppppmmp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmp) (by decide +kernel) hp)) 141)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmp) (by decide +kernel) hp)) 124)
  · change (⟨127,true,(25119/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue2 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 77)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmp) (by decide +kernel) hp)) 126)
  · change (⟨279,true,(25117/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue4 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 44)
  · change (⟨346,true,(156151/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue5 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 121)
  · change (⟨369,true,(58101/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue6 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 124)
  · change (⟨379,true,(103883/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue7 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 87)
  · change (⟨468,true,(83233/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue8 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 117)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmmp) (by decide +kernel) hp)) 140)
  · change (⟨689,true,(279471/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppppmmpValue10 ▸ (S.area_record (recordsRootpppppmm_sound S (scope_sound (earlier := pathRootpppppmm) (later := pathRootpppppmmp) (by decide +kernel) hp)) 122)

def stepsRootpppppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [74,37,45],⟨237,false,(149759/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [77,35,36],⟨689,false,(582077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,37,53],⟨278,false,(137373/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [19,5,26,0,56],⟨129,true,(31879/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [29,20,30,19,66],⟨245,true,(45559/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,21,34,18,83],⟨126,true,(50881/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [37,35,38,34,85],⟨269,true,(17339/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [39,51,44,46,81],⟨367,true,(2443/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,52,47,51,81],⟨678,true,(97563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,50,38,40,75],⟨389,true,(25413/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,50,86,76],⟨189,true,(80387/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,37,92,77],⟨379,true,(52403/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,89,53,84],⟨279,true,(33261/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 4 6 7 9)) [46,86,51,19,49,88,81],⟨127,true,(137829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [52,29,50,31,48,32,74],⟨468,true,(176151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,8,9))) [38,60,11],⟨89,true,(173607/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,34,90],⟨237,true,(7093/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [74,95,94],⟨237,false,(295327/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,8,9))) [73,74,38],⟨389,false,(391799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,35,91],⟨278,true,(283563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [77,35,89],⟨689,false,(107273/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [95,77,53],⟨278,false,(542033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [94,90,51],⟨369,true,(147763/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,91,51],⟨689,true,(283563/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,9) true) [38,76],⟨248,true,(3577/10000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,103],⟨489,true,(66359/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [54,20,8,3,59,67],⟨245,false,(495719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,8,true⟩) [54,20,8,3,13,23,32],⟨358,true,(115823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [54,20,8,3,15,25,107],⟨458,true,(328347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,2,false⟩) [100,90,34,31,18,96],⟨126,true,(26283/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,105,89,31,32,38],⟨268,true,(2921/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,4,true⟩) [74,105,89,31,72,78],⟨346,false,(23171/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,105,89,31,76,78],⟨469,false,(404417/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,105,89,31,77,92],⟨689,false,(531991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [74,94,95,99,73,101],⟨378,false,(77967/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [104,91,113,34,95,38],⟨269,true,(2219/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [104,91,113,34,73,117],⟨368,false,(248537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,106,118,113,29,40,41],⟨346,true,(12661/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,95,102,32,74],⟨237,false,(568567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,95,102,33,92],⟨379,true,(2651/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [115,51,49,46,19,112,86],⟨127,true,(713/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [115,51,49,46,114,78],⟨347,false,(63059/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [115,51,49,46,120,105],⟨367,true,(114543/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [115,51,49,46,97,106],⟨678,true,(26429/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [116,53,51,126,118,38],⟨279,true,(36537/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [116,53,51,126,119,101],⟨378,false,(298263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,127,53],⟨278,false,(528929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [122,125,51],⟨369,true,(313583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,126,51],⟨689,true,(72929/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,123,34,18,121],⟨126,true,(28957/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,8,9⟩)) [32,118,31,38,74],⟨268,true,(93843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [127,133,38,34,129],⟨269,true,(147953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [120,51,130,46,115],⟨367,true,(14837/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,131,97,51,115],⟨678,true,(107591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,108,38,40,75],⟨389,true,(129229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,93,11,65],⟨129,true,(130329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,108,138,76],⟨189,true,(5159/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,127,137,77],⟨379,true,(5431/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,134,53,116],⟨279,true,(73593/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [131,29,108,31,48,32,74],⟨468,true,(91733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,133,136],⟨278,true,(147217/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [77,133,134],⟨689,false,(526281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [141,77,53],⟨278,false,(527891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [140,135,51],⟨369,true,(80079/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,136,51],⟨689,true,(293591/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,144],⟨489,true,(33867/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [121,135,34,31,72,124],⟨346,false,(227407/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,146,134,31,32,38],⟨268,true,(94509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,146,134,31,76,78],⟨469,false,(402041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,146,134,31,77,137],⟨689,false,(521621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [145,136,150,34,141,38],⟨269,true,(74307/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [145,136,150,34,73,128],⟨368,false,(29671/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,147,153,150,29,40,41],⟨346,true,(206451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,141,143,32,74],⟨237,false,(1379/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,141,143,33,137],⟨379,true,(54397/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [151,51,49,46,19,132,138],⟨127,true,(4627/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [151,51,49,46,149,78],⟨347,false,(61959/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [151,51,49,46,155,146],⟨367,true,(121851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [151,51,49,46,142,147],⟨678,true,(6897/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [152,53,51,161,153,38],⟨279,true,(150229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [152,53,51,161,154,101],⟨378,false,(73603/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,162,53],⟨278,false,(32803/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [157,160,51],⟨369,true,(64729/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,161,51],⟨689,true,(9261/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,158,34,18,156],⟨126,true,(60271/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,8,9⟩)) [32,153,31,38,74],⟨268,true,(94583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [162,168,38,34,164],⟨269,true,(30009/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [155,51,165,46,151],⟨367,true,(122621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,166,142,51,151],⟨678,true,(110991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,148,38,40,75],⟨389,true,(129659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,139,11,65],⟨129,true,(66009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,148,173,76],⟨189,true,(166273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,162,172,77],⟨379,true,(10939/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,169,53,152],⟨279,true,(30097/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [166,29,148,31,48,32,74],⟨468,true,(46489/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,168,171],⟨278,true,(149287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [176,77,53],⟨278,false,(32787/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [175,170,51],⟨369,true,(325011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,171,51],⟨689,true,(296991/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,152],⟨489,true,(136739/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [156,170,34,31,72,159],⟨346,false,(449443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,180,169,31,32,38],⟨268,true,(11843/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,180,169,31,76,78],⟨469,false,(401503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,180,169,31,77,172],⟨689,false,(519277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [179,171,184,34,176,38],⟨269,true,(150211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [179,171,184,34,73,163],⟨368,false,(117183/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,181,187,184,29,40,41],⟨346,true,(41553/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,176,178,32,74],⟨237,false,(273821/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,176,178,33,172],⟨379,true,(54717/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [185,51,49,46,19,167,173],⟨127,true,(94047/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [185,51,49,46,183,78],⟨347,false,(153359/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [185,51,49,46,189,180],⟨367,true,(61703/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [185,51,49,46,177,181],⟨678,true,(13983/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [186,53,51,195,187,38],⟨279,true,(75597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [186,53,51,195,188,101],⟨378,false,(58687/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,196,53],⟨278,false,(523883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [191,194,51],⟨369,true,(4073/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,195,51],⟨689,true,(37233/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,192,34,18,190],⟨126,true,(4877/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,8,9⟩)) [32,187,31,38,74],⟨268,true,(94763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [196,202,38,34,198],⟨269,true,(37637/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [189,51,199,46,185],⟨367,true,(61799/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,200,177,51,185],⟨678,true,(112067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,182,38,40,75],⟨389,true,(64929/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,174,11,65],⟨129,true,(132481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,182,207,76],⟨189,true,(166739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,196,206,77],⟨379,true,(13699/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,203,53,186],⟨279,true,(75627/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [200,29,182,31,48,32,74],⟨468,true,(18681/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,203],⟨369,false,(146239/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,202,205],⟨278,true,(29983/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [210,77,53],⟨278,false,(523823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [209,204,51],⟨369,true,(32619/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,205,51],⟨689,true,(298067/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,186],⟨489,true,(137379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [190,204,34,31,72,193],⟨346,false,(447837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [74,215,203,31,67,70,26],⟨146,false,(505807/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,215,203,31,32,38],⟨268,true,(94801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,215,203,31,76,78],⟨469,false,(200687/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,215,203,31,77,206],⟨689,false,(64837/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [214,205,220,34,210,38],⟨269,true,(150587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [214,205,220,34,73,197],⟨368,false,(233607/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,216,223,220,29,40,41],⟨346,true,(208181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,210,213,32,74],⟨237,false,(3417/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,210,213,33,206],⟨379,true,(109603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [212,51,227,204,18,201,207],⟨127,true,(94507/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [221,51,49,46,218,78],⟨347,false,(30581/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [221,51,49,46,225,215],⟨367,true,(24763/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [221,51,49,46,211,216],⟨678,true,(112347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [222,53,51,231,223,38],⟨279,true,(15143/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [222,53,51,231,224,101],⟨378,false,(73297/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,232,53],⟨278,false,(523647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [227,230,51],⟨369,true,(163209/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,231,51],⟨689,true,(298347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,228,34,18,226],⟨126,true,(122287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,8,9⟩)) [32,223,31,38,74],⟨268,true,(18961/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [232,238,38,34,234],⟨269,true,(15067/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [225,51,235,46,221],⟨367,true,(30967/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,236,211,51,221],⟨678,true,(28103/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,217,38,40,75],⟨389,true,(64979/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,208,11,65],⟨129,true,(16583/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,217,243,76],⟨189,true,(166961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,232,242,77],⟨379,true,(27413/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,239,53,222],⟨279,true,(30289/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [236,29,217,31,48,32,74],⟨468,true,(187109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 4 9)) [19,51,26,34,243,46,76],⟨167,true,(117509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,239],⟨369,false,(292417/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,238,241],⟨278,true,(300217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [246,77,53],⟨278,false,(32727/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [245,240,51],⟨369,true,(8163/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,241,51],⟨689,true,(74603/250000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,222],⟨489,true,(137537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [219,46,248,24,23,40,43],⟨378,true,(829/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [226,240,34,31,72,229],⟨346,false,(447427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,252,239,31,32,38],⟨268,true,(47407/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,252,239,31,76,78],⟨469,false,(200671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,252,239,31,77,242],⟨689,false,(103709/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [251,241,257,34,246,38],⟨269,true,(3767/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [251,241,257,34,73,233],⟨368,false,(233411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,253,260,257,29,40,41],⟨346,true,(104157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,246,250,32,74],⟨237,false,(54649/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,246,250,33,242],⟨379,true,(21931/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [249,51,264,240,18,237,243],⟨127,true,(1893/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [258,51,49,46,256,78],⟨347,false,(305579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [258,51,49,46,262,252],⟨367,true,(123933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [258,51,49,46,247,253],⟨678,true,(56253/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [259,53,51,268,260,38],⟨279,true,(151491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [259,53,51,268,261,101],⟨378,false,(469/1600)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,269,53],⟨278,false,(261793/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [264,267,51],⟨369,true,(81647/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,268,51],⟨689,true,(149253/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,265,34,18,263],⟨126,true,(30597/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,8,9⟩)) [32,260,31,38,74],⟨268,true,(18963/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [269,275,38,34,271],⟨269,true,(75351/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [262,51,272,46,258],⟨367,true,(30987/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,273,247,51,258],⟨678,true,(112527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,254,38,40,75],⟨389,true,(64991/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,244,11,65],⟨129,true,(132751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,7,8⟩)) [269,98,11,53,77],⟨79,true,(182353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [33,26,41,280,76],⟨139,true,(155101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,254,280,76],⟨189,true,(167027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,269,279,77],⟨379,true,(109667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,276,53,259],⟨279,true,(30299/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [273,29,254,31,48,32,74],⟨468,true,(187201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [282,8,14,20,5,30,55],⟨259,true,(63857/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,276],⟨369,false,(292401/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,275,278],⟨278,true,(150171/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [285,77,53],⟨278,false,(261791/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [284,277,51],⟨369,true,(65323/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,278,51],⟨689,true,(298527/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,259],⟨489,true,(68789/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,20,8,3,281,28,285],⟨579,true,(3773/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,8,false⟩) [61,287,17,8,10,38],⟨258,true,(2159/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [263,277,34,31,72,266],⟨346,false,(111831/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,291,276,31,32,38],⟨268,true,(47409/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,291,276,31,76,78],⟨469,false,(200667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,291,276,31,77,279],⟨689,false,(259253/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [290,278,297,34,285,38],⟨269,true,(30141/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [290,278,297,34,73,270],⟨368,false,(233359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,292,300,297,29,40,41],⟨346,true,(208359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,285,289,32,74],⟨237,false,(546431/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [77,53,285,289,33,279],⟨379,true,(27417/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [79,294,304,42,13,16,98],⟨78,true,(88897/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [288,51,304,277,18,274,280],⟨127,true,(189387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [298,51,49,46,296,78],⟨347,false,(305521/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [298,51,49,46,302,291],⟨367,true,(1937/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [298,51,49,46,286,292],⟨678,true,(28139/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [299,53,51,309,300,38],⟨279,true,(151507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [299,53,51,309,301,101],⟨378,false,(73277/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,310,53],⟨278,false,(52357/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [304,308,51],⟨369,true,(81659/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,309,51],⟨689,true,(74639/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,306,34,18,303],⟨126,true,(7651/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [310,297,38,34,312],⟨269,true,(15071/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [302,51,313,46,298],⟨367,true,(30993/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,314,286,51,298],⟨678,true,(112563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,293,38,40,75],⟨389,true,(129989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,283,11,65],⟨129,true,(132777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [33,26,41,320,76],⟨139,true,(77553/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,293,320,76],⟨189,true,(33409/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,310,319,77],⟨379,true,(109671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,6,7,8⟩)) [38,51,316,53,299],⟨279,true,(37877/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [314,29,293,31,48,32,74],⟨468,true,(187229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [321,8,14,20,5,30,55],⟨259,true,(25543/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [42,38,255,326,110,324,74],⟨578,true,(7191/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,316],⟨369,false,(292397/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,297,318],⟨278,true,(300381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [324,77,53],⟨278,false,(523569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [323,317,51],⟨369,true,(326643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,318,51],⟨689,true,(298563/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,299],⟨489,true,(137589/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [303,317,34,31,72,307],⟨346,false,(223649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [74,331,316,31,67,70,26],⟨146,false,(25289/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,8,false⟩) [74,331,316,31,32,38],⟨268,true,(94819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,331,316,31,76,78],⟨469,false,(100333/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,331,316,31,77,319],⟨689,false,(16203/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,2,9,true⟩) [330,318,336,34,324,38],⟨269,true,(150711/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [330,318,336,34,73,311],⟨368,false,(46669/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,2,true⟩) [77,332,339,336,68,69],⟨126,false,(406539/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,332,339,336,29,40,41],⟨346,true,(52093/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,324,329,32,74],⟨237,false,(109283/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [328,51,323,317,18,315,320],⟨127,true,(189411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [337,51,49,46,334,78],⟨347,false,(152753/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [337,51,49,46,342,331],⟨367,true,(61989/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [337,51,49,46,325,332],⟨678,true,(112571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [338,53,51,347,339,38],⟨279,true,(151511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [338,53,51,347,340,101],⟨378,false,(293103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,348,53],⟨278,false,(261783/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [323,346,51],⟨369,true,(326649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,347,51],⟨689,true,(298571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,344,34,18,343],⟨126,true,(122423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [348,336,38,34,350],⟨269,true,(18839/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,3,4,7,9⟩)) [342,51,351,46,337],⟨367,true,(123979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,352,325,51,337],⟨678,true,(112573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,333,38,40,75],⟨389,true,(12999/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,322,11,65],⟨129,true,(8299/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,7,8⟩)) [348,98,11,53,77],⟨79,true,(45593/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [33,26,41,358,76],⟨139,true,(155107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,333,358,76],⟨189,true,(3341/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [33,53,348,357,77],⟨379,true,(13709/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [352,29,333,31,48,32,74],⟨468,true,(93619/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 4 9)) [19,51,26,34,358,46,76],⟨167,true,(117531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [31,34,355],⟨237,true,(309979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,354],⟨369,false,(73099/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,336,356],⟨278,true,(37549/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [362,355,51],⟨369,true,(326651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,356,51],⟨689,true,(298573/1000000)⟩⟩,
   ⟨.support (.pentagon (9,4,3,8,6) false) [48,338],⟨489,true,(17199/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,20,8,3,359,28,348],⟨579,true,(120743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,2,true⟩) [335,46,364,24,67,341],⟨127,false,(115137/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [343,355,34,31,72,345],⟨346,false,(447291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,368,354,31,76,78],⟨469,false,(401331/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,368,354,31,77,357],⟨689,false,(259247/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [74,362,348,365,0,1,5],⟨17,true,(39503/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,8,false⟩) [350,356,336,34,73,349],⟨368,false,(233341/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,369,354,336,29,40,41],⟨346,true,(26047/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [77,53,348,367,60,61],⟨27,false,(97961/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,348,367,32,74],⟨237,false,(546411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [366,51,362,355,18,353,358],⟨127,true,(94709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [374,51,49,46,7,9,11],⟨27,true,(29217/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [374,51,49,46,373,78],⟨347,false,(152751/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [374,51,49,46,378,368],⟨367,true,(123981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,9,true⟩) [374,51,49,46,41,366],⟨379,false,(58443/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [374,51,49,46,363,369],⟨678,true,(1759/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,8,9,true⟩) [374,51,49,46,370,375],⟨789,false,(24631/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,2,9,true⟩) [375,53,51,386,354,38],⟨279,true,(18939/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,8,false⟩) [375,53,51,386,377,101],⟨378,false,(146551/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [77,388,53],⟨278,false,(104713/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [362,384,51],⟨369,true,(326653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,386,51],⟨689,true,(18661/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,381,34,18,380],⟨126,true,(4897/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [388,336,38,34,390],⟨269,true,(150713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,4,7,8,9⟩)) [46,392,363,51,374],⟨678,true,(112577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [32,370,38,40,75],⟨389,true,(129991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [38,5,361,11,65],⟨129,true,(66393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [38,26,370,397,76],⟨189,true,(41763/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 4 9)) [19,51,26,34,397,46,76],⟨167,true,(29383/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [46,24,399],⟨146,true,(75883/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [74,31,394],⟨369,false,(584791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,8,9))) [75,38,370],⟨249,true,(59161/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [34,336,395],⟨278,true,(75099/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [53,395,51],⟨689,true,(298577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,7,true⟩) [54,20,8,3,379,372],⟨257,false,(392427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [380,384,34,31,0,1,376],⟨16,true,(272573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [380,384,34,31,72,383],⟨346,false,(447289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,9,false⟩) [74,391,394,31,61,63],⟨69,false,(70413/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [74,391,394,31,66,360],⟨136,false,(34751/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,8,false⟩) [74,391,394,31,68,23,398],⟨168,false,(234267/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,8,9,true⟩) [74,391,394,31,77,396],⟨689,false,(518493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,1,9,true⟩) [390,395,336,34,397,28,398],⟨169,true,(28677/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,0,1,false⟩) [77,404,394,336,54,57,58],⟨16,false,(153149/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,2,true⟩) [77,404,394,336,68,69],⟨126,false,(203263/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,3,4,false⟩) [77,404,394,336,29,40,41],⟨346,true,(104189/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [77,53,388,403,10,65],⟨78,false,(126809/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [77,53,388,403,32,74],⟨237,false,(54641/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [401,51,362,384,18,393,397],⟨127,true,(189419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,9,false⟩) [374,51,49,46,64,408],⟨79,false,(49267/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [374,51,49,46,407,78],⟨347,false,(305501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,6,true⟩) [374,51,49,46,415,391],⟨367,true,(61991/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [31,34,421],⟨237,true,(154991/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [362,421,51],⟨369,true,(163327/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [31,418,34,18,417],⟨126,true,(61213/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 8 9)) [404,29,370,31,48,32,74],⟨468,true,(187241/1000000)⟩⟩,
   ⟨.support (.pentagon (3,6,5,1,9) false) [423,71],⟨136,true,(8827/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [335,46,399,24,56,413],⟨17,false,(472797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,2,true⟩) [335,46,399,24,67,414],⟨127,false,(230273/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,9,false⟩) [74,423,394,31,69,71],⟨169,false,(39423/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [401,51,362,421,18,424,397],⟨127,true,(9471/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,8,false⟩) [374,51,49,46,425,404],⟨678,true,(56289/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [34,336,431],⟨278,true,(300397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [390,34,431],⟨268,false,(317987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [53,431,51],⟨689,true,(149289/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [77,336,434],⟨269,false,(9367/25000)⟩⟩]

def recordsRootpppppmmp : Array Endpoint := recordsThrough seedsRootpppppmmp stepsRootpppppmmp 353

private theorem areaRootpppppmmpSlice0 :
    runArea tableRootpppppmmp (seedRecords seedsRootpppppmmp) ((stepsRootpppppmmp.drop 0).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 12) := by decide +kernel

private theorem areaRootpppppmmpSlice1 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 12) ((stepsRootpppppmmp.drop 12).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 24) := by decide +kernel

private theorem areaRootpppppmmpSlice2 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 24) ((stepsRootpppppmmp.drop 24).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 36) := by decide +kernel

private theorem areaRootpppppmmpSlice3 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 36) ((stepsRootpppppmmp.drop 36).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 48) := by decide +kernel

private theorem areaRootpppppmmpSlice4 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 48) ((stepsRootpppppmmp.drop 48).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 60) := by decide +kernel

private theorem areaRootpppppmmpSlice5 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 60) ((stepsRootpppppmmp.drop 60).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 72) := by decide +kernel

private theorem areaRootpppppmmpSlice6 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 72) ((stepsRootpppppmmp.drop 72).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 84) := by decide +kernel

private theorem areaRootpppppmmpSlice7 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 84) ((stepsRootpppppmmp.drop 84).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 96) := by decide +kernel

private theorem areaRootpppppmmpSlice8 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 96) ((stepsRootpppppmmp.drop 96).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 108) := by decide +kernel

private theorem areaRootpppppmmpSlice9 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 108) ((stepsRootpppppmmp.drop 108).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 120) := by decide +kernel

private theorem areaRootpppppmmpSlice10 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 120) ((stepsRootpppppmmp.drop 120).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 132) := by decide +kernel

private theorem areaRootpppppmmpSlice11 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 132) ((stepsRootpppppmmp.drop 132).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 144) := by decide +kernel

private theorem areaRootpppppmmpSlice12 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 144) ((stepsRootpppppmmp.drop 144).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 156) := by decide +kernel

private theorem areaRootpppppmmpSlice13 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 156) ((stepsRootpppppmmp.drop 156).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 168) := by decide +kernel

private theorem areaRootpppppmmpSlice14 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 168) ((stepsRootpppppmmp.drop 168).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 180) := by decide +kernel

private theorem areaRootpppppmmpSlice15 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 180) ((stepsRootpppppmmp.drop 180).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 192) := by decide +kernel

private theorem areaRootpppppmmpSlice16 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 192) ((stepsRootpppppmmp.drop 192).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 204) := by decide +kernel

private theorem areaRootpppppmmpSlice17 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 204) ((stepsRootpppppmmp.drop 204).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 216) := by decide +kernel

private theorem areaRootpppppmmpSlice18 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 216) ((stepsRootpppppmmp.drop 216).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 228) := by decide +kernel

private theorem areaRootpppppmmpSlice19 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 228) ((stepsRootpppppmmp.drop 228).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 240) := by decide +kernel

private theorem areaRootpppppmmpSlice20 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 240) ((stepsRootpppppmmp.drop 240).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 252) := by decide +kernel

private theorem areaRootpppppmmpSlice21 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 252) ((stepsRootpppppmmp.drop 252).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 264) := by decide +kernel

private theorem areaRootpppppmmpSlice22 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 264) ((stepsRootpppppmmp.drop 264).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 276) := by decide +kernel

private theorem areaRootpppppmmpSlice23 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 276) ((stepsRootpppppmmp.drop 276).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 288) := by decide +kernel

private theorem areaRootpppppmmpSlice24 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 288) ((stepsRootpppppmmp.drop 288).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 300) := by decide +kernel

private theorem areaRootpppppmmpSlice25 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 300) ((stepsRootpppppmmp.drop 300).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 312) := by decide +kernel

private theorem areaRootpppppmmpSlice26 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 312) ((stepsRootpppppmmp.drop 312).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 324) := by decide +kernel

private theorem areaRootpppppmmpSlice27 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 324) ((stepsRootpppppmmp.drop 324).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 336) := by decide +kernel

private theorem areaRootpppppmmpSlice28 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 336) ((stepsRootpppppmmp.drop 336).take 12) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 348) := by decide +kernel

private theorem areaRootpppppmmpSlice29 :
    runArea tableRootpppppmmp (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 348) ((stepsRootpppppmmp.drop 348).take 5) =
      some (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 353) := by decide +kernel

theorem recordsRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : RecordsHold A recordsRootpppppmmp := by
  have hsigns := signsRootpppppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmmp_sound S hp) (ancestorsRootpppppmmp_sound S hp) seedsRootpppppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 12) :=
    S.run_area hsigns hbase areaRootpppppmmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 24) :=
    S.run_area hsigns h0 areaRootpppppmmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 36) :=
    S.run_area hsigns h1 areaRootpppppmmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 48) :=
    S.run_area hsigns h2 areaRootpppppmmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 60) :=
    S.run_area hsigns h3 areaRootpppppmmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 72) :=
    S.run_area hsigns h4 areaRootpppppmmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 84) :=
    S.run_area hsigns h5 areaRootpppppmmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 96) :=
    S.run_area hsigns h6 areaRootpppppmmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 108) :=
    S.run_area hsigns h7 areaRootpppppmmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 120) :=
    S.run_area hsigns h8 areaRootpppppmmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 132) :=
    S.run_area hsigns h9 areaRootpppppmmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 144) :=
    S.run_area hsigns h10 areaRootpppppmmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 156) :=
    S.run_area hsigns h11 areaRootpppppmmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 168) :=
    S.run_area hsigns h12 areaRootpppppmmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 180) :=
    S.run_area hsigns h13 areaRootpppppmmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 192) :=
    S.run_area hsigns h14 areaRootpppppmmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 204) :=
    S.run_area hsigns h15 areaRootpppppmmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 216) :=
    S.run_area hsigns h16 areaRootpppppmmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 228) :=
    S.run_area hsigns h17 areaRootpppppmmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 240) :=
    S.run_area hsigns h18 areaRootpppppmmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 252) :=
    S.run_area hsigns h19 areaRootpppppmmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 264) :=
    S.run_area hsigns h20 areaRootpppppmmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 276) :=
    S.run_area hsigns h21 areaRootpppppmmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 288) :=
    S.run_area hsigns h22 areaRootpppppmmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 300) :=
    S.run_area hsigns h23 areaRootpppppmmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 312) :=
    S.run_area hsigns h24 areaRootpppppmmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 324) :=
    S.run_area hsigns h25 areaRootpppppmmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 336) :=
    S.run_area hsigns h26 areaRootpppppmmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 348) :=
    S.run_area hsigns h27 areaRootpppppmmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpppppmmp stepsRootpppppmmp 353) :=
    S.run_area hsigns h28 areaRootpppppmmpSlice29
  exact h29

def factorsRootpppppmmp : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5] 19 7 0 2,[((-29316480752097/500000000000000),[]),((339853622807/500000000000),[0,1]),((-339853622807/500000000000),[1]),((470119/1000000),[1,1]),((529881/1000000),[1,3])]⟩,
   ⟨.quadArea (0,2,8,7) false (.original (.scalar 60)) [6] 10 382 305 432,[((-1130814788539551/31250000000000000),[]),((-2495288053/15625000000),[1,9]),((-534133/1000000),[8,11]),((534133/1000000),[9,10])]⟩,
   ⟨.quadArea (2,8,7,0) true (.original (.scalar 60)) [6] 432 10 382 305,[((-2597303649/62500000000),[]),((2495288053/15625000000),[1,9]),((-2495288053/15625000000),[1,11]),((-731317509/1953125000),[8,11]),((731317509/1953125000),[9,10])]⟩,
   ⟨.quadArea (3,7,2,8) true (.original (.scalar 389)) [6] 422 255 32 432,[((-27936921/1000000000),[]),((-77949/500000),[1,2]),((-146551/500000),[1,9]),((449/1000),[1,11]),((77949/500000),[2,8]),((-449/1000),[8,11]),((-77949/500000),[9]),((449/1000),[9,10])]⟩,
   ⟨.quadArea (4,5,2,8) true (.original (.scalar 80)) [6] 87 111 107 295,[((-7722743/156250000),[]),((29851254347/200000000000),[1]),((-137838454347/200000000000),[1,5]),((16873/31250),[1,11]),((29851254347/200000000000),[3,5]),((-29851254347/200000000000),[4]),((-16873/31250),[4,11]),((16873/31250),[5,10])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,1,7,false⟩,54,20,3,8,427,428,0⟩,[((51233095228270527/500000000000000000),[]),((-93/1000),[0,1]),((247861718091/500000000000),[0,4]),((-154861718091/500000000000),[0,8]),((93/1000),[1,9]),((-247861718091/500000000000),[4,9]),((247861718091/500000000000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(0,8,9),7,3,4,false⟩,65,53,359,305,12,40,41⟩,[((457568714154329/1000000000000000),[]),((-504485903147/1000000000000),[2,3]),((957651903147/1000000000000),[2,8]),((-45593/250000),[2,10]),((-88897/500000),[2,12]),((957651903147/1000000000000),[3,9]),((-45593/250000),[3,11]),((-88897/500000),[3,13]),((-957651903147/1000000000000),[8]),((-957651903147/1000000000000),[9]),((45593/250000),[10]),((45593/250000),[11]),((88897/500000),[12]),((88897/500000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,0,2,false⟩,335,46,24,399,0,9,7⟩,[((-2351133/125000000),[]),((-93/1000),[0,1]),((-29383/250000),[1]),((-93/1000),[1,7]),((25289/50000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,1,2,false⟩,417,421,34,31,0,18,430⟩,[((-93/1000),[0]),((-36041/100000),[0,1]),((54641/100000),[0,6]),((-93/1000),[0,8]),((-93/1000),[1,2]),((54641/100000),[1,7]),((-93/1000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,2,9,true⟩,417,421,34,31,0,33,388⟩,[((-93/1000),[1,2]),((54641/100000),[1,7]),((-93/1000),[1,9]),((-36041/100000),[1,13]),((93/1000),[2,12]),((54641/100000),[6,13]),((-54641/100000),[7,12]),((-93/1000),[8,13]),((93/1000),[9,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,4,9,false⟩,417,421,34,31,402,41,49⟩,[((-28746951/250000000),[]),((-61991/500000),[1]),((61991/500000),[1,13]),((93/1000),[2,3]),((-93/1000),[2,12]),((-54641/100000),[3,7]),((93/1000),[3,9]),((59107/250000),[3,13]),((54641/100000),[6]),((-54641/100000),[6,13]),((54641/100000),[7,12]),((-93/1000),[8]),((93/1000),[8,13]),((-93/1000),[9,12]),((-59107/250000),[12]),((93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,0,2,false⟩,74,423,394,31,0,6,11⟩,[((-150713/1000000),[1,2]),((828503324403/1000000000000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,2,8,false⟩,74,423,394,31,0,32,38⟩,[((150713/1000000),[1,2]),((-828503324403/1000000000000),[1,7]),((584790324403/1000000000000),[1,11]),((93/1000),[1,13]),((-150713/1000000),[2,10]),((-828503324403/1000000000000),[6,11]),((828503324403/1000000000000),[7,10]),((-93/1000),[10,13]),((150713/1000000),[11]),((93/1000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,7,9,false⟩,74,423,394,31,388,385,0⟩,[((15086261207084529/200000000000000000),[]),((-163327/500000),[1,9]),((163327/500000),[1,13]),((150713/1000000),[2,8]),((-150713/1000000),[2,12]),((828503324403/1000000000000),[6,9]),((-828503324403/1000000000000),[6,13]),((-828503324403/1000000000000),[7,8]),((828503324403/1000000000000),[7,12]),((351136324403/1000000000000),[8,13]),((-150713/1000000),[9]),((-351136324403/1000000000000),[9,12]),((150713/1000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,74,362,388,422,0,1,5⟩,[((-23932371169479/1000000000000000),[]),((-18939/125000),[0]),((-13709/125000),[0,1]),((828503324403/1000000000000),[0,8]),((-154991/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,1,4,false⟩,74,362,388,422,67,70,26⟩,[((154268845663382091/500000000000000000),[]),((-18939/125000),[0]),((-13709/125000),[0,1]),((-257337324403/1000000000000),[0,3]),((828503324403/1000000000000),[0,8]),((-154991/500000),[0,12]),((13709/125000),[1]),((-18939/125000),[2,3]),((828503324403/1000000000000),[3,9]),((-154991/500000),[3,13]),((-828503324403/1000000000000),[8]),((154991/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),6,1,2,true⟩,77,434,394,336,0,68,69⟩,[((318987998782135025517/1953125000000000000000),[]),((2041190397/3906250000),[0,1]),((-750074943/976562500),[0,6]),((150713/1000000),[0,10]),((94819/1000000),[0,12]),((-750074943/976562500),[1,7]),((150713/1000000),[1,11]),((94819/1000000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),6,4,9,true⟩,77,434,394,336,76,82,0⟩,[((867393444757863/7812500000000000),[]),((149289/500000),[1]),((-149289/500000),[1,13]),((750074943/976562500),[3,7]),((-150713/1000000),[3,11]),((-4981027213/15625000000),[3,13]),((-750074943/976562500),[6]),((750074943/976562500),[6,13]),((-750074943/976562500),[7,12]),((150713/1000000),[10]),((-150713/1000000),[10,13]),((150713/1000000),[11,12]),((4981027213/15625000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),6,7,9,false⟩,77,434,394,336,388,387,0⟩,[((43097850102639/781250000000000),[]),((-149289/500000),[1,9]),((149289/500000),[1,13]),((750074943/976562500),[6,9]),((-750074943/976562500),[6,13]),((-750074943/976562500),[7,8]),((750074943/976562500),[7,12]),((150713/1000000),[8,11]),((4981027213/15625000000),[8,13]),((-150713/1000000),[9,10]),((-4981027213/15625000000),[9,12]),((150713/1000000),[10,13]),((-150713/1000000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),7,2,6,false⟩,77,53,388,432,0,433,394⟩,[((1108819385286481/15625000000000000),[]),((4940120963/15625000000),[1,7]),((-750074943/976562500),[1,9]),((18939/125000),[1,11]),((300397/1000000),[1,13]),((750074943/976562500),[6,9]),((-18939/125000),[6,11]),((-300397/1000000),[6,13]),((-750074943/976562500),[7,8]),((18939/125000),[7,10]),((300397/1000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,5),7,2,8,false⟩,79,371,42,362,32,38,295⟩,[((-19862821778493/500000000000000),[]),((120743/1000000),[1,2]),((13709/125000),[1,5]),((-375286228801/500000000000),[1,9]),((213578728801/500000000000),[1,11]),((93/1000),[1,13]),((-120743/1000000),[2,10]),((13709/125000),[4,11]),((-13709/125000),[5,10]),((-375286228801/500000000000),[8,11]),((375286228801/500000000000),[9,10]),((-93/1000),[10,13]),((120743/1000000),[11]),((93/1000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,6),7,0,1,true⟩,401,51,421,362,1,5,406⟩,[((-24006741/1000000000),[]),((-93/1000),[0]),((-13709/125000),[0,6]),((584791/1000000),[0,8]),((-61991/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(3,9,6),7,2,8,false⟩,401,51,421,362,32,38,336⟩,[((-24006741/1000000000),[]),((93/1000),[1,2]),((13709/125000),[1,7]),((-584791/1000000),[1,9]),((258137/1000000),[1,11]),((61991/500000),[1,13]),((-93/1000),[2,10]),((13709/125000),[6,11]),((-13709/125000),[7,10]),((-584791/1000000),[8,11]),((584791/1000000),[9,10]),((-61991/500000),[10,13]),((93/1000),[11]),((61991/500000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(4,9,6),7,0,2,false⟩,374,51,46,49,7,11,9⟩,[((-11376783/1000000000),[]),((-93/1000),[1]),((-93/1000),[1,7]),((401331/1000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(6,8,9),7,0,1,true⟩,411,53,51,431,406,4,5⟩,[((-4090419/200000000),[]),((-93/1000),[0,6]),((518493/1000000),[0,8]),((-93/1000),[0,10]),((-56289/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(6,8,9),7,6,8,false⟩,411,53,51,431,0,0,434⟩,[((-518493/1000000),[6,9]),((81183/200000),[6,11]),((56289/500000),[6,13]),((518493/1000000),[7,8]),((-81183/200000),[7,10]),((-56289/500000),[7,12]),((-518493/1000000),[8,11]),((518493/1000000),[9,10]),((-56289/500000),[10,13]),((56289/500000),[11,12])]⟩,
   ⟨.endpoint (2,4,8) false 75,[((2324012589/3906250000),[]),(1,[1]),((-1),[1,11]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.endpoint (3,4,9) true 78,[((-717294660789/1000000000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.elementary 4,[((-93/1000),[]),((-1),[0,0,3]),(1,[0,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,9) true 33,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 31,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 388,[((-18939/125000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 38,[((-347/500),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,6,7) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 336,[((-94819/1000000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 394,[((-150713/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,9) false 362,[((-13709/125000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 43,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 49,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 46,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 48,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 382,[((-29217/125000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,1,2) false 0,[((-279/1000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (7,8,9) true 53,[((-93/1000),[]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (6,7,9) true 51,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) true 434,[((-149289/500000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,6,8,3,4) true true (.original (.scalar 420)),[((1023/1000),[2,6]),((-1023/1000),[2,8]),((717499/1000000),[3,7]),((-717499/1000000),[3,9]),((-717499/1000000),[6]),((-305501/1000000),[6,9]),((-1023/1000),[7]),((305501/1000000),[7,8]),((717499/1000000),[8]),((1023/1000),[9])]⟩,
   ⟨.pentagon (1,6,8,3,9) true true (.original (.scalar 71)),[((1023/1000),[0]),((-470119/1000000),[0,6]),((-552881/1000000),[0,12]),((1023/1000),[2,6]),((-552881/1000000),[6,13]),((-1023/1000),[7]),((552881/1000000),[7,12])]⟩,
   ⟨.pentagon (4,9,1,6,8) true false (.original (.scalar 82)),[((-132203401499/200000000000),[3,7]),((132203401499/200000000000),[3,11]),((132203401499/200000000000),[6]),((72396598501/200000000000),[6,11]),((-1023/1000),[6,13]),((-72396598501/200000000000),[7,10]),((1023/1000),[7,12]),((-132203401499/200000000000),[10]),((1023/1000),[10,13]),((-1023/1000),[11,12])]⟩,
   ⟨.relation (.quad (0,2,3,9) [5,6,7] false) true,[((-93/91),[]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,2,3) [6] false) true,[((-449/1000),[]),(1,[0]),((-1),[0,4]),(1,[1,2]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.quadSupport (3,4,1,6) false (.original (.scalar 70)) [7] (.opposite [] [7] (149/20)),[((-222731/1000000),[]),((13857/20000),[0]),((-13857/20000),[0,6]),((222731/1000000),[2,3]),((470119/1000000),[2,6]),((-222731/1000000),[3,7]),((222731/1000000),[6]),((-470119/1000000),[7])]⟩,
   ⟨.quadSupport (9,1,6,8) false (.original (.scalar 429)) [7] (.opposite [7] [] (149/20)),[((14931/50000),[0,10]),((-14931/50000),[0,12]),((13857/20000),[6,11]),((-13857/20000),[6,13]),((-13857/20000),[7,10]),((13857/20000),[7,12]),((39423/100000),[10,13]),((-39423/100000),[11,12])]⟩,
   ⟨.quadSupport (2,8,4,9) false (.original (.scalar 75)) [6,7] (.standard 1),[((53103/62500),[1]),((-994924911/3906250000),[1,11]),((-2324012589/3906250000),[1,13]),((53103/62500),[3,13]),((-994924911/3906250000),[10,13]),((994924911/3906250000),[11,12]),((-53103/62500),[12])]⟩,
   ⟨.quadSupport (3,9,6,8) true (.original (.scalar 101)) [7] (.opposite [] [7] (149/20)),[((-301051/1000000),[2,6]),((301051/1000000),[2,12]),((13857/20000),[6,11]),((-391799/1000000),[6,13]),((301051/1000000),[7]),((-13857/20000),[7,10]),((391799/1000000),[7,12]),((13857/20000),[10,13]),((-13857/20000),[11,12]),((-301051/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (7,0,2,8) [6] true (.opposite [6] [] (149/20)),(0,7,8),(0,2,7),(2,7,8),false,true,false,(13857/20000),416,382⟩,[((-3704978553/25000000000),[]),((-11761/200000),[1,9]),((13857/20000),[1,11]),((-29217/125000),[8,11]),((29217/125000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,8,9,1) [7] true (.standard 0),(1,6,8),(6,8,9),(1,6,9),true,true,true,(2697/5000),410,434⟩,[((-34973486163/250000000000),[]),((-149289/500000),[0,6]),((-120411/500000),[0,10]),((2697/5000),[0,12]),((3558/15625),[6,11]),((35433/500000),[6,13]),((-3558/15625),[7,10]),((-35433/500000),[7,12]),((234267/500000),[10,13]),((-234267/500000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,3,7) [6] true (.opposite [6] [] (149/20)),(2,7,8),(2,3,8),(2,3,7),false,false,true,(13857/20000),432,73⟩,[((-4830671844628161/62500000000000000),[]),((392453/1000000),[1,2]),((-16080959013/62500000000),[1,9]),((-8447353487/62500000000),[1,11]),((-13857/20000),[2,8]),((300397/1000000),[2,10]),((27222165987/62500000000),[8,11]),((13857/20000),[9]),((-27222165987/62500000000),[9,10]),((-300397/1000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,3,7,2) [6] true (.opposite [6] [6] 12),(2,3,8),(3,7,8),(2,7,8),false,true,false,(279/250),73,255⟩,[((-13331115021777/500000000000000),[]),((8099/8000),[1,2]),((-279/250),[1,9]),((829/8000),[1,11]),((-16080959013/62500000000),[2,8]),((-47192478487/62500000000),[2,10]),((-53669040987/62500000000),[8,11]),((16080959013/62500000000),[9]),((53669040987/62500000000),[9,10]),((47192478487/62500000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,8,3) [6,7] true (.standard 2),(2,3,9),(2,8,9),(3,8,9),true,true,false,(897/1000),74,38⟩,[((-287490653567841/500000000000000),[]),((-203/1000),[1,2]),((828503324403/1000000000000),[1,11]),((-625503324403/1000000000000),[1,13]),((897/1000),[2,10]),((-347/500),[2,12]),((-68496675597/1000000000000),[10,13]),((-897/1000),[11]),((68496675597/1000000000000),[11,12]),((347/500),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (7,5,2,8) [6] true (.opposite [6] [] (149/20)),(5,7,8),(2,5,7),(2,7,8),false,false,false,(13857/20000),327,405⟩,[((-2821942557/62500000000),[]),((-7191/62500),[1,5]),((-288897/500000),[1,9]),((13857/20000),[1,11]),((185367/1000000),[4,9]),((-300423/1000000),[4,11]),((-185367/1000000),[5,8]),((300423/1000000),[5,10]),((-392427/1000000),[8,11]),((392427/1000000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (9,1,0,2,6) true,(1,6,9),(2,6,9),(1,2,9),true,true,true,(1023/1000),412,435⟩,[((-268617459/6250000000),[]),((-1023/1000),[0,1]),((2026/3125),[0,6]),((9367/25000),[0,12]),((28677/250000),[1,7]),((227073/250000),[1,13]),((-133403/250000),[6,13]),((133403/250000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (8,3,4,1,0) true,(0,3,8),(0,1,8),(1,3,8),false,false,false,(1023/1000),62,4⟩,[((-54268613226080847/250000000000000000),[]),((1023/1000),[0]),((-145139/250000),[0,10]),((490625825877/1000000000000),[2,10]),((-490625825877/1000000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,9) true,(0,2,9),(0,7,9),(0,2,7),true,true,true,(1023/1000),11,419⟩,[((-18468375421/100000000000),[]),((1023/1000),[1,9]),((-53033/100000),[1,13]),((374863/1000000),[8,13]),((-374863/1000000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,1,5,2) true,(2,4,9),(2,4,5),(4,5,9),true,true,false,(1023/1000),402,109⟩,[((-29327231759/250000000000),[]),((-290637/1000000),[1]),((-59161/250000),[1,5]),((527281/1000000),[1,13]),((-196589/250000),[3,5]),((495719/1000000),[3,13]),((196589/250000),[4]),((-1023/1000),[4,13]),((1023/1000),[5,12]),((-495719/1000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,3,4,9,1) true,(1,3,6),(1,6,9),(3,6,9),false,true,false,(1023/1000),409,412⟩,[((-996554427/15625000000),[]),((-227073/250000),[0]),((88069/250000),[0,6]),((34751/62500),[0,12]),((28677/250000),[2,6]),((-1023/1000),[2,12]),((-58373/125000),[6,13]),((-28677/250000),[7]),((58373/125000),[7,12]),((1023/1000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,8,3,9,1) true,(1,6,8),(1,6,9),(6,8,9),true,true,true,(1023/1000),410,412⟩,[((-6718074759/125000000000),[]),((219879/500000),[0,6]),((-227073/250000),[0,10]),((234267/500000),[0,12]),((28677/250000),[6,11]),((-277233/500000),[6,13]),((-28677/250000),[7,10]),((277233/500000),[7,12]),((1023/1000),[10,13]),((-1023/1000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,8,3,4,9) true,(6,8,9),(4,6,9),(4,6,8),true,false,true,(1023/1000),411,48⟩,[((-144659547/1000000000),[]),((504507/1000000),[3,7]),((-1023/1000),[3,11]),((518493/1000000),[3,13]),((-504507/1000000),[6]),((279/1000),[6,11]),((225507/1000000),[6,13]),((-279/1000),[7,10]),((-225507/1000000),[7,12]),((1023/1000),[10]),((-93/125),[10,13]),((93/125),[11,12]),((-518493/1000000),[12])]⟩]

def polynomialsRootpppppmmp : List Polynomial := factorsRootpppppmmp.map PhysicalFactor.polynomial

theorem factorsRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : ∀ p ∈ polynomialsRootpppppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppmmp_sound S hp) (signsRootpppppmmp_sound S hp) (recordsRootpppppmmp_sound S hp)
  decide +kernel

def midRootpppppmmp : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((198303/500000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(507593/1000000)),((7133/20000),(197451/250000)),((37733/200000),(30209/62500)),((67223/250000),(45441/62500)),((329273/1000000),(84243/100000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

def boxRootpppppmmp : Box := [((28113/50000),(812403/1000000)),((104617/250000),(305097/500000)),((28113/50000),(812403/1000000)),((403749/1000000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(484579/1000000)),((477793/1000000),(777737/1000000)),((25029/125000),(96049/200000)),((40647/125000),(74131/125000)),((105359/200000),(812397/1000000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

def cutsRootpppppmmp : List Cut := [
   ⟨45,9,true,(383051/1000000)⟩,
   ⟨37,6,true,(422243/1000000)⟩,
   ⟨33,8,true,(74653/250000)⟩,
   ⟨42,8,false,(42883/62500)⟩,
   ⟨35,6,true,(459819/1000000)⟩,
   ⟨39,9,false,(420523/500000)⟩,
   ⟨68,2,true,(28113/50000)⟩,
   ⟨72,9,true,(193941/500000)⟩,
   ⟨73,5,false,(484579/1000000)⟩,
   ⟨29,0,true,(28113/50000)⟩,
   ⟨7,9,true,(215699/500000)⟩,
   ⟨11,7,true,(25029/125000)⟩,
   ⟨14,8,true,(79163/250000)⟩,
   ⟨21,8,true,(64013/200000)⟩,
   ⟨23,9,true,(105359/200000)⟩,
   ⟨24,8,true,(321961/1000000)⟩,
   ⟨43,3,true,(80293/200000)⟩,
   ⟨32,6,false,(155977/200000)⟩,
   ⟨41,9,false,(831909/1000000)⟩,
   ⟨42,8,false,(594313/1000000)⟩,
   ⟨35,6,true,(474187/1000000)⟩,
   ⟨21,8,true,(8069/25000)⟩,
   ⟨24,8,true,(162269/500000)⟩,
   ⟨43,3,true,(25209/62500)⟩,
   ⟨43,7,false,(96159/200000)⟩,
   ⟨32,6,false,(389059/500000)⟩,
   ⟨41,9,false,(812397/1000000)⟩,
   ⟨42,8,false,(148317/250000)⟩,
   ⟨35,6,true,(238677/500000)⟩,
   ⟨24,8,true,(162553/500000)⟩,
   ⟨43,3,true,(403679/1000000)⟩,
   ⟨43,7,false,(480341/1000000)⟩,
   ⟨32,6,false,(777803/1000000)⟩,
   ⟨42,8,false,(593081/1000000)⟩,
   ⟨35,6,true,(238871/500000)⟩,
   ⟨24,8,true,(40647/125000)⟩,
   ⟨43,3,true,(403739/1000000)⟩,
   ⟨43,7,false,(24013/50000)⟩,
   ⟨32,6,false,(777747/1000000)⟩,
   ⟨42,8,false,(74131/125000)⟩,
   ⟨35,6,true,(477793/1000000)⟩,
   ⟨43,3,true,(403749/1000000)⟩,
   ⟨43,7,false,(96049/200000)⟩,
   ⟨32,6,false,(777737/1000000)⟩]

theorem midRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : midRootpppppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : boxRootpppppmmp.Holds x := by
  have hb := midRootpppppmmp_sound S hp
  have hf := factorsRootpppppmmp_sound S hp
  have b0 : Box.Holds [((28113/50000),(812403/1000000)),((104617/250000),(305097/500000)),((28113/50000),(812403/1000000)),((403679/1000000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(484579/1000000)),((238677/500000),(389059/500000)),((25029/125000),(480341/1000000)),((162553/500000),(148317/250000)),((105359/200000),(812397/1000000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((28113/50000),(812403/1000000)),((104617/250000),(305097/500000)),((28113/50000),(812403/1000000)),((403749/1000000),(305097/500000)),((114467/1000000),(5957/15625)),((76203/500000),(484579/1000000)),((477793/1000000),(777737/1000000)),((25029/125000),(96049/200000)),((40647/125000),(74131/125000)),((105359/200000),(812397/1000000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppppmmp.drop 32).take 12) (by decide +kernel)
  exact b1

def combinationRootpppppmmp : Combination := ⟨[.coordinate 12 true,.coordinate 0 false,.coordinate 2 false,.coordinate 13 false,.coordinate 0 true,.coordinate 10 true,.physical 53,.coordinate 1 false,.coordinate 3 false,.coordinate 10 false,.physical 52,.coordinate 1 true,.coordinate 7 true,.coordinate 8 true,.coordinate 12 false,.coordinate 2 true,.coordinate 6 false,.coordinate 7 false,.coordinate 8 false,.coordinate 3 true,.coordinate 6 true,.coordinate 9 false,.coordinate 13 true,.coordinate 11 false,.coordinate 9 true,.physical 51,.coordinate 11 true,.physical 46,.physical 47,.physical 26,.physical 34,.physical 31,.physical 38,.physical 27,.physical 44,.physical 36,.physical 40,.physical 32,.physical 41,.physical 49,.physical 48,.physical 42,.physical 35,.physical 50,.physical 28,.physical 0,.physical 57,.physical 1,.physical 2,.physical 64,.physical 58,.physical 59,.physical 60,.physical 61,.physical 65,.physical 3,.physical 66,.physical 67,.physical 4,.physical 62,.physical 69,.physical 63,.physical 70,.physical 71,.physical 74,.physical 75,.physical 76,.physical 30,.physical 5,.physical 6,.physical 8,.physical 9,.physical 10,.physical 12,.physical 13,.physical 15,.physical 16,.physical 17,.physical 18,.physical 19,.physical 20,.physical 22,.physical 25,.physical 55,.physical 56,.physical 54],
   [(22,[0,1]),
    (7,[2,3]),
    (2,[4,5,6]),
    (4,[4,6,7]),
    (31,[4,8,9]),
    (2,[4,9,10]),
    (29,[6,11,12]),
    (146,[6,11,13]),
    (5,[1,3,11]),
    (30,[3,8,11]),
    (35,[3,11,14]),
    (4,[6,11,14]),
    (64,[0,1,15]),
    (6,[9,15,16]),
    (8,[9,15,17]),
    (3,[9,15,18]),
    (95,[3,5,19]),
    (36,[1,3,19]),
    (18,[2,3,19]),
    (52,[13,20,21]),
    (10,[3,20,22]),
    (13,[1,2,20]),
    (50,[7,20,23]),
    (78,[6,18,20]),
    (6,[6,9,20]),
    (60,[12,24,25]),
    (20,[7,12,23]),
    (59,[2,12,25]),
    (21,[8,12,23]),
    (15,[6,9,12]),
    (21,[6,12,14]),
    (40,[6,13,13]),
    (16,[0,13,17]),
    (41,[7,13,21]),
    (8,[7,13,23]),
    (127,[8,13,21]),
    (67,[3,13,16]),
    (155,[6,13,16]),
    (117,[3,13,18]),
    (1,[6,9,13]),
    (48,[0,7,24]),
    (51,[0,16,24]),
    (117,[0,18,24]),
    (98,[22,24,25]),
    (7,[7,8,24]),
    (3,[8,24,25]),
    (26,[16,24,25]),
    (104,[21,24,25]),
    (70,[9,14,24]),
    (97,[9,24,25]),
    (75,[14,24,25]),
    (10,[10,24,25]),
    (289,[0,1,5]),
    (50,[5,22,25]),
    (1,[1,3,5]),
    (84,[2,5,25]),
    (3,[5,17,25]),
    (14,[0,1,26]),
    (18,[0,17,26]),
    (57,[0,18,26]),
    (17,[0,0,17]),
    (6,[0,0,23]),
    (17,[0,22,25]),
    (24,[0,1,1]),
    (25,[0,1,8]),
    (231,[0,1,16]),
    (281,[0,1,17]),
    (243,[0,1,18]),
    (13,[0,1,25]),
    (121,[0,2,18]),
    (17,[0,3,16]),
    (22,[0,3,17]),
    (134,[7,9,22]),
    (23,[3,7,22]),
    (14,[7,22,25]),
    (223,[16,22,25]),
    (18,[9,17,22]),
    (188,[17,22,25]),
    (55,[18,22,25]),
    (6,[9,14,22]),
    (42,[1,7,8]),
    (8,[1,7,17]),
    (30,[1,2,25]),
    (35,[1,8,17]),
    (2,[1,8,25]),
    (8,[1,3,16]),
    (6,[1,21,25]),
    (7,[1,10,25]),
    (26,[2,7,17]),
    (34,[3,7,16]),
    (29,[7,9,17]),
    (89,[3,7,18]),
    (18,[7,9,21]),
    (16,[2,8,16]),
    (100,[2,8,18]),
    (241,[2,16,25]),
    (8,[2,9,14]),
    (12,[3,3,16]),
    (157,[17,21,25]),
    (15,[9,10,17]),
    (45,[14,17,25]),
    (24,[10,17,25]),
    (13,[3,9,18]),
    (108,[18,23,25]),
    (76,[3,14,18]),
    (54,[14,23,25]),
    (2,[10,23,25]),
    (32,[6,27]),
    (94,[15,28]),
    (18,[19,28]),
    (251,[5,28]),
    (12,[26,28]),
    (1,[22,28]),
    (231,[16,28]),
    (233,[17,28]),
    (236,[18,28]),
    (17,[14,28]),
    (10,[3,29]),
    (52,[0,30]),
    (353,[16,30]),
    (18,[17,30]),
    (121,[18,30]),
    (42,[9,31]),
    (4,[32]),
    (4,[11,32]),
    (12,[1,32]),
    (370,[16,32]),
    (115,[18,32]),
    (160,[9,33]),
    (1,[25,33]),
    (19,[34]),
    (47,[5,34]),
    (2,[26,34]),
    (17,[0,34]),
    (24,[1,34]),
    (21,[7,34]),
    (18,[2,34]),
    (27,[17,34]),
    (7,[18,34]),
    (2,[6,35]),
    (71,[36]),
    (2,[4,36]),
    (226,[11,36]),
    (80,[19,36]),
    (105,[13,36]),
    (2,[5,36]),
    (370,[14,36]),
    (33,[37]),
    (11,[4,37]),
    (10,[11,37]),
    (40,[19,37]),
    (128,[13,37]),
    (113,[24,37]),
    (2,[26,37]),
    (192,[20,38]),
    (125,[39]),
    (64,[11,39]),
    (75,[19,39]),
    (500,[5,39]),
    (60,[22,39]),
    (115,[18,39]),
    (77,[40]),
    (46,[11,40]),
    (9,[22,40]),
    (76,[14,40]),
    (29,[41]),
    (22,[5,41]),
    (98,[22,41]),
    (5,[7,41]),
    (167,[18,41]),
    (104,[21,41]),
    (16,[10,41]),
    (48,[42]),
    (113,[15,42]),
    (49,[19,42]),
    (351,[5,42]),
    (165,[22,42]),
    (104,[21,42]),
    (141,[14,42]),
    (16,[10,42]),
    (17,[0,43]),
    (66,[44]),
    (20,[6,45]),
    (9,[9,46]),
    (94,[25,47]),
    (58,[25,48]),
    (11,[25,49]),
    (1,[9,50]),
    (14,[9,51]),
    (2,[9,52]),
    (3,[9,53]),
    (51,[25,54]),
    (17,[3,55]),
    (87,[9,56]),
    (4,[3,56]),
    (31,[9,57]),
    (1,[3,58]),
    (21,[3,59]),
    (5,[9,60]),
    (1,[3,60]),
    (41,[25,61]),
    (15,[25,62]),
    (1,[9,63]),
    (11,[25,64]),
    (4,[25,65]),
    (9,[8,66]),
    (35,[1,67]),
    (2,[9,68]),
    (48,[11,69]),
    (118,[12,69]),
    (41,[13,69]),
    (426,[13,70]),
    (18,[13,71]),
    (32,[9,72]),
    (127,[13,73]),
    (1000,[9,74]),
    (9,[25,75]),
    (10,[3,76]),
    (55,[3,77]),
    (159,[3,78]),
    (6,[3,79]),
    (13,[9,80]),
    (6,[3,80]),
    (7,[3,81]),
    (79,[25,82]),
    (8,[9,83]),
    (13,[25,84]),
    (6,[25,85])]⟩

theorem terminalRootpppppmmp_checked : combinationRootpppppmmp.check polynomialsRootpppppmmp boxRootpppppmmp = true := by decide +kernel

theorem caseRootpppppmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppppmmp) : False :=
  Combination.false_of_check (boxRootpppppmmp_sound S hp) (factorsRootpppppmmp_sound S hp) terminalRootpppppmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
