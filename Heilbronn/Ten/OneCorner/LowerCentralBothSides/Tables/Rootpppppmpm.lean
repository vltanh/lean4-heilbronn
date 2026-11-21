module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppppmp

/-! Exact signed and affine deductions for rootpppppmpm. -/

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

def pathRootpppppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) false,Bracket.fact (4,6,7) true,Bracket.fact (2,6,7) false]

def inputRootpppppmpm : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(365327/1000000)),((76203/500000),(507593/1000000)),((40339/125000),(197451/250000)),((37733/200000),(18149/31250)),((214641/500000),(197451/250000)),((103203/250000),(195119/250000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

theorem inputRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : inputRootpppppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmpm) (by decide +kernel) hp))) (boxRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpppppmpm : List SignStep := [
   .box (0,4,6) false (494830453/15625000000),
   .box (0,4,7) false (5869971543/125000000000),
   .box (0,5,8) false (41530515681/500000000000),
   .box (0,5,9) true (19492917159/1000000000000),
   .box (0,6,9) true (-18126934307/125000000000),
   .box (0,7,9) true (-95520871229/500000000000),
   .box (1,3,5) false (-1393/62500),
   .box (1,3,6) false (50887/1000000),
   .box (1,4,5) false (-62130458261/1000000000000),
   .box (1,5,7) true (33200629347/1000000000000),
   .box (1,5,8) true (18893493199/500000000000),
   .box (2,3,5) true (-116787372213/1000000000000),
   .box (2,4,5) true (-7537774461/250000000000),
   .box (2,5,7) false (-2313592797/250000000000),
   .box (3,5,9) false (-2932143247/12500000000),
   .box (3,6,9) false (-5395923697/200000000000),
   .box (4,5,8) true (-250072988317/1000000000000),
   .box (4,6,8) true (7691501709/250000000000),
   .box (5,7,9) true (21582587/50000000000),
   .box (5,8,9) true (-4252548473/25000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (59530221543/125000000000) .box,
   .capacity ⟨(3,7,8),[],5,Bracket.fact (7,8,5) false⟩ true (31563844349/125000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) true),
   .plucker ⟨7,0,2,3,5⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨7,0,2,3,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨8,2,6,7,9⟩ (Bracket.fact (8,6,9) false)]

def tableRootpppppmpm : List SFact := conclusions (initial ++ pathRootpppppmpm) traceRootpppppmpm

theorem signsRootpppppmpm_checked :
    replaySigns inputRootpppppmpm (initial ++ pathRootpppppmpm) traceRootpppppmpm = some tableRootpppppmpm := by decide +kernel

theorem signsRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : AllHold (SFact.Holds V) tableRootpppppmpm :=
  S.stage_signs hp (inputRootpppppmpm_sound S hp) signsRootpppppmpm_checked

def seedsRootpppppmpm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(529881/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(55434560577/250000000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.floor (0,2,8) true,(38704000703/250000000000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,4) true,(252138281909/500000000000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨139,true,(146727/1000000)⟩ 2,(146727/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.ancestor ⟨237,true,(67407/500000)⟩ 3,(67407/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨278,true,(140439/1000000)⟩ 4,(140439/1000000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.ancestor ⟨379,true,(27697/250000)⟩ 5,(27697/250000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 6,(59437/500000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.ancestor ⟨569,true,(54703/500000)⟩ 7,(54703/500000)),
   (.ancestor ⟨578,true,(110281/1000000)⟩ 8,(110281/1000000)),
   (.ancestor ⟨679,true,(20957/200000)⟩ 9,(20957/200000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(247861718091/500000000000)),
   (.cap (0,1,3) false .box,(812403/1000000)),
   (.cap (0,1,9) false .box,(95532905979/500000000000)),
   (.cap (0,2,3) true .box,(247861718091/500000000000)),
   (.cap (0,2,7) true .box,(59530221543/125000000000)),
   (.cap (0,2,8) true .box,(731317509/1953125000)),
   (.cap (0,2,9) true .box,(305097/500000)),
   (.cap (0,3,9) true .box,(939346111573/1000000000000)),
   (.cap (0,4,9) true .box,(495727/1000000)),
   (.cap (0,8,9) true .box,(957651903147/1000000000000)),
   (.cap (1,2,3) true .box,(812403/1000000)),
   (.cap (1,2,9) true .box,(12858887061/31250000000)),
   (.cap (2,3,4) true .box,(154581839169/250000000000)),
   (.cap (2,3,9) true .box,(828503324403/1000000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,4,9) true .box,(495727/1000000)),
   (.cap (2,5,8) false .box,(251028373711/500000000000)),
   (.cap (2,8,9) true .box,(750074943/976562500)),
   (.cap (3,5,9) false .box,(375286228801/500000000000)),
   (.cap (4,8,9) false .box,(72396598501/200000000000)),
   (.cap (5,8,9) true .box,(375286228801/500000000000))]

def ancestorsRootpppppmpm : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootpppppmp 74,
   recordAt recordsRootpppppmp 88,
   recordAt recordsRootpppppmp 82,
   recordAt recordsRootpppppmp 87,
   recordAt recordsGlobalFinal 140,
   recordAt recordsRootpppppmp 70,
   recordAt recordsRootpppppmp 77,
   recordAt recordsRootpppppmp 52]

theorem seedsRootpppppmpm_checked :
    (seedsRootpppppmpm.all (fun (b,v) => b.check inputRootpppppmpm tableRootpppppmpm ancestorsRootpppppmpm v)) = true := by decide +kernel

theorem ancestorsRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : RecordsHold A ancestorsRootpppppmpm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmpm) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 74
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 88
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 82
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 87
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppppmpm) (by decide +kernel) hp)) 140
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 70
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 77
  · exact S.area_record (recordsRootpppppmp_sound S (scope_sound (earlier := pathRootpppppmp) (later := pathRootpppppmpm) (by decide +kernel) hp)) 52

def stepsRootpppppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [52,30,15],⟨26,false,(145121/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [55,40,9],⟨79,false,(735559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,44],⟨69,true,(147703/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,46],⟨279,true,(58157/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,72,47],⟨278,false,(96073/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,32,47],⟨279,false,(267319/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,9⟩)) [9,14,11,13,70],⟨35,true,(99503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [30,7,31,5,74],⟨26,true,(113739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [25,31,27,30,74],⟨236,true,(144171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,7,8,9⟩)) [25,33,26,72,61],⟨278,true,(4549/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [78,31,33,30,74],⟨268,true,(73021/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,5,7,9⟩)) [40,75,37,11,66],⟨37,true,(100677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,71,31,15,69],⟨679,true,(124453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,5,8,9⟩)) [72,45,29,47,73],⟨579,true,(75483/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,3,4,9⟩)) [26,42,33,34,62],⟨389,true,(124067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [27,2,18,7,55],⟨129,true,(127263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [27,19,35,84,63],⟨139,true,(154071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [33,19,42,84,63],⟨189,true,(160713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [27,47,72,83,65],⟨379,true,(131001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 7 8)) [80,33,39,7,10,72,61],⟨78,true,(45367/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 9)) [27,20,85,28,84,36,58],⟨569,true,(111651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [24,47,37,33,29,83,68],⟨237,true,(166677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,76,15],⟨27,true,(299739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,8,9))) [33,53,7],⟨89,true,(173607/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [14,12,89],⟨69,true,(297651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,82],⟨79,true,(168483/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [88,57,47],⟨79,false,(42699/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [61,77,31],⟨369,false,(591333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,81],⟨279,true,(310453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,79,31],⟨689,false,(105807/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [97,65,47],⟨278,false,(22789/62500)⟩⟩,
   ⟨.support (.pentagon (0,7,3,8,2) false) [91,53],⟨78,true,(190029/1000000)⟩⟩,
   ⟨.support (.pentagon (5,7,3,8,2) false) [29,64],⟨578,true,(5683/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [48,16,4,1,51,58],⟨235,false,(300291/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,4,1,93,22,31],⟨569,true,(131393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [48,16,4,1,94,23,97],⟨579,true,(44891/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [52,30,15,76,54,95],⟨69,false,(3347/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,2,8,true⟩) [52,30,15,76,53,99],⟨268,false,(298973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [52,30,15,76,94,97],⟨679,true,(126427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [105,103,14,12,55,96],⟨359,false,(35789/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [105,103,14,12,57,98],⟨589,false,(716909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [95,104,14,13,100,92],⟨58,true,(60199/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,2,9,false⟩) [57,47,94,100,7,65],⟨279,false,(15771/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [57,47,94,100,8,34,35],⟨347,true,(6647/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [102,36,28,77,84,85,21],⟨169,true,(53881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,8,false⟩) [61,87,97,90,26,33],⟨278,true,(87233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,87,97,90,61],⟨379,false,(175687/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [111,107,31,30,91,7],⟨26,true,(62157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [111,107,31,30,90,27],⟨236,true,(158603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,8,false⟩) [111,107,31,30,114,33],⟨268,true,(160039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [111,107,31,30,61,115],⟨369,false,(9186/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,97,114,53,54],⟨27,false,(220509/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [65,47,97,114,27,83],⟨379,true,(134177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [108,104,121,37,10,110,92],⟨78,true,(204129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [119,107,121,38,26,118,33],⟨278,true,(203371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,116,15],⟨27,true,(155157/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [120,30,15],⟨26,false,(127509/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,103],⟨69,true,(317393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,122,47],⟨79,false,(660523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [117,28,36],⟨235,true,(344603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,107],⟨279,true,(312427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,123,47],⟨279,false,(235853/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [112,38,41],⟨346,true,(15947/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 7)) [47,101,104],⟨589,true,(414639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [124,14,7,13,127],⟨25,true,(96471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,5,7,8,9⟩)) [122,14,92,13,127],⟨58,true,(63257/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [30,7,31,124,130],⟨26,true,(135087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [90,31,27,30,130],⟨236,true,(21211/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [123,31,33,30,130],⟨268,true,(88461/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,126,31,15,125],⟨679,true,(74831/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [33,2,86,7,57],⟨129,true,(26061/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [27,19,35,139,63],⟨139,true,(77321/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [33,19,42,139,63],⟨189,true,(161443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,7,8⟩)) [27,47,129,83,65],⟨379,true,(4203/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [6,21,33,1,92,16,54],⟨158,true,(117603/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 5 7 8 9)) [101,31,47,28,132,30,106],⟨579,true,(202103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 8 9)) [26,144,83,29,33,37,61],⟨578,true,(142367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,138,83,30,33,38,61],⟨678,true,(27157/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [128,47,37,33,29,83,109],⟨237,true,(91507/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,135,15],⟨27,true,(321087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,144],⟨79,true,(388103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [61,136,31],⟨369,false,(70727/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,138],⟨279,true,(167831/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,137,31],⟨689,false,(99631/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [151,65,47],⟨278,false,(67883/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,145,144],⟨589,true,(43747/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,146,138],⟨689,true,(35129/100000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,130],⟨259,true,(9397/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,133,1,126,113,31],⟨569,true,(137969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [120,30,15,135,54,127],⟨69,false,(255311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,2,8,true⟩) [120,30,15,135,53,153],⟨268,false,(284749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [120,30,15,135,149,151],⟨679,true,(9539/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [158,157,14,12,55,150],⟨359,false,(700231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [158,157,14,12,57,152],⟨589,false,(349773/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,154,14,134,51,26,61],⟨235,false,(117399/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [163,36,28,136,139,140,21],⟨169,true,(27169/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,142,151,147,61],⟨379,false,(77457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [130,160,31,30,148,7],⟨26,true,(137211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [130,160,31,30,147,27],⟨236,true,(172909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [130,160,31,30,61,165],⟨369,false,(562899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,155,31,137,16,143,21],⟨156,true,(55109/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,151,123,53,54],⟨27,false,(433281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,151,123,3,10,55],⟨37,false,(319697/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,151,123,26,61],⟨237,false,(13019/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,3,9,false⟩) [65,47,151,123,27,83],⟨379,true,(138249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,5,9,true⟩) [65,47,151,123,156,154],⟨579,true,(104693/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [161,174,173,37,10,134,92],⟨78,true,(211017/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [168,160,173,38,26,137,33],⟨278,true,(106453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [152,47,160,146,131,34,35],⟨347,true,(6759/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [169,1,12],⟨16,true,(148109/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,166,15],⟨27,true,(323211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [170,30,15],⟨26,false,(247281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,157],⟨69,true,(323969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,174],⟨79,true,(197693/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [175,182,47],⟨89,true,(699403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,175,47],⟨79,false,(130727/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [167,28,36],⟨235,true,(358909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,160],⟨279,true,(5291/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,186,47],⟨278,false,(336453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,176,47],⟨279,false,(462171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [177,38,41],⟨346,true,(16059/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,8,9) 7)) [47,145,174],⟨589,true,(444753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [179,14,7,13,184],⟨25,true,(49661/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [30,7,31,179,188],⟨26,true,(140469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [147,31,27,30,188],⟨236,true,(44119/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [176,31,33,30,188],⟨268,true,(182491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,185,39,172],⟨358,true,(64563/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,178,17,15,180],⟨167,true,(146381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [186,15,30,182,170],⟨679,true,(39387/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [147,47,186,39,187],⟨379,true,(144187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [33,2,141,7,57],⟨129,true,(130591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [27,19,35,199,63],⟨139,true,(30939/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [33,19,42,199,63],⟨189,true,(20189/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [6,21,33,1,183,16,54],⟨158,true,(58991/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [0,31,200,192,2,193,55],⟨126,true,(18613/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 5 7 8 9)) [145,31,47,28,190,30,159],⟨579,true,(222129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [37,33,39,156,195,186,61],⟨578,true,(29511/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,197,83,30,33,38,61],⟨678,true,(109513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [185,47,37,33,29,83,162],⟨237,true,(94729/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,192,15],⟨27,true,(326469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,204],⟨79,true,(408129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [175,209,47],⟨89,true,(356073/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,203,196],⟨127,true,(166223/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [61,193,31],⟨369,false,(139757/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,197],⟨279,true,(85887/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,194,31],⟨689,false,(246293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,205,204],⟨589,true,(115671/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,206,197],⟨689,true,(360061/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [208,171],⟨23,true,(56111/250000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,188],⟨259,true,(152953/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,191,1,181,164,31],⟨569,true,(139471/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [170,30,15,192,54,184],⟨69,false,(252007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [170,30,15,192,209,213],⟨679,true,(8067/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [220,219,14,12,55,212],⟨359,false,(173961/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [220,219,14,12,57,214],⟨589,false,(347567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [184,204,14,13,175,210],⟨58,true,(32837/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,215,14,224,51,26,61],⟨235,false,(289117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [225,36,28,193,199,200,21],⟨169,true,(13621/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,198,213,207,61],⟨379,false,(147749/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [188,221,31,30,208,7],⟨26,true,(35281/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [188,221,31,30,211,199],⟨126,true,(46587/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [188,221,31,30,207,27],⟨236,true,(177773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [188,221,31,30,61,227],⟨369,false,(110907/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,216,31,194,16,202,21],⟨156,true,(11031/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,213,176,53,54],⟨27,false,(21543/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,213,176,217,10,55],⟨37,false,(154057/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,213,176,26,61],⟨237,false,(158007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,5,9,true⟩) [65,47,213,176,218,215],⟨579,true,(22547/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [222,236,198,37,10,224,210],⟨78,true,(217241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [231,221,198,38,26,194,33],⟨278,true,(217061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [214,47,221,206,189,34,35],⟨347,true,(1701/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [232,1,12],⟨16,true,(29631/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,228,15],⟨27,true,(81781/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [233,30,15],⟨26,false,(12243/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,219],⟨69,true,(325471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,236],⟨79,true,(41147/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [237,244,47],⟨89,true,(721711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,237,47],⟨79,false,(647411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,229,196],⟨127,true,(66511/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [230,28,36],⟨235,true,(363773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,221],⟨279,true,(17367/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,249,47],⟨278,false,(327737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,238,47],⟨279,false,(14313/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [239,38,41],⟨346,true,(2013/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [241,14,7,13,246],⟨25,true,(100839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [30,7,31,241,251],⟨26,true,(71269/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,199,31,247,251],⟨126,true,(94041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [207,31,27,30,251],⟨236,true,(35877/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [238,31,33,30,251],⟨268,true,(18499/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,248,39,235],⟨358,true,(16803/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,240,255,15,242],⟨167,true,(74129/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [249,15,30,244,233],⟨679,true,(163787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [207,47,249,39,250],⟨379,true,(38081/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,5,8,9⟩)) [249,205,29,47,250],⟨579,true,(4711/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [33,2,201,7,57],⟨129,true,(65309/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [27,19,35,263,63],⟨139,true,(154701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,4,8⟩)) [33,19,42,263,63],⟨189,true,(80759/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [6,21,33,1,245,16,54],⟨158,true,(59841/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [37,33,39,218,258,249,61],⟨578,true,(75713/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,260,83,30,33,38,61],⟨678,true,(110213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [248,47,37,33,29,83,223],⟨237,true,(11957/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,254,15],⟨27,true,(164269/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,262],⟨79,true,(8431/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [237,271,47],⟨89,true,(731791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,255,259],⟨127,true,(335299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,260],⟨279,true,(349787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,257,31],⟨689,false,(490087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,267,262],⟨589,true,(59997/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,268,260],⟨689,true,(367/1000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [270,234],⟨23,true,(114793/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,251],⟨259,true,(77043/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,253,1,243,226,31],⟨569,true,(6993/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [233,30,15,254,54,246],⟨69,false,(124909/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [233,30,15,254,271,274],⟨679,true,(166491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [281,280,14,12,55,231],⟨359,false,(346437/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [281,280,14,12,57,275],⟨589,false,(692369/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [246,262,14,13,237,272],⟨58,true,(136327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,276,14,285,51,26,61],⟨235,false,(22889/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [286,36,28,256,263,264,21],⟨169,true,(109141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,261,274,269,61],⟨379,false,(57481/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [251,282,31,30,270,7],⟨26,true,(5713/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [251,282,31,30,273,263],⟨126,true,(23651/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [251,282,31,30,269,27],⟨236,true,(89881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [251,282,31,30,61,288],⟨369,false,(550407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,277,31,257,16,266,21],⟨156,true,(110721/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,274,238,53,54],⟨27,false,(85789/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,274,238,278,10,55],⟨37,false,(298587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,274,238,6,57],⟨78,false,(24177/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,274,238,26,61],⟨237,false,(308529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,5,9,true⟩) [65,47,274,238,279,276],⟨579,true,(237241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [283,298,261,37,10,285,272],⟨78,true,(44657/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [292,282,261,38,26,257,33],⟨278,true,(110003/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [275,47,282,268,252,34,35],⟨347,true,(13647/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [293,1,12],⟨16,true,(296721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,289,15],⟨27,true,(13153/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [294,30,15],⟨26,false,(48589/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,280],⟨69,true,(16293/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,298],⟨79,true,(423241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [299,306,47],⟨89,true,(369763/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,299,47],⟨79,false,(641367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,290,259],⟨127,true,(167931/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [291,28,36],⟨235,true,(182881/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,282],⟨279,true,(352491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,311,47],⟨278,false,(161293/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,300,47],⟨279,false,(455071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [301,38,41],⟨346,true,(32247/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [303,14,7,13,308],⟨25,true,(25509/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [30,7,31,303,313],⟨26,true,(2247/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,263,31,309,313],⟨126,true,(95331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [269,31,27,30,313],⟨236,true,(7237/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [300,31,33,30,313],⟨268,true,(186789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,310,39,297],⟨358,true,(34571/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,302,317,15,304],⟨167,true,(75039/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [311,15,30,306,294],⟨679,true,(168187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [269,47,311,39,312],⟨379,true,(6271/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,5,8,9⟩)) [311,267,29,47,312],⟨579,true,(122949/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [33,2,265,7,57],⟨129,true,(6531/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [303,21,311,1,306,16,54],⟨157,true,(84173/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [6,21,33,1,307,16,54],⟨158,true,(1513/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [37,33,39,279,320,311,61],⟨578,true,(154031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,322,83,30,33,38,61],⟨678,true,(110707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [310,47,37,33,29,83,284],⟨237,true,(192343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [326,1,13],⟨17,true,(177173/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,316,15],⟨27,true,(20613/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [300,332,296],⟨28,true,(81491/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,324],⟨79,true,(215949/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [299,334,47],⟨89,true,(748183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,317,321],⟨127,true,(338409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [330,311,323],⟨239,true,(701609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,322],⟨279,true,(354187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [313,30,31],⟨679,false,(269071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,319,31],⟨689,false,(15259/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,328,324],⟨589,true,(492929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,329,322],⟨689,true,(185947/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [332,295],⟨23,true,(46709/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,313],⟨259,true,(154889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,315,1,305,287,31],⟨569,true,(140007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [294,30,15,316,54,308],⟨69,false,(495553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [294,30,15,316,331,336],⟨167,true,(37549/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [294,30,15,316,334,338],⟨679,true,(170431/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [346,345,14,12,55,292],⟨359,false,(172517/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [346,345,14,12,57,340],⟨589,false,(344923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [308,324,14,13,299,335],⟨58,true,(28173/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,341,14,351,51,26,61],⟨235,false,(141931/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [352,36,28,318,325,264,21],⟨169,true,(109269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,323,338,330,61],⟨379,false,(140987/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [313,348,31,30,332,7],⟨26,true,(144009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [313,348,31,30,336,325],⟨126,true,(23963/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [313,348,31,30,330,337],⟨236,true,(182691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [313,348,31,30,61,354],⟨369,false,(547497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,342,31,319,16,327,21],⟨156,true,(2221/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,338,300,53,54],⟨27,false,(213797/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,338,300,343,10,55],⟨37,false,(72957/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,338,300,333,57],⟨78,false,(380357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,338,300,26,61],⟨237,false,(1213/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,5,9,true⟩) [65,47,338,300,344,341],⟨579,true,(12303/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [349,364,323,37,10,351,335],⟨78,true,(228419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [358,348,323,38,26,319,33],⟨278,true,(27743/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [340,47,348,329,314,34,35],⟨347,true,(27341/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [359,1,12],⟨16,true,(5941/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,355,15],⟨27,true,(330009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [360,30,15],⟨26,false,(120797/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,345],⟨69,true,(326007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,364],⟨79,true,(21603/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [365,372,47],⟨89,true,(753479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,365,47],⟨79,false,(636233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,356,347],⟨127,true,(42381/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [357,28,36],⟨235,true,(368691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [330,338,323],⟨239,true,(140661/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,348],⟨279,true,(356431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,378,47],⟨278,false,(159323/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,366,47],⟨279,false,(453133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [367,38,41],⟨346,true,(64541/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [369,14,7,13,374],⟨25,true,(103033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,325,31,375,380],⟨126,true,(96393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [330,31,377,30,380],⟨236,true,(9191/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [366,31,33,30,380],⟨268,true,(93993/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,376,39,363],⟨358,true,(14159/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,368,383,15,370],⟨167,true,(151453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,371,31,15,339],⟨26,true,(72411/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [378,15,30,372,360],⟨679,true,(171493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [330,47,378,39,379],⟨379,true,(32033/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,5,8,9⟩)) [378,328,29,47,379],⟨579,true,(63431/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [377,2,264,7,55],⟨129,true,(65683/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [377,19,35,392,63],⟨139,true,(78293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [369,21,378,1,372,16,54],⟨157,true,(170471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [333,21,33,1,373,16,54],⟨158,true,(245451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [37,33,39,344,386,378,61],⟨578,true,(156201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,389,83,30,33,38,61],⟨678,true,(55539/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [376,47,37,33,29,83,350],⟨237,true,(193441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [394,1,13],⟨17,true,(356471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,388,15],⟨27,true,(165411/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [366,400,362],⟨28,true,(172409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,391],⟨79,true,(109931/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [365,402,47],⟨89,true,(761143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,383,387],⟨127,true,(170423/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [398,378,390],⟨239,true,(710037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,389],⟨279,true,(357493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [380,30,31],⟨679,false,(267133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,385,31],⟨689,false,(487091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,396,391],⟨589,true,(20117/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,397,389],⟨689,true,(375571/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [400,361],⟨23,true,(236449/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,380],⟨259,true,(77709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,382,1,371,353,31],⟨569,true,(70047/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [360,30,15,388,54,374],⟨69,false,(15381/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [360,30,15,388,399,404],⟨167,true,(151663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [360,30,15,388,402,406],⟨679,true,(173391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [414,413,14,12,55,358],⟨359,false,(85977/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [414,413,14,12,57,408],⟨589,false,(687791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [374,391,14,13,365,403],⟨58,true,(144647/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,409,14,419,51,26,61],⟨235,false,(2257/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [420,36,28,384,392,393,21],⟨169,true,(109803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,390,406,398,61],⟨379,false,(27757/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [380,416,31,30,400,7],⟨26,true,(144833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [380,416,31,30,404,392],⟨126,true,(19383/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [380,416,31,30,398,405],⟨236,true,(185427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [380,416,31,30,61,422],⟨369,false,(545391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,410,31,385,16,395,21],⟨156,true,(111459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,406,366,53,54],⟨27,false,(21329/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,406,366,411,10,55],⟨37,false,(143379/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,406,366,401,57],⟨78,false,(187547/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,406,366,26,61],⟨237,false,(74821/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [417,391,390,37,10,419,403],⟨78,true,(3633/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [426,416,390,38,26,385,33],⟨278,true,(13961/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [408,47,416,397,381,34,35],⟨347,true,(136857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [427,1,12],⟨16,true,(297459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [30,423,15],⟨27,true,(330833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [428,30,15],⟨26,false,(12029/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,413],⟨69,true,(163047/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [432,402,47],⟨89,true,(191309/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,432,47],⟨79,false,(31607/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,424,415],⟨127,true,(170789/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [425,28,36],⟨235,true,(371427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [398,406,390],⟨239,true,(711099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,416],⟨279,true,(359391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,444,47],⟨278,false,(157843/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,433,47],⟨279,false,(451701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [434,38,41],⟨346,true,(322857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [436,14,7,13,440],⟨25,true,(103821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,392,31,441,446],⟨126,true,(97373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [398,31,443,30,446],⟨236,true,(93117/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [433,31,33,30,446],⟨268,true,(188877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,442,39,431],⟨358,true,(36079/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,435,449,15,437],⟨167,true,(38157/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,438,31,15,407],⟨26,true,(145903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [444,15,30,402,428],⟨679,true,(174217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [444,37,29,390,431],⟨579,true,(260987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [398,47,444,39,445],⟨379,true,(81431/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [443,2,393,7,55],⟨129,true,(13289/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [443,19,35,458,63],⟨139,true,(31667/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [436,21,444,1,402,16,54],⟨157,true,(34443/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [401,21,33,1,439,16,54],⟨158,true,(248679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 5 7 8)) [37,33,39,412,452,444,61],⟨578,true,(157949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,455,83,30,33,38,61],⟨678,true,(13923/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [442,47,37,33,29,83,418],⟨237,true,(194389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [460,1,13],⟨17,true,(71643/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,454,15],⟨27,true,(331903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [433,466,430],⟨28,true,(36037/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,456],⟨79,true,(446987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [432,468,47],⟨89,true,(772499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,449,453],⟨127,true,(343001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [464,444,457],⟨239,true,(358321/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,455],⟨279,true,(360217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [446,30,31],⟨679,false,(265701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,451,31],⟨689,false,(2431/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,462,456],⟨589,true,(7999/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,463,455],⟨689,true,(378601/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,3,7) true) [466,429],⟨23,true,(119433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,448,1,438,421,31],⟨569,true,(17531/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [428,30,15,454,54,440],⟨69,false,(489541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [428,30,15,454,465,470],⟨167,true,(76437/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [428,30,15,454,468,472],⟨679,true,(8799/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [479,478,14,12,55,426],⟨359,false,(343027/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [479,478,14,12,57,474],⟨589,false,(8577/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [440,456,14,13,432,469],⟨58,true,(9241/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,2,3,true⟩) [57,475,14,484,51,26,61],⟨235,false,(561119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [485,36,28,450,458,459,21],⟨169,true,(2761/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,457,472,464,61],⟨379,false,(136949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [446,481,31,30,470,458],⟨126,true,(4899/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [446,481,31,30,464,471],⟨236,true,(18757/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [446,481,31,30,61,487],⟨369,false,(271869/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,476,31,451,16,461,21],⟨156,true,(111849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,472,433,53,54],⟨27,false,(425743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,472,433,477,10,55],⟨37,false,(141289/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,472,433,467,57],⟨78,false,(92689/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,472,433,26,61],⟨237,false,(59203/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [482,456,457,37,10,484,469],⟨78,true,(235959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [490,481,457,38,26,451,33],⟨278,true,(224511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [474,47,481,463,447,34,35],⟨347,true,(68483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [491,1,12],⟨16,true,(297849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [492,30,15],⟨26,false,(239743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,478],⟨69,true,(40781/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [496,468,47],⟨89,true,(387973/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,496,47],⟨79,false,(628693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,488,480],⟨127,true,(171927/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [489,28,36],⟨235,true,(37357/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [464,472,457],⟨239,true,(179367/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,481],⟨279,true,(18099/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,507,47],⟨278,false,(313097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,497,47],⟨279,false,(225283/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [498,38,41],⟨346,true,(161483/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [466,14,7,13,503],⟨25,true,(104549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,458,31,504,509],⟨126,true,(98403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [464,31,506,30,509],⟨236,true,(188213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [497,31,33,30,509],⟨268,true,(189587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,499,512,15,500],⟨167,true,(9607/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,501,31,15,473],⟨26,true,(18343/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [507,15,30,468,492],⟨679,true,(22089/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [507,37,29,457,495],⟨579,true,(10689/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [464,47,507,39,508],⟨379,true,(165259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [506,2,459,7,55],⟨129,true,(134219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [506,19,35,520,63],⟨139,true,(159779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [466,21,507,1,468,16,54],⟨157,true,(4347/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [467,21,33,1,502,16,54],⟨158,true,(251497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,517,83,30,33,38,61],⟨678,true,(6979/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [505,47,37,33,29,83,483],⟨237,true,(97571/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [522,1,13],⟨17,true,(8997/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [525,466,493],⟨23,true,(244467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,516,15],⟨27,true,(41593/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [497,528,494],⟨28,true,(186499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,518],⟨79,true,(18129/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [496,530,47],⟨89,true,(97773/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,512,515],⟨127,true,(69023/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [525,507,519],⟨239,true,(722381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,517],⟨279,true,(45339/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [509,30,31],⟨679,false,(132283/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,514,31],⟨689,false,(48549/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [534,65,47],⟨278,false,(62473/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [519,37,518],⟨359,true,(131371/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [519,38,517],⟨369,true,(434971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,524,517],⟨689,true,(5959/15625)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,509],⟨259,true,(78059/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [48,16,511,1,501,486,31],⟨569,true,(35109/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [492,30,15,516,54,503],⟨69,false,(12183/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [492,30,15,516,526,532],⟨167,true,(77/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [492,30,15,516,530,534],⟨679,true,(89117/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [543,542,14,12,55,490],⟨359,false,(85573/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [543,542,14,12,57,536],⟨589,false,(684787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [503,518,14,13,496,531],⟨58,true,(150609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,539,31,513,541,538],⟨569,true,(140949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,519,534,525,61],⟨379,false,(5413/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [509,545,31,30,532,520],⟨126,true,(98937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [509,545,31,30,525,533],⟨236,true,(189383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [509,545,31,30,61,550],⟨369,false,(10847/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [509,545,31,30,537,47],⟨678,false,(164221/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,540,31,514,16,523,21],⟨156,true,(112191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,534,497,53,54],⟨27,false,(212489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,534,497,527,10,55],⟨37,false,(139169/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,534,497,529,57],⟨78,false,(366881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,534,497,26,61],⟨237,false,(146511/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [546,518,519,37,10,548,531],⟨78,true,(238851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [553,545,519,38,26,514,33],⟨278,true,(14093/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [536,47,545,524,510,34,35],⟨347,true,(34263/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [555,1,12],⟨16,true,(298191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [556,30,15],⟨26,false,(119489/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,549],⟨69,true,(326949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [560,530,47],⟨89,true,(196269/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,560,47],⟨79,false,(625801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,551,544],⟨127,true,(345937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [552,28,36],⟨235,true,(375383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [525,534,519],⟨239,true,(723113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,545],⟨279,true,(182117/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,571,47],⟨278,false,(310843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,561,47],⟨279,false,(449589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [562,38,41],⟨346,true,(80763/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [519,38,545],⟨369,true,(436493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,520,31,568,573],⟨126,true,(49661/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [525,31,570,30,573],⟨236,true,(94973/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [561,31,33,30,573],⟨268,true,(190201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,563,576,15,564],⟨167,true,(30939/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,565,31,15,535],⟨26,true,(7381/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [571,15,30,530,556],⟨679,true,(22361/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [571,37,29,519,559],⟨579,true,(34119/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [525,47,571,39,572],⟨379,true,(167357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [570,2,521,7,55],⟨129,true,(67677/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [570,19,35,584,63],⟨139,true,(161051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [541,575,31,538,61],⟨569,true,(28247/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [528,21,571,1,530,16,54],⟨157,true,(175303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [529,21,33,1,566,16,54],⟨158,true,(253851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,581,83,30,33,38,61],⟨678,true,(27977/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [569,47,37,33,29,83,547],⟨237,true,(195779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [587,1,13],⟨17,true,(361303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [590,528,557],⟨23,true,(50037/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,580,15],⟨27,true,(16681/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [561,593,558],⟨28,true,(192227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,582],⟨79,true,(57369/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [560,595,47],⟨89,true,(790803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,576,579],⟨127,true,(347017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [590,571,583],⟨239,true,(72737/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,581],⟨279,true,(45611/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [573,30,31],⟨679,false,(263589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,578,31],⟨689,false,(121219/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [599,65,47],⟨278,false,(310189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [583,37,582],⟨359,true,(533309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [583,38,581],⟨369,true,(87849/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,589,581],⟨689,true,(95949/250000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,573],⟨259,true,(4887/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [556,30,15,580,54,567],⟨69,false,(485439/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [556,30,15,580,591,597],⟨167,true,(31001/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [556,30,15,580,595,599],⟨679,true,(45071/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [607,586,14,12,55,553],⟨359,false,(683331/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [607,586,14,12,558,554,47],⟨578,false,(14997/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [607,586,14,12,57,601],⟨589,false,(170903/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [567,582,14,13,560,596],⟨58,true,(19127/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,604,31,577,606,603],⟨569,true,(142773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,583,599,590,61],⟨379,false,(267837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [573,609,31,30,597,584],⟨126,true,(99781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [573,609,31,30,590,598],⟨236,true,(95479/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [573,609,31,30,61,615],⟨369,false,(270573/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [573,609,31,30,602,47],⟨678,false,(162623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,605,31,578,16,588,21],⟨156,true,(28119/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,599,561,53,54],⟨27,false,(42431/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,599,561,592,10,55],⟨37,false,(13727/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,599,561,594,57],⟨78,false,(181737/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,599,561,26,61],⟨237,false,(290411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [610,582,583,37,10,613,596],⟨78,true,(60339/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [610,582,583,37,610],⟨579,false,(211487/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [618,609,583,38,26,578,33],⟨278,true,(226347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [601,47,609,589,574,34,35],⟨347,true,(34281/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [620,1,12],⟨16,true,(74619/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [621,30,15],⟨26,false,(23831/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,614],⟨69,true,(328773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [625,595,47],⟨89,true,(198327/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,625,47],⟨79,false,(9739/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,616,608],⟨127,true,(173893/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [617,28,36],⟨235,true,(188479/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [590,599,583],⟨239,true,(91003/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,609],⟨279,true,(91571/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,637,47],⟨278,false,(308793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,627,47],⟨279,false,(44873/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [628,38,41],⟨346,true,(80781/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [583,38,609],⟨369,true,(440641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,584,31,634,639],⟨126,true,(100131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [590,31,636,30,639],⟨236,true,(191459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [627,31,33,30,639],⟨268,true,(190743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,635,39,624],⟨358,true,(150497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,603,13,626],⟨35,true,(137707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,629,642,15,630],⟨167,true,(31111/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,631,31,15,600],⟨26,true,(14881/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [637,15,30,595,621],⟨679,true,(90437/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [627,37,29,39,611],⟨237,true,(195861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [637,37,29,583,624],⟨579,true,(139039/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [650,47,637,39,638],⟨379,true,(84651/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [636,2,585,7,55],⟨129,true,(34087/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [606,641,31,603,61],⟨569,true,(143037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [593,21,637,1,595,16,54],⟨157,true,(176621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [594,21,33,1,632,16,54],⟨158,true,(127989/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,635,33,37,637,645,610],⟨278,true,(9057/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,649,83,30,33,38,61],⟨678,true,(112131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 5 7)) [646,47,37,632,13,83,612],⟨37,true,(28707/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 2 3 5 7)) [635,47,37,33,29,83,612],⟨237,true,(19633/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [655,1,13],⟨17,true,(362621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [660,593,622],⟨23,true,(25541/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,648,15],⟨27,true,(33481/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [657,663,623],⟨28,true,(197761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,651],⟨79,true,(232039/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [625,665,47],⟨89,true,(399217/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,642,647],⟨127,true,(174343/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [660,637,652],⟨239,true,(182979/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,649],⟨279,true,(183437/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,644,31],⟨689,false,(242167/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [669,65,47],⟨278,false,(308203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [657,65,47],⟨279,false,(112163/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [652,37,651],⟨359,true,(27019/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [652,38,649],⟨369,true,(55397/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,658,649],⟨689,true,(77201/200000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,672],⟨259,true,(979/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [621,30,15,648,54,633],⟨69,false,(483811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [621,30,15,648,661,667],⟨167,true,(155903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [621,30,15,648,665,669],⟨679,true,(182127/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [677,654,14,12,55,618],⟨359,false,(341119/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [677,654,14,12,623,619,47],⟨578,false,(237121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [677,654,14,12,57,670],⟨589,false,(341293/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [633,651,14,13,625,666],⟨58,true,(155143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,674,31,643,676,673],⟨569,true,(72223/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,652,669,660,61],⟨379,false,(2653/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [672,679,31,30,667,653],⟨126,true,(100541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [672,679,31,30,660,668],⟨236,true,(192413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,8,false⟩) [672,679,31,30,657,33],⟨268,true,(23849/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [672,679,31,30,61,685],⟨369,false,(27001/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [672,679,31,30,671,47],⟨678,false,(2518/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [672,679,31,30,672],⟨679,false,(65663/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,1,5,false⟩) [65,675,31,688,16,656,21],⟨156,true,(112733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,8,9,true⟩) [65,675,31,688,65],⟨689,false,(96857/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,669,657,53,54],⟨27,false,(4237/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,669,657,662,10,55],⟨37,false,(271073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,669,657,664,57],⟨78,false,(45041/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,669,657,26,61],⟨237,false,(288029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [680,651,652,37,10,683,666],⟨78,true,(243537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [680,651,652,37,680],⟨579,false,(13123/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [689,679,652,38,26,688,33],⟨278,true,(5679/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [693,47,679,658,640,34,35],⟨347,true,(17149/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [692,1,12],⟨16,true,(298733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [694,30,15],⟨26,false,(2377/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [652,659,665],⟨39,true,(155383/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,684],⟨69,true,(165223/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [698,665,47],⟨89,true,(160123/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [57,698,47],⟨79,false,(124223/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,686,678],⟨127,true,(87361/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [687,28,36],⟨235,true,(378413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [660,669,652],⟨239,true,(366253/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,679],⟨279,true,(368127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,711,47],⟨278,false,(6139/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,700,47],⟨279,false,(447917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [701,38,41],⟨346,true,(40399/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [652,38,679],⟨369,true,(444429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,653,31,708,713],⟨126,true,(100863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [660,31,710,30,713],⟨236,true,(48213/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [700,31,33,30,713],⟨268,true,(95629/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [26,35,710,34,60],⟨389,true,(388/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,709,39,697],⟨358,true,(152211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,673,13,699],⟨35,true,(140269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,702,716,15,703],⟨167,true,(156341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,705,31,15,691],⟨26,true,(74967/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [711,15,30,665,694],⟨679,true,(22833/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [700,37,29,39,681],⟨237,true,(99259/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [711,37,29,652,697],⟨579,true,(282857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [725,47,711,39,712],⟨379,true,(85841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,704,56],⟨139,true,(81599/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [710,21,676,728,680],⟨129,true,(68661/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [676,715,31,673,61],⟨569,true,(144683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [663,21,711,1,665,16,54],⟨157,true,(35573/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,709,33,37,711,720,680],⟨278,true,(114159/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,724,719,30,33,38,61],⟨678,true,(112343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 5 7)) [721,47,37,706,13,719,682],⟨37,true,(36277/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [731,1,13],⟨17,true,(72773/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [725,663,695],⟨23,true,(52451/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,723,15],⟨27,true,(167967/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [732,737,696],⟨28,true,(50981/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,726],⟨79,true,(468857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [698,739,47],⟨89,true,(402697/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,716,722],⟨127,true,(87551/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [725,711,727],⟨239,true,(738327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,724],⟨279,true,(46083/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,718,31],⟨689,false,(483819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [743,65,47],⟨278,false,(306413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [732,65,47],⟨279,false,(446759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [727,37,726],⟨359,true,(547539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [727,38,724],⟨369,true,(223673/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,733,724],⟨689,true,(388007/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,746],⟨259,true,(39289/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [694,30,15,723,54,707],⟨69,false,(482387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [694,30,15,723,735,741],⟨167,true,(78367/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [694,30,15,723,739,743],⟨679,true,(183831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [751,730,14,12,55,689],⟨359,false,(340631/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [751,730,14,12,696,690,47],⟨578,false,(234531/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [751,730,14,12,57,744],⟨589,false,(27267/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [707,726,14,13,698,740],⟨58,true,(157057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,748,31,717,750,747],⟨569,true,(146317/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,727,743,725,61],⟨379,false,(130661/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [746,753,31,30,741,729],⟨126,true,(50743/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [746,753,31,30,725,742],⟨236,true,(195019/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,8,false⟩) [746,753,31,30,732,33],⟨268,true,(38399/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [746,753,31,30,61,759],⟨369,false,(53797/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [746,753,31,30,745,47],⟨678,false,(31897/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [746,753,31,30,746],⟨679,false,(260759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,8,9,true⟩) [65,749,31,762,65],⟨689,false,(241541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,743,732,53,54],⟨27,false,(423151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,743,732,736,10,55],⟨37,false,(26769/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,743,732,738,57],⟨78,false,(7147/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,743,732,26,61],⟨237,false,(285881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [754,726,727,37,10,757,740],⟨78,true,(245447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [754,726,727,37,754],⟨579,false,(20829/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [763,753,727,38,26,762,33],⟨278,true,(28561/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [766,47,753,733,714,34,35],⟨347,true,(27463/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [727,734,739],⟨39,true,(785647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,758],⟨69,true,(332317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [771,739,47],⟨89,true,(100913/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,760,752],⟨127,true,(17561/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [761,28,36],⟨235,true,(381019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [725,743,727],⟨239,true,(46179/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,753],⟨279,true,(369831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,781,47],⟨278,false,(152623/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,773,47],⟨279,false,(446589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [774,38,41],⟨346,true,(64663/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [727,38,753],⟨369,true,(448513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,729,31,778,783],⟨126,true,(12717/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [725,31,780,30,783],⟨236,true,(39041/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [773,31,33,30,783],⟨268,true,(192103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [26,35,780,34,60],⟨389,true,(125117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,779,39,770],⟨358,true,(154203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,747,13,772],⟨35,true,(71499/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,776,31,15,765],⟨26,true,(151689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,6⟩)) [30,735,778,15,767],⟨167,true,(157161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [781,15,30,739,767],⟨679,true,(92163/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [773,37,29,39,755],⟨237,true,(201237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [781,37,29,727,770],⟨579,true,(287859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [795,47,781,39,782],⟨379,true,(43497/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,775,56],⟨139,true,(164837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [780,21,750,798,754],⟨129,true,(17361/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [750,785,31,747,61],⟨569,true,(73269/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [737,21,781,1,739,16,54],⟨157,true,(11189/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,779,33,37,781,790,754],⟨278,true,(230463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,794,789,30,33,38,61],⟨678,true,(112637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 5 7)) [791,47,37,777,13,789,756],⟨37,true,(146717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [801,1,13],⟨17,true,(11407/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [795,737,768],⟨23,true,(269481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,792,15],⟨27,true,(337689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [802,807,769],⟨28,true,(105401/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [797,804,55],⟨79,false,(309321/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,796],⟨79,true,(473859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [771,810,47],⟨89,true,(406153/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,786,793],⟨127,true,(351897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [795,781,797],⟨239,true,(23283/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,794],⟨279,true,(185163/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,788,31],⟨689,false,(241487/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [814,65,47],⟨278,false,(304751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [802,65,47],⟨279,false,(222307/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [797,37,796],⟨359,true,(554847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [797,38,794],⟨369,true,(225657/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,803,794],⟨689,true,(389963/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,817],⟨259,true,(157741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [767,30,15,792,54,809],⟨69,false,(480821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [767,30,15,792,805,812],⟨167,true,(39391/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [767,30,15,792,810,814],⟨679,true,(92767/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [822,800,14,12,55,763],⟨359,false,(27201/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [822,800,14,12,769,764,47],⟨578,false,(231973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [822,800,14,12,57,815],⟨589,false,(170153/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [809,796,14,13,771,811],⟨58,true,(159011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,819,31,787,821,818],⟨569,true,(9263/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,797,814,795,61],⟨379,false,(256941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [817,824,31,30,812,799],⟨126,true,(102657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [817,824,31,30,795,813],⟨236,true,(12371/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,8,false⟩) [817,824,31,30,802,33],⟨268,true,(19337/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [817,824,31,30,61,830],⟨369,false,(133913/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [817,824,31,30,816,47],⟨678,false,(157809/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [817,824,31,30,817],⟨679,false,(129307/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,8,9,true⟩) [65,820,31,833,65],⟨689,false,(481707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,814,802,53,54],⟨27,false,(5283/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,3,true⟩) [65,47,814,802,806,10,55],⟨37,false,(264443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,814,802,808,57],⟨78,false,(70889/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,2,3,true⟩) [65,47,814,802,26,61],⟨237,false,(283887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [825,796,797,37,10,828,811],⟨78,true,(123527/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [825,796,797,37,825],⟨579,false,(413037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [837,47,824,803,784,34,35],⟨347,true,(27493/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [797,804,810],⟨39,true,(198641/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,829],⟨69,true,(5222/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [842,810,47],⟨89,true,(813913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,831,823],⟨127,true,(353221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [832,28,36],⟨235,true,(5999/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [795,814,797],⟨239,true,(745551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,824],⟨279,true,(185767/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [802,851,47],⟨289,true,(694997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,851,47],⟨278,false,(303543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [844,38,41],⟨346,true,(64693/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [797,38,824],⟨369,true,(226261/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,799,31,848,817],⟨126,true,(51467/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [795,31,850,30,817],⟨236,true,(198039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,6,7,8,9⟩)) [802,31,852,30,817],⟨268,true,(96789/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [26,35,850,34,60],⟨389,true,(63061/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,849,39,841],⟨358,true,(156241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,818,13,843],⟨35,true,(14587/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,846,31,15,836],⟨26,true,(153627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,6⟩)) [30,805,848,15,838],⟨167,true,(79023/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [851,15,30,810,838],⟨679,true,(23253/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [802,37,29,39,826],⟨237,true,(25531/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [851,37,29,797,841],⟨579,true,(58541/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [865,47,851,39,853],⟨379,true,(176409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,845,56],⟨139,true,(166509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [850,21,821,868,825],⟨129,true,(28117/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [821,855,31,818,61],⟨569,true,(74219/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [806,21,850,1,845,16,54],⟨135,true,(275801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [807,21,851,1,810,16,54],⟨157,true,(90157/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,849,852,37,851,860,825],⟨278,true,(232917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,864,859,30,852,38,61],⟨678,true,(28263/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 5 7)) [861,47,37,847,13,859,827],⟨37,true,(148379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [872,1,13],⟨17,true,(183157/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [865,807,839],⟨23,true,(138747/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,862,15],⟨27,true,(339627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [873,878,840],⟨28,true,(218099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [867,875,55],⟨79,false,(614559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,866],⟨79,true,(95741/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [842,881,47],⟨89,true,(818759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,856,863],⟨127,true,(17699/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [865,851,867],⟨239,true,(752191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,864],⟨279,true,(46503/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [65,858,31],⟨689,false,(481499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [885,65,47],⟨278,false,(303053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [873,65,47],⟨279,false,(5527/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [873,885,65],⟨789,false,(2549/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [867,37,866],⟨359,true,(281057/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [867,38,864],⟨369,true,(455433/1000000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,888],⟨259,true,(15841/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [838,30,15,862,54,880],⟨69,false,(14949/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [838,30,15,862,876,883],⟨167,true,(158497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [838,30,15,862,881,885],⟨679,true,(187199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [893,870,14,12,55,834],⟨359,false,(135649/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [893,870,14,12,840,835,47],⟨578,false,(229229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,8,9,true⟩) [893,870,14,12,57,886],⟨589,false,(135781/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [880,866,14,13,842,882],⟨58,true,(161287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [61,891,31,857,58,868],⟨136,false,(487219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [61,891,31,857,16,871,21],⟨156,true,(113519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,891,31,857,892,890],⟨569,true,(4693/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [61,867,885,865,877,55],⟨37,false,(51691/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,867,885,865,61],⟨237,false,(280071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,867,885,865,61],⟨379,false,(31529/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [888,895,31,30,883,869],⟨126,true,(52011/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [888,895,31,30,865,884],⟨236,true,(12573/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [888,895,31,30,61,905],⟨369,false,(133259/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [888,895,31,30,887,47],⟨678,false,(15601/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [888,895,31,30,888],⟨679,false,(1601/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,8,9,true⟩) [888,895,31,30,65,889],⟨689,false,(479289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,885,873,53,54],⟨27,false,(422119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,885,873,879,57],⟨78,false,(87861/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [896,866,867,37,10,899,882],⟨78,true,(9951/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [896,866,867,37,896],⟨579,false,(102209/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [911,47,895,874,854,34,35],⟨347,true,(68859/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [901,1,12],⟨16,true,(299519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [912,30,15],⟨26,false,(236119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [867,875,881],⟨39,true,(803493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,902],⟨69,true,(21011/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [914,881,47],⟨89,true,(2564/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,906,894],⟨127,true,(355519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [907,28,36],⟨235,true,(12099/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [865,885,867],⟨239,true,(752681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,895],⟨279,true,(373199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [873,925,47],⟨289,true,(174779/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,925,47],⟨278,false,(150939/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [916,38,41],⟨346,true,(161859/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [867,38,895],⟨369,true,(14269/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,869,31,922,888],⟨126,true,(52173/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [865,31,924,30,888],⟨236,true,(201271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [26,35,924,34,60],⟨389,true,(25439/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,923,39,904],⟨358,true,(159443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,890,13,915],⟨35,true,(74511/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,917,930,15,918],⟨167,true,(159069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,920,31,15,910],⟨26,true,(77907/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [925,15,30,881,912],⟨679,true,(23461/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [873,37,29,39,897],⟨237,true,(25961/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [873,37,29,39,904],⟨578,true,(84993/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [925,37,29,867,904],⟨579,true,(149829/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [938,47,925,39,927],⟨379,true,(89477/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,919,56],⟨139,true,(33637/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [924,21,892,942,896],⟨129,true,(142487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [892,929,31,890,61],⟨569,true,(150401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [877,21,924,1,919,16,54],⟨135,true,(27947/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [878,21,925,1,881,16,54],⟨157,true,(181601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,923,926,37,925,933,896],⟨278,true,(236681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,937,932,30,926,38,61],⟨678,true,(56911/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 5 7)) [934,47,37,921,13,932,898],⟨37,true,(150231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [946,1,13],⟨17,true,(367601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [938,878,903],⟨23,true,(14443/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,936,15],⟨27,true,(170907/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [947,952,913],⟨28,true,(227051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [941,949,55],⟨79,false,(305081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [941,949,881],⟨39,true,(80789/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,940],⟨79,true,(242829/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [914,956,47],⟨89,true,(827433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,930,935],⟨127,true,(71283/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [938,925,941],⟨239,true,(759841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,937],⟨279,true,(46711/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [960,65,47],⟨278,false,(301389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [947,65,47],⟨279,false,(109599/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [947,960,65],⟨789,false,(39427/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [941,37,940],⟨359,true,(142903/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [941,38,937],⟨369,true,(229821/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,939,940],⟨589,true,(140661/250000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [29,962],⟨259,true,(159437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [912,30,15,936,54,954],⟨69,false,(475747/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [912,30,15,936,950,958],⟨167,true,(159513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [912,30,15,936,956,960],⟨679,true,(11833/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,0,1,false⟩) [55,941,956,949,49,50],⟨17,false,(279131/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,1,3,false⟩) [968,944,14,12,49,900,942],⟨135,false,(557149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [968,944,14,12,55,908],⟨359,false,(135259/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [968,944,14,12,913,909,47],⟨578,false,(5659/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [954,940,14,13,914,957],⟨58,true,(82017/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [61,965,31,931,58,942],⟨136,false,(482993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [61,965,31,931,16,945,21],⟨156,true,(113931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,965,31,931,967,964],⟨569,true,(152617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [61,941,960,938,951,55],⟨37,false,(31297/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,941,960,938,61],⟨237,false,(137931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,941,960,938,61],⟨379,false,(30891/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [962,970,31,30,958,943],⟨126,true,(21167/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [962,970,31,30,938,959],⟨236,true,(3207/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,5,true⟩) [962,970,31,30,29,967],⟨256,true,(5813/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [962,970,31,30,61,981],⟨369,false,(66177/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,8,false⟩) [962,970,31,30,961,47],⟨678,false,(153789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [962,970,31,30,962],⟨679,false,(63099/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,8,9,true⟩) [962,970,31,30,65,963],⟨689,false,(237829/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,960,947,53,54],⟨27,false,(421609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,960,947,953,57],⟨78,false,(174143/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,3,false⟩) [973,940,941,37,934,955],⟨37,true,(2352/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [973,940,941,37,10,975,957],⟨78,true,(7843/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [973,940,941,37,973],⟨579,false,(404341/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [988,47,970,948,928,34,35],⟨347,true,(138109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [977,1,12],⟨16,true,(299931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [989,30,15],⟨26,false,(235609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [941,991,956],⟨39,true,(40757/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,978],⟨69,true,(338617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [992,956,47],⟨89,true,(414817/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,982,969],⟨127,true,(89587/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [983,984,36],⟨235,true,(48907/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [938,960,941],⟨239,true,(76033/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [984,30,43],⟨257,true,(8719/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,970],⟨279,true,(11729/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [947,1004,47],⟨289,true,(705009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,1004,47],⟨278,false,(299749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [994,38,41],⟨346,true,(324109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [941,38,970],⟨369,true,(230641/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,943,31,1000,962],⟨126,true,(21249/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [938,31,1002,30,962],⟨236,true,(25669/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,5,6,7,9⟩)) [1003,31,967,30,962],⟨256,true,(9301/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [26,35,1002,34,60],⟨389,true,(25669/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,1001,39,980],⟨358,true,(81627/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,964,13,993],⟨35,true,(152863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,7,8,9⟩)) [13,966,14,939,993],⟨58,true,(168507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,2,3,9⟩)) [1001,21,964,16,972],⟨259,true,(160723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,995,1009,15,996],⟨167,true,(80163/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,998,31,15,987],⟨26,true,(159037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [1004,15,30,956,989],⟨679,true,(189919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,9⟩)) [941,13,37,956,993],⟨37,true,(152863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [947,37,1003,39,974],⟨237,true,(21187/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [947,37,1003,39,980],⟨578,true,(173851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [1004,37,1003,941,980],⟨579,true,(307527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [1021,47,1004,39,1006],⟨379,true,(182183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,997,56],⟨139,true,(17037/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [1002,21,1016,1025,973],⟨129,true,(36261/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,5,6⟩)) [1016,1008,31,964,61],⟨569,true,(9603/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 5 9)) [16,956,21,952,1026,13,971],⟨259,true,(162009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [951,21,1002,1,997,16,54],⟨135,true,(284143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [952,21,1004,1,956,16,54],⟨157,true,(183319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 7 8 9)) [47,1014,999,37,956,1013,973],⟨78,true,(126171/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,1001,1005,37,1004,1013,973],⟨278,true,(241353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 8 9)) [26,1019,1012,30,1005,38,61],⟨678,true,(114863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [1030,1,13],⟨17,true,(369319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [1021,952,979],⟨23,true,(75827/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,1018,15],⟨27,true,(345037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [1032,1036,990],⟨28,true,(29763/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [1024,1020,55],⟨79,false,(604301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [1024,1020,956],⟨39,true,(25647/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,1023],⟨79,true,(493527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [1031,1040,47],⟨89,true,(838869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,1009,1017],⟨127,true,(359571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [1021,1004,1024],⟨239,true,(769381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [1011,30,43],⟨257,true,(27901/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,1019],⟨279,true,(375919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [1032,65,47],⟨279,false,(108431/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [1032,1045,65],⟨789,false,(30161/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [1024,37,1023],⟨359,true,(58271/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [1024,38,1019],⟨369,true,(232551/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,1022,1023],⟨589,true,(287189/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [989,30,15,1018,54,1038],⟨69,false,(473373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [989,30,15,1018,1034,1042],⟨167,true,(160781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [989,30,15,1018,1040,1045],⟨679,true,(38357/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,1,3,false⟩) [1051,1027,14,12,49,976,1025],⟨135,false,(554609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [1051,1027,14,12,55,985],⟨359,false,(134853/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,7,8,false⟩) [1051,1027,14,12,990,986,47],⟨578,false,(223379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [61,1049,31,1010,16,1029,21],⟨156,true,(22891/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,2,3,true⟩) [61,1049,31,1010,61],⟨236,false,(135201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,9,true⟩) [61,1049,31,1010,1028,1048],⟨569,true,(156357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,3,true⟩) [61,1024,1045,1021,1035,55],⟨37,false,(119941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,1024,1045,1021,61],⟨237,false,(135201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,1024,1045,1021,61],⟨379,false,(48143/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [1046,1053,31,30,1042,1026],⟨126,true,(541/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [1046,1053,31,30,1021,1043],⟨236,true,(210401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,5,true⟩) [1046,1053,31,30,1044,1028],⟨256,true,(23641/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,7,true⟩) [1046,1053,31,30,1061,1024],⟨367,false,(57689/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [1046,1053,31,30,61,1062],⟨369,false,(26241/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,7,9,true⟩) [1046,1053,31,30,1046],⟨679,false,(61931/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,8,9,true⟩) [1046,1053,31,30,65,1047],⟨689,false,(117757/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,1045,1032,53,54],⟨27,false,(105231/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,8,true⟩) [65,47,1045,1032,1037,57],⟨78,false,(172083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,3,false⟩) [1055,1023,1024,37,1014,1039],⟨37,true,(309/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,8,false⟩) [1055,1023,1024,37,10,1015,1041],⟨78,true,(794/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,2,true⟩) [1055,1023,1024,37,58,16,59],⟨127,false,(51247/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,5,9,false⟩) [1055,1023,1024,37,1055],⟨579,false,(199541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [1069,47,1053,1033,1007,34,35],⟨347,true,(13863/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [1057,1,12],⟨16,true,(60091/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [1070,30,15],⟨26,false,(58731/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [1024,1072,1040],⟨39,true,(83021/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [14,12,1059],⟨69,true,(342357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 7)) [1073,1040,47],⟨89,true,(840607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [30,1063,1052],⟨127,true,(361981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [1064,1065,36],⟨235,true,(79593/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [1021,1045,1024],⟨239,true,(192493/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [1065,30,43],⟨257,true,(70141/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,9) 6)) [30,31,1053],⟨279,true,(75557/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [1032,1086,47],⟨289,true,(356069/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 7)) [65,1086,47],⟨278,false,(74323/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [1076,38,41],⟨346,true,(32463/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [1024,38,1053],⟨369,true,(58371/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (6,8,9) 7)) [47,1033,1053],⟨689,true,(12489/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,6,7,9⟩)) [30,1026,31,1082,1046],⟨126,true,(108717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,5,6,7,9⟩)) [1085,31,1028,30,1046],⟨256,true,(94897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [26,1072,39,1035,1061],⟨38,true,(78727/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,8⟩)) [26,37,1083,39,1061],⟨358,true,(84429/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,7,9⟩)) [37,14,1048,13,1075],⟨35,true,(157463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,7,8,9⟩)) [13,1050,14,1022,1075],⟨58,true,(174363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,2,3,9⟩)) [1083,21,1048,16,1054],⟨259,true,(32889/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,7⟩)) [30,1077,1092,15,1078],⟨167,true,(8099/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,7,9⟩)) [30,1080,31,15,1068],⟨26,true,(2043/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [30,1090,31,38,1058],⟨679,true,(192591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,9⟩)) [1024,13,37,1040,1075],⟨37,true,(157463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [1032,37,1085,39,1056],⟨237,true,(217291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,8⟩)) [1032,37,1085,39,1061],⟨578,true,(11219/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [1086,37,1085,1024,1061],⟨579,true,(159481/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,8,9⟩)) [1103,47,1086,39,1088],⟨379,true,(186153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,3,4,5,6⟩)) [1076,43,37,41,1066],⟨457,true,(11669/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [35,2,19,1079,56],⟨139,true,(173197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [1084,21,1098,1108,1055],⟨129,true,(148441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [1035,21,1084,1,1079,16,54],⟨135,true,(290111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 7 9)) [1036,21,1086,1,1040,16,54],⟨157,true,(23173/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 8 9)) [1037,21,1087,1,1081,16,54],⟨158,true,(17059/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 7 8 9)) [47,1096,1081,37,1040,1095,1055],⟨78,true,(261257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 7 8 9)) [47,1083,1087,37,1086,1095,1055],⟨278,true,(247723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 6 7 8 9)) [47,36,1091,37,1101,1095,1055],⟨678,true,(116181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [1110,1096,1],⟨13,true,(270287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [1111,1,13],⟨17,true,(46423/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,8))) [1112,1,1097],⟨18,true,(540307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [1103,1036,1060],⟨23,true,(161223/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [30,1100,15],⟨27,true,(1092/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,8))) [1114,1120,1071],⟨28,true,(252997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [1046,1120,1040],⟨29,true,(409243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [1106,1102,55],⟨79,false,(595731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [1106,1102,1040],⟨39,true,(837143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,1105],⟨79,true,(252481/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [1125,15,1068],⟨69,true,(175119/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [1113,1125,47],⟨89,true,(859219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,1092,1099],⟨127,true,(363697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,9))) [60,1084,35],⟨249,true,(61161/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [1103,61,1106],⟨279,false,(21253/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [1103,1086,1106],⟨239,true,(781229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,7))) [1093,30,43],⟨257,true,(280897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [30,31,1101],⟨279,true,(378591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [1130,30,31],⟨679,false,(11953/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [1133,65,47],⟨278,false,(148243/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [1114,1133,47],⟨289,true,(359657/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,7,8,9))) [1114,1133,65],⟨789,false,(141763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [1076,37,1107],⟨345,true,(209167/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [1106,37,1105],⟨359,true,(119623/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [1106,38,1101],⟨369,true,(7371/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [39,1106,1137],⟨389,true,(13739/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,9))) [1105,43,1134],⟨569,true,(86451/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,7,8,9))) [47,1104,1105],⟨589,true,(295733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (6,7,8,9))) [47,1115,1101],⟨689,true,(100443/250000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,5) true) [1138,1054],⟨134,true,(95769/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [1119],⟨12,true,(161223/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [1145],⟨123,false,(404231/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,0,9,false⟩) [1070,30,15,1100,54,1123],⟨69,false,(469761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,2,true⟩) [1070,30,15,1100,1146,1074],⟨126,false,(26847/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,7,true⟩) [1070,30,15,1100,1117,1128],⟨167,true,(16241/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,7,9,false⟩) [1070,30,15,1100,1125,1133],⟨679,true,(97607/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,0,1,false⟩) [55,1139,14,1096,49,50],⟨15,false,(190963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,0,2,true⟩) [55,1139,14,1096,51,54],⟨25,false,(210329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),7,0,1,false⟩) [55,1106,1125,1102,49,50],⟨17,false,(136813/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),5,3,9,true⟩) [1148,1142,14,12,55,1067],⟨359,false,(167829/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,2,false⟩) [1123,1105,14,13,1120,1122],⟨25,true,(59219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,0,8,false⟩) [1123,1105,14,13,1113,1127],⟨58,true,(87459/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,2,7,true⟩) [1123,1105,14,13,1070,1130],⟨257,false,(35649/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,0,8,true⟩) [57,1143,14,1157,57],⟨58,false,(136593/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,1106,1133,1103,61],⟨237,false,(3297/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,9,true⟩) [61,1106,1133,1103,61],⟨379,false,(116311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [1130,1151,31,30,1120,1122],⟨26,true,(82997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,2,false⟩) [1130,1151,31,30,1128,1109],⟨126,true,(28013/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [1130,1151,31,30,1103,1131],⟨236,true,(54617/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,8,false⟩) [1130,1151,31,30,1114,1136],⟨268,true,(10579/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,9,true⟩) [1130,1151,31,30,61,1161],⟨369,false,(516859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,8,9,true⟩) [1130,1151,31,30,65,1137],⟨689,false,(92599/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,4,8,false⟩) [65,1144,31,1165,62,67],⟨468,false,(467413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),7,0,2,true⟩) [65,47,1133,1114,53,54],⟨27,false,(52513/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,0,3,false⟩) [1155,1105,1106,37,1096,1124],⟨37,true,(39909/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),7,1,2,true⟩) [1155,1105,1106,37,1147,16,59],⟨127,false,(62937/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,3,false⟩) [1166,1151,1106,38,1164,1131],⟨237,true,(54813/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,8,false⟩) [1166,1151,1106,38,26,1165,1136],⟨278,true,(124201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(6,8,9),7,3,4,false⟩) [1167,47,1151,1115,1089,34,35],⟨347,true,(69763/500000)⟩⟩]

def recordsRootpppppmpm : Array Endpoint := recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1106

private theorem areaRootpppppmpmSlice0 :
    runArea tableRootpppppmpm (seedRecords seedsRootpppppmpm) ((stepsRootpppppmpm.drop 0).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 12) := by decide +kernel

private theorem areaRootpppppmpmSlice1 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 12) ((stepsRootpppppmpm.drop 12).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 24) := by decide +kernel

private theorem areaRootpppppmpmSlice2 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 24) ((stepsRootpppppmpm.drop 24).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 36) := by decide +kernel

private theorem areaRootpppppmpmSlice3 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 36) ((stepsRootpppppmpm.drop 36).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 48) := by decide +kernel

private theorem areaRootpppppmpmSlice4 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 48) ((stepsRootpppppmpm.drop 48).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 60) := by decide +kernel

private theorem areaRootpppppmpmSlice5 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 60) ((stepsRootpppppmpm.drop 60).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 72) := by decide +kernel

private theorem areaRootpppppmpmSlice6 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 72) ((stepsRootpppppmpm.drop 72).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 84) := by decide +kernel

private theorem areaRootpppppmpmSlice7 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 84) ((stepsRootpppppmpm.drop 84).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 96) := by decide +kernel

private theorem areaRootpppppmpmSlice8 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 96) ((stepsRootpppppmpm.drop 96).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 108) := by decide +kernel

private theorem areaRootpppppmpmSlice9 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 108) ((stepsRootpppppmpm.drop 108).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 120) := by decide +kernel

private theorem areaRootpppppmpmSlice10 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 120) ((stepsRootpppppmpm.drop 120).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 132) := by decide +kernel

private theorem areaRootpppppmpmSlice11 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 132) ((stepsRootpppppmpm.drop 132).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 144) := by decide +kernel

private theorem areaRootpppppmpmSlice12 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 144) ((stepsRootpppppmpm.drop 144).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 156) := by decide +kernel

private theorem areaRootpppppmpmSlice13 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 156) ((stepsRootpppppmpm.drop 156).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 168) := by decide +kernel

private theorem areaRootpppppmpmSlice14 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 168) ((stepsRootpppppmpm.drop 168).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 180) := by decide +kernel

private theorem areaRootpppppmpmSlice15 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 180) ((stepsRootpppppmpm.drop 180).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 192) := by decide +kernel

private theorem areaRootpppppmpmSlice16 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 192) ((stepsRootpppppmpm.drop 192).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 204) := by decide +kernel

private theorem areaRootpppppmpmSlice17 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 204) ((stepsRootpppppmpm.drop 204).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 216) := by decide +kernel

private theorem areaRootpppppmpmSlice18 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 216) ((stepsRootpppppmpm.drop 216).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 228) := by decide +kernel

private theorem areaRootpppppmpmSlice19 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 228) ((stepsRootpppppmpm.drop 228).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 240) := by decide +kernel

private theorem areaRootpppppmpmSlice20 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 240) ((stepsRootpppppmpm.drop 240).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 252) := by decide +kernel

private theorem areaRootpppppmpmSlice21 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 252) ((stepsRootpppppmpm.drop 252).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 264) := by decide +kernel

private theorem areaRootpppppmpmSlice22 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 264) ((stepsRootpppppmpm.drop 264).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 276) := by decide +kernel

private theorem areaRootpppppmpmSlice23 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 276) ((stepsRootpppppmpm.drop 276).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 288) := by decide +kernel

private theorem areaRootpppppmpmSlice24 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 288) ((stepsRootpppppmpm.drop 288).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 300) := by decide +kernel

private theorem areaRootpppppmpmSlice25 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 300) ((stepsRootpppppmpm.drop 300).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 312) := by decide +kernel

private theorem areaRootpppppmpmSlice26 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 312) ((stepsRootpppppmpm.drop 312).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 324) := by decide +kernel

private theorem areaRootpppppmpmSlice27 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 324) ((stepsRootpppppmpm.drop 324).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 336) := by decide +kernel

private theorem areaRootpppppmpmSlice28 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 336) ((stepsRootpppppmpm.drop 336).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 348) := by decide +kernel

private theorem areaRootpppppmpmSlice29 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 348) ((stepsRootpppppmpm.drop 348).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 360) := by decide +kernel

private theorem areaRootpppppmpmSlice30 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 360) ((stepsRootpppppmpm.drop 360).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 372) := by decide +kernel

private theorem areaRootpppppmpmSlice31 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 372) ((stepsRootpppppmpm.drop 372).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 384) := by decide +kernel

private theorem areaRootpppppmpmSlice32 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 384) ((stepsRootpppppmpm.drop 384).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 396) := by decide +kernel

private theorem areaRootpppppmpmSlice33 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 396) ((stepsRootpppppmpm.drop 396).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 408) := by decide +kernel

private theorem areaRootpppppmpmSlice34 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 408) ((stepsRootpppppmpm.drop 408).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 420) := by decide +kernel

private theorem areaRootpppppmpmSlice35 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 420) ((stepsRootpppppmpm.drop 420).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 432) := by decide +kernel

private theorem areaRootpppppmpmSlice36 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 432) ((stepsRootpppppmpm.drop 432).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 444) := by decide +kernel

private theorem areaRootpppppmpmSlice37 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 444) ((stepsRootpppppmpm.drop 444).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 456) := by decide +kernel

private theorem areaRootpppppmpmSlice38 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 456) ((stepsRootpppppmpm.drop 456).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 468) := by decide +kernel

private theorem areaRootpppppmpmSlice39 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 468) ((stepsRootpppppmpm.drop 468).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 480) := by decide +kernel

private theorem areaRootpppppmpmSlice40 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 480) ((stepsRootpppppmpm.drop 480).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 492) := by decide +kernel

private theorem areaRootpppppmpmSlice41 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 492) ((stepsRootpppppmpm.drop 492).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 504) := by decide +kernel

private theorem areaRootpppppmpmSlice42 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 504) ((stepsRootpppppmpm.drop 504).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 516) := by decide +kernel

private theorem areaRootpppppmpmSlice43 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 516) ((stepsRootpppppmpm.drop 516).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 528) := by decide +kernel

private theorem areaRootpppppmpmSlice44 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 528) ((stepsRootpppppmpm.drop 528).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 540) := by decide +kernel

private theorem areaRootpppppmpmSlice45 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 540) ((stepsRootpppppmpm.drop 540).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 552) := by decide +kernel

private theorem areaRootpppppmpmSlice46 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 552) ((stepsRootpppppmpm.drop 552).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 564) := by decide +kernel

private theorem areaRootpppppmpmSlice47 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 564) ((stepsRootpppppmpm.drop 564).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 576) := by decide +kernel

private theorem areaRootpppppmpmSlice48 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 576) ((stepsRootpppppmpm.drop 576).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 588) := by decide +kernel

private theorem areaRootpppppmpmSlice49 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 588) ((stepsRootpppppmpm.drop 588).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 600) := by decide +kernel

private theorem areaRootpppppmpmSlice50 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 600) ((stepsRootpppppmpm.drop 600).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 612) := by decide +kernel

private theorem areaRootpppppmpmSlice51 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 612) ((stepsRootpppppmpm.drop 612).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 624) := by decide +kernel

private theorem areaRootpppppmpmSlice52 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 624) ((stepsRootpppppmpm.drop 624).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 636) := by decide +kernel

private theorem areaRootpppppmpmSlice53 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 636) ((stepsRootpppppmpm.drop 636).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 648) := by decide +kernel

private theorem areaRootpppppmpmSlice54 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 648) ((stepsRootpppppmpm.drop 648).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 660) := by decide +kernel

private theorem areaRootpppppmpmSlice55 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 660) ((stepsRootpppppmpm.drop 660).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 672) := by decide +kernel

private theorem areaRootpppppmpmSlice56 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 672) ((stepsRootpppppmpm.drop 672).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 684) := by decide +kernel

private theorem areaRootpppppmpmSlice57 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 684) ((stepsRootpppppmpm.drop 684).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 696) := by decide +kernel

private theorem areaRootpppppmpmSlice58 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 696) ((stepsRootpppppmpm.drop 696).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 708) := by decide +kernel

private theorem areaRootpppppmpmSlice59 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 708) ((stepsRootpppppmpm.drop 708).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 720) := by decide +kernel

private theorem areaRootpppppmpmSlice60 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 720) ((stepsRootpppppmpm.drop 720).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 732) := by decide +kernel

private theorem areaRootpppppmpmSlice61 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 732) ((stepsRootpppppmpm.drop 732).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 744) := by decide +kernel

private theorem areaRootpppppmpmSlice62 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 744) ((stepsRootpppppmpm.drop 744).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 756) := by decide +kernel

private theorem areaRootpppppmpmSlice63 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 756) ((stepsRootpppppmpm.drop 756).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 768) := by decide +kernel

private theorem areaRootpppppmpmSlice64 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 768) ((stepsRootpppppmpm.drop 768).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 780) := by decide +kernel

private theorem areaRootpppppmpmSlice65 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 780) ((stepsRootpppppmpm.drop 780).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 792) := by decide +kernel

private theorem areaRootpppppmpmSlice66 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 792) ((stepsRootpppppmpm.drop 792).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 804) := by decide +kernel

private theorem areaRootpppppmpmSlice67 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 804) ((stepsRootpppppmpm.drop 804).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 816) := by decide +kernel

private theorem areaRootpppppmpmSlice68 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 816) ((stepsRootpppppmpm.drop 816).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 828) := by decide +kernel

private theorem areaRootpppppmpmSlice69 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 828) ((stepsRootpppppmpm.drop 828).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 840) := by decide +kernel

private theorem areaRootpppppmpmSlice70 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 840) ((stepsRootpppppmpm.drop 840).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 852) := by decide +kernel

private theorem areaRootpppppmpmSlice71 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 852) ((stepsRootpppppmpm.drop 852).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 864) := by decide +kernel

private theorem areaRootpppppmpmSlice72 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 864) ((stepsRootpppppmpm.drop 864).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 876) := by decide +kernel

private theorem areaRootpppppmpmSlice73 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 876) ((stepsRootpppppmpm.drop 876).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 888) := by decide +kernel

private theorem areaRootpppppmpmSlice74 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 888) ((stepsRootpppppmpm.drop 888).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 900) := by decide +kernel

private theorem areaRootpppppmpmSlice75 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 900) ((stepsRootpppppmpm.drop 900).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 912) := by decide +kernel

private theorem areaRootpppppmpmSlice76 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 912) ((stepsRootpppppmpm.drop 912).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 924) := by decide +kernel

private theorem areaRootpppppmpmSlice77 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 924) ((stepsRootpppppmpm.drop 924).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 936) := by decide +kernel

private theorem areaRootpppppmpmSlice78 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 936) ((stepsRootpppppmpm.drop 936).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 948) := by decide +kernel

private theorem areaRootpppppmpmSlice79 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 948) ((stepsRootpppppmpm.drop 948).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 960) := by decide +kernel

private theorem areaRootpppppmpmSlice80 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 960) ((stepsRootpppppmpm.drop 960).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 972) := by decide +kernel

private theorem areaRootpppppmpmSlice81 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 972) ((stepsRootpppppmpm.drop 972).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 984) := by decide +kernel

private theorem areaRootpppppmpmSlice82 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 984) ((stepsRootpppppmpm.drop 984).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 996) := by decide +kernel

private theorem areaRootpppppmpmSlice83 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 996) ((stepsRootpppppmpm.drop 996).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1008) := by decide +kernel

private theorem areaRootpppppmpmSlice84 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1008) ((stepsRootpppppmpm.drop 1008).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1020) := by decide +kernel

private theorem areaRootpppppmpmSlice85 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1020) ((stepsRootpppppmpm.drop 1020).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1032) := by decide +kernel

private theorem areaRootpppppmpmSlice86 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1032) ((stepsRootpppppmpm.drop 1032).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1044) := by decide +kernel

private theorem areaRootpppppmpmSlice87 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1044) ((stepsRootpppppmpm.drop 1044).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1056) := by decide +kernel

private theorem areaRootpppppmpmSlice88 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1056) ((stepsRootpppppmpm.drop 1056).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1068) := by decide +kernel

private theorem areaRootpppppmpmSlice89 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1068) ((stepsRootpppppmpm.drop 1068).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1080) := by decide +kernel

private theorem areaRootpppppmpmSlice90 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1080) ((stepsRootpppppmpm.drop 1080).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1092) := by decide +kernel

private theorem areaRootpppppmpmSlice91 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1092) ((stepsRootpppppmpm.drop 1092).take 12) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1104) := by decide +kernel

private theorem areaRootpppppmpmSlice92 :
    runArea tableRootpppppmpm (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1104) ((stepsRootpppppmpm.drop 1104).take 2) =
      some (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1106) := by decide +kernel

theorem recordsRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : RecordsHold A recordsRootpppppmpm := by
  have hsigns := signsRootpppppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppmpm_sound S hp) (ancestorsRootpppppmpm_sound S hp) seedsRootpppppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 12) :=
    S.run_area hsigns hbase areaRootpppppmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 24) :=
    S.run_area hsigns h0 areaRootpppppmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 36) :=
    S.run_area hsigns h1 areaRootpppppmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 48) :=
    S.run_area hsigns h2 areaRootpppppmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 60) :=
    S.run_area hsigns h3 areaRootpppppmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 72) :=
    S.run_area hsigns h4 areaRootpppppmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 84) :=
    S.run_area hsigns h5 areaRootpppppmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 96) :=
    S.run_area hsigns h6 areaRootpppppmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 108) :=
    S.run_area hsigns h7 areaRootpppppmpmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 120) :=
    S.run_area hsigns h8 areaRootpppppmpmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 132) :=
    S.run_area hsigns h9 areaRootpppppmpmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 144) :=
    S.run_area hsigns h10 areaRootpppppmpmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 156) :=
    S.run_area hsigns h11 areaRootpppppmpmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 168) :=
    S.run_area hsigns h12 areaRootpppppmpmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 180) :=
    S.run_area hsigns h13 areaRootpppppmpmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 192) :=
    S.run_area hsigns h14 areaRootpppppmpmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 204) :=
    S.run_area hsigns h15 areaRootpppppmpmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 216) :=
    S.run_area hsigns h16 areaRootpppppmpmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 228) :=
    S.run_area hsigns h17 areaRootpppppmpmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 240) :=
    S.run_area hsigns h18 areaRootpppppmpmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 252) :=
    S.run_area hsigns h19 areaRootpppppmpmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 264) :=
    S.run_area hsigns h20 areaRootpppppmpmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 276) :=
    S.run_area hsigns h21 areaRootpppppmpmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 288) :=
    S.run_area hsigns h22 areaRootpppppmpmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 300) :=
    S.run_area hsigns h23 areaRootpppppmpmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 312) :=
    S.run_area hsigns h24 areaRootpppppmpmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 324) :=
    S.run_area hsigns h25 areaRootpppppmpmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 336) :=
    S.run_area hsigns h26 areaRootpppppmpmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 348) :=
    S.run_area hsigns h27 areaRootpppppmpmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 360) :=
    S.run_area hsigns h28 areaRootpppppmpmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 372) :=
    S.run_area hsigns h29 areaRootpppppmpmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 384) :=
    S.run_area hsigns h30 areaRootpppppmpmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 396) :=
    S.run_area hsigns h31 areaRootpppppmpmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 408) :=
    S.run_area hsigns h32 areaRootpppppmpmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 420) :=
    S.run_area hsigns h33 areaRootpppppmpmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 432) :=
    S.run_area hsigns h34 areaRootpppppmpmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 444) :=
    S.run_area hsigns h35 areaRootpppppmpmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 456) :=
    S.run_area hsigns h36 areaRootpppppmpmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 468) :=
    S.run_area hsigns h37 areaRootpppppmpmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 480) :=
    S.run_area hsigns h38 areaRootpppppmpmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 492) :=
    S.run_area hsigns h39 areaRootpppppmpmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 504) :=
    S.run_area hsigns h40 areaRootpppppmpmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 516) :=
    S.run_area hsigns h41 areaRootpppppmpmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 528) :=
    S.run_area hsigns h42 areaRootpppppmpmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 540) :=
    S.run_area hsigns h43 areaRootpppppmpmSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 552) :=
    S.run_area hsigns h44 areaRootpppppmpmSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 564) :=
    S.run_area hsigns h45 areaRootpppppmpmSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 576) :=
    S.run_area hsigns h46 areaRootpppppmpmSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 588) :=
    S.run_area hsigns h47 areaRootpppppmpmSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 600) :=
    S.run_area hsigns h48 areaRootpppppmpmSlice49
  have h50 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 612) :=
    S.run_area hsigns h49 areaRootpppppmpmSlice50
  have h51 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 624) :=
    S.run_area hsigns h50 areaRootpppppmpmSlice51
  have h52 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 636) :=
    S.run_area hsigns h51 areaRootpppppmpmSlice52
  have h53 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 648) :=
    S.run_area hsigns h52 areaRootpppppmpmSlice53
  have h54 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 660) :=
    S.run_area hsigns h53 areaRootpppppmpmSlice54
  have h55 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 672) :=
    S.run_area hsigns h54 areaRootpppppmpmSlice55
  have h56 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 684) :=
    S.run_area hsigns h55 areaRootpppppmpmSlice56
  have h57 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 696) :=
    S.run_area hsigns h56 areaRootpppppmpmSlice57
  have h58 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 708) :=
    S.run_area hsigns h57 areaRootpppppmpmSlice58
  have h59 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 720) :=
    S.run_area hsigns h58 areaRootpppppmpmSlice59
  have h60 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 732) :=
    S.run_area hsigns h59 areaRootpppppmpmSlice60
  have h61 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 744) :=
    S.run_area hsigns h60 areaRootpppppmpmSlice61
  have h62 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 756) :=
    S.run_area hsigns h61 areaRootpppppmpmSlice62
  have h63 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 768) :=
    S.run_area hsigns h62 areaRootpppppmpmSlice63
  have h64 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 780) :=
    S.run_area hsigns h63 areaRootpppppmpmSlice64
  have h65 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 792) :=
    S.run_area hsigns h64 areaRootpppppmpmSlice65
  have h66 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 804) :=
    S.run_area hsigns h65 areaRootpppppmpmSlice66
  have h67 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 816) :=
    S.run_area hsigns h66 areaRootpppppmpmSlice67
  have h68 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 828) :=
    S.run_area hsigns h67 areaRootpppppmpmSlice68
  have h69 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 840) :=
    S.run_area hsigns h68 areaRootpppppmpmSlice69
  have h70 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 852) :=
    S.run_area hsigns h69 areaRootpppppmpmSlice70
  have h71 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 864) :=
    S.run_area hsigns h70 areaRootpppppmpmSlice71
  have h72 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 876) :=
    S.run_area hsigns h71 areaRootpppppmpmSlice72
  have h73 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 888) :=
    S.run_area hsigns h72 areaRootpppppmpmSlice73
  have h74 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 900) :=
    S.run_area hsigns h73 areaRootpppppmpmSlice74
  have h75 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 912) :=
    S.run_area hsigns h74 areaRootpppppmpmSlice75
  have h76 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 924) :=
    S.run_area hsigns h75 areaRootpppppmpmSlice76
  have h77 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 936) :=
    S.run_area hsigns h76 areaRootpppppmpmSlice77
  have h78 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 948) :=
    S.run_area hsigns h77 areaRootpppppmpmSlice78
  have h79 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 960) :=
    S.run_area hsigns h78 areaRootpppppmpmSlice79
  have h80 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 972) :=
    S.run_area hsigns h79 areaRootpppppmpmSlice80
  have h81 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 984) :=
    S.run_area hsigns h80 areaRootpppppmpmSlice81
  have h82 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 996) :=
    S.run_area hsigns h81 areaRootpppppmpmSlice82
  have h83 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1008) :=
    S.run_area hsigns h82 areaRootpppppmpmSlice83
  have h84 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1020) :=
    S.run_area hsigns h83 areaRootpppppmpmSlice84
  have h85 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1032) :=
    S.run_area hsigns h84 areaRootpppppmpmSlice85
  have h86 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1044) :=
    S.run_area hsigns h85 areaRootpppppmpmSlice86
  have h87 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1056) :=
    S.run_area hsigns h86 areaRootpppppmpmSlice87
  have h88 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1068) :=
    S.run_area hsigns h87 areaRootpppppmpmSlice88
  have h89 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1080) :=
    S.run_area hsigns h88 areaRootpppppmpmSlice89
  have h90 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1092) :=
    S.run_area hsigns h89 areaRootpppppmpmSlice90
  have h91 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1104) :=
    S.run_area hsigns h90 areaRootpppppmpmSlice91
  have h92 : RecordsHold A (recordsThrough seedsRootpppppmpm stepsRootpppppmpm 1106) :=
    S.run_area hsigns h91 areaRootpppppmpmSlice92
  exact h92

def factorsRootpppppmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,7),6,0,1,false⟩,1169,30,15,1162,0,48,1154⟩,[((931833343/25000000000),[]),((93/1000),[0,1]),((-52513/125000),[0,6]),((82997/500000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,1,7,true⟩,1169,30,15,1162,1117,1128,0⟩,[((93/1000),[0,1]),((-52513/125000),[0,6]),((29263/125000),[0,8]),((-93/1000),[1,9]),((52513/125000),[6,9]),((-52513/125000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,3,7,false⟩,1169,30,15,1162,1170,1172,0⟩,[((-93/1000),[1,2]),((93/1000),[1,9]),((52513/125000),[2,6]),((-29263/125000),[2,8]),((-52513/125000),[6,9]),((-52513/125000),[7]),((52513/125000),[7,8]),((29263/125000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,3,8,true⟩,1169,30,15,1162,1094,26,39⟩,[((-633423/100000000),[]),((93/1000),[1,2]),((-93/1000),[1,11]),((-52513/125000),[2,6]),((82997/500000),[2,8]),((6811/100000),[2,10]),((52513/125000),[6,11]),((52513/125000),[7]),((-52513/125000),[7,10]),((-82997/500000),[8,11]),((-82997/500000),[9]),((82997/500000),[9,10]),((-6811/100000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,3,9),5,0,9,true⟩,55,1139,14,1096,0,1124,0⟩,[((93/1000),[2,12]),((939346111573/1000000000000),[4,13]),((-939346111573/1000000000000),[5,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,3,9),7,0,1,false⟩,55,1106,1125,1170,0,49,50⟩,[((71974934427239919/1000000000000000000),[]),((252481/500000),[0]),((-939346111573/1000000000000),[0,8]),((39909/250000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(0,8,9),7,3,9,false⟩,57,47,1125,1113,1124,1141,0⟩,[((957651903147/1000000000000),[2,8]),((-252481/500000),[2,10]),((-359689903147/1000000000000),[2,12]),((-957651903147/1000000000000),[8,13]),((-957651903147/1000000000000),[9]),((957651903147/1000000000000),[9,12]),((252481/500000),[10,13]),((252481/500000),[11]),((-252481/500000),[11,12]),((359689903147/1000000000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,7),6,2,7,false⟩,1171,30,1150,1163,1128,0,0⟩,[((93/1000),[0,1]),((-93/1000),[0,8]),((-62937/125000),[1,7]),((6414/15625),[1,9]),((-62937/125000),[6,9]),((62937/125000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,0,1,true⟩,61,1140,31,1164,1146,1116,2⟩,[((-4212093169479/1000000000000000),[]),((-93/1000),[0]),((-7371/15625),[0,1]),((828503324403/1000000000000),[0,6]),((-54617/250000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,0,2,false⟩,61,1140,31,1164,0,1119,1122⟩,[((-93/1000),[1,2]),((828503324403/1000000000000),[1,7]),((-54617/250000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,2,9,true⟩,61,1140,31,1164,0,1131,0⟩,[((-93/1000),[1,2]),((828503324403/1000000000000),[1,7]),((-735503324403/1000000000000),[1,13]),((93/1000),[2,12]),((828503324403/1000000000000),[6,13]),((-828503324403/1000000000000),[7,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,61,1106,1133,1172,1146,1116,2⟩,[((-4139181169479/1000000000000000),[]),((-378591/1000000),[0]),((-186153/1000000),[0,1]),((828503324403/1000000000000),[0,8]),((-54813/250000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,4,9,false⟩,61,1106,1133,1172,1129,35,0⟩,[((-378591/1000000),[]),((-186153/1000000),[1]),((186153/1000000),[1,13]),((378591/1000000),[2,3]),((-378591/1000000),[2,12]),((-828503324403/1000000000000),[3,9]),((263759324403/1000000000000),[3,13]),((828503324403/1000000000000),[8]),((-828503324403/1000000000000),[8,13]),((828503324403/1000000000000),[9,12]),((-263759324403/1000000000000),[12]),((378591/1000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,7,9),6,0,2,false⟩,1130,1151,31,30,0,1120,1122⟩,[((21253/50000),[1,7]),((-93/1000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),7,3,9,false⟩,65,47,1133,1173,1131,1141,0⟩,[((-93/1000),[1,2]),((93/1000),[1,13]),((750074943/976562500),[2,8]),((-378591/1000000),[2,10]),((-4632589713/15625000000),[2,12]),((-750074943/976562500),[8,13]),((-750074943/976562500),[9]),((750074943/976562500),[9,12]),((378591/1000000),[10,13]),((378591/1000000),[11]),((-378591/1000000),[11,12]),((4632589713/15625000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,8,9),7,4,9,false⟩,65,47,1133,1173,1129,42,0⟩,[((-93/1000),[1]),((93/1000),[1,13]),((-750074943/976562500),[3,9]),((378591/1000000),[3,11]),((4632589713/15625000000),[3,13]),((750074943/976562500),[8]),((-750074943/976562500),[8,13]),((750074943/976562500),[9,12]),((-378591/1000000),[10]),((378591/1000000),[10,13]),((-378591/1000000),[11,12]),((-4632589713/15625000000),[12])]⟩,
   ⟨.endpoint (2,3,7) true 1160,[((3297/12500),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,7,8) false 1135,[((148243/500000),[]),(1,[1,9]),((-1),[1,11]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,2,6) true 1149,[((26847/125000),[]),(1,[0,1]),((-1),[0,6]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,2,5) true 1153,[((210329/1000000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 1078,[((58731/250000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,1,5) false 1152,[((190963/1000000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,5,8) false 1159,[((136593/500000),[]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (2,3,7) true 1172,[((-54813/250000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 1131,[((-781229/1000000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 1164,[((-54617/250000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 1133,[((-378591/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 1136,[((-359657/500000),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,5,7) false 1132,[((-280897/1000000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) false 30,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 1165,[((-10579/50000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 31,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 1174,[((430237/500000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,8) true 34,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 35,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,5) true 1138,[((290833/500000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,4,6) true 1089,[((67537/100000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 39,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 1106,[((-186153/1000000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,8) true 1095,[((-84429/500000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,9) false 1139,[((-119623/200000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,7) false 38,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,9) false 1140,[((-7371/15625),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 19,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,9) true 21,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,2,7) true 1120,[((-1092/3125),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 1121,[((-252997/1000000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 1156,[((-59219/500000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 1162,[((-82997/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 1094,[((-78727/500000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,9) true 1124,[((-837143/1000000),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,1,3) false 1116,[((-270287/500000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,8) false 1118,[((-540307/1000000),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 1077,[((-60091/200000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,9) true 1125,[((-252481/500000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,8,9) true 1127,[((-859219/1000000),[]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (0,5,7) false 13,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,8) false 1157,[((-87459/500000),[]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (0,5,9) true 14,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,5,6) false 12,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 15,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,9) true 1126,[((-175119/500000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (7,8,9) true 47,[((-93/1000),[]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (5,6,7) true 43,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,7,5,0) [6] true (.standard 0),(0,2,7),(2,5,7),(0,2,5),true,false,true,(2697/5000),1169,1132⟩,[((-14750744161/125000000000),[]),((1864/15625),[1,5]),((161601/1000000),[1,9]),((-52513/125000),[4,9]),((52513/125000),[5,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,7,5,0) [6] true (.standard 0),(0,2,7),(2,5,7),(0,2,5),true,false,true,(2697/5000),1120,1158⟩,[((-9732177/78125000),[]),((4749/25000),[1,5]),((16653/100000),[1,9]),((-1092/3125),[4,9]),((1092/3125),[5,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,6,8,3) [7] true (.standard 0),(3,4,6),(4,6,8),(3,4,8),true,true,true,(2697/5000),1089,1168⟩,[((31567671781/100000000000),[]),((-467413/1000000),[2,3]),((-71987/1000000),[2,6]),((2697/5000),[2,10]),((252643/1000000),[3,7]),((21477/100000),[3,11]),((-252643/1000000),[6]),((32463/100000),[6,11]),((71987/1000000),[7]),((-32463/100000),[7,10]),((-21477/100000),[10]),((-2697/5000),[11])]⟩]

def polynomialsRootpppppmpm : List Polynomial := factorsRootpppppmpm.map PhysicalFactor.polynomial

theorem factorsRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : ∀ p ∈ polynomialsRootpppppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppmpm_sound S hp) (signsRootpppppmpm_sound S hp) (recordsRootpppppmpm_sound S hp)
  decide +kernel

def midRootpppppmpm : Box := [((529881/1000000),(812403/1000000)),((104617/250000),(305097/500000)),((529881/1000000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(365327/1000000)),((76203/500000),(507593/1000000)),((40339/125000),(197451/250000)),((37733/200000),(18149/31250)),((214641/500000),(197451/250000)),((103203/250000),(195119/250000)),((925917/1000000),1),((369959/1000000),(9588/15625)),((114467/1000000),(117593/500000)),((872617/1000000),1)]

def boxRootpppppmpm : Box := [((742047/1000000),(2422/3125)),((101347/200000),(507547/1000000)),((30999/40000),(775817/1000000)),((244127/500000),(266027/500000)),((122843/1000000),(126663/1000000)),((284047/1000000),(322797/1000000)),((220583/500000),(118761/250000)),((69681/200000),(75289/200000)),((614821/1000000),(660261/1000000)),((320777/500000),(664253/1000000)),((999661/1000000),1),((582469/1000000),(583311/1000000)),((14831/125000),(29807/250000)),((499657/500000),1)]

def cutsRootpppppmpm : List Cut := [
   ⟨48,11,true,(414617/1000000)⟩,
   ⟨51,2,true,(572071/1000000)⟩,
   ⟨58,13,true,(453339/500000)⟩,
   ⟨54,0,true,(540307/1000000)⟩,
   ⟨53,0,true,(270287/500000)⟩,
   ⟨24,2,true,(574539/1000000)⟩,
   ⟨28,1,false,(544677/1000000)⟩,
   ⟨28,10,true,(951237/1000000)⟩,
   ⟨28,11,true,(113307/250000)⟩,
   ⟨28,12,false,(193933/1000000)⟩,
   ⟨28,13,true,(916147/1000000)⟩,
   ⟨25,2,true,(131379/200000)⟩,
   ⟨25,12,false,(86329/500000)⟩,
   ⟨25,13,true,(918707/1000000)⟩,
   ⟨49,5,true,(108723/500000)⟩,
   ⟨19,5,false,(502617/1000000)⟩,
   ⟨36,5,false,(474223/1000000)⟩,
   ⟨21,4,false,(17663/50000)⟩,
   ⟨44,4,false,(56883/200000)⟩,
   ⟨44,5,false,(470929/1000000)⟩,
   ⟨50,7,true,(76189/250000)⟩,
   ⟨20,7,false,(561391/1000000)⟩,
   ⟨31,6,false,(335977/500000)⟩,
   ⟨37,7,false,(254863/500000)⟩,
   ⟨56,6,true,(184917/500000)⟩,
   ⟨18,6,false,(634919/1000000)⟩,
   ⟨26,6,false,(282707/500000)⟩,
   ⟨47,1,true,(223863/500000)⟩,
   ⟨47,9,true,(320777/500000)⟩,
   ⟨17,8,true,(233003/500000)⟩,
   ⟨38,8,false,(370537/500000)⟩,
   ⟨33,9,false,(768977/1000000)⟩,
   ⟨16,8,true,(559189/1000000)⟩,
   ⟨27,8,true,(8907/15625)⟩,
   ⟨65,8,false,(699507/1000000)⟩,
   ⟨65,9,false,(175503/250000)⟩,
   ⟨65,11,true,(121941/250000)⟩,
   ⟨30,6,false,(262311/500000)⟩,
   ⟨60,5,true,(923/4000)⟩,
   ⟨22,5,false,(58833/125000)⟩,
   ⟨61,4,true,(119413/1000000)⟩,
   ⟨64,6,true,(192561/500000)⟩,
   ⟨57,8,true,(289199/500000)⟩,
   ⟨29,4,false,(7761/31250)⟩,
   ⟨41,5,false,(323523/1000000)⟩,
   ⟨43,7,false,(20497/50000)⟩,
   ⟨39,2,true,(89633/125000)⟩,
   ⟨39,9,false,(691503/1000000)⟩,
   ⟨59,4,false,(51947/250000)⟩,
   ⟨59,5,true,(24247/100000)⟩,
   ⟨62,5,true,(123319/500000)⟩,
   ⟨62,6,true,(199973/500000)⟩,
   ⟨68,0,true,(89633/125000)⟩,
   ⟨67,3,false,(544677/1000000)⟩,
   ⟨69,4,false,(10147/50000)⟩,
   ⟨69,5,true,(255903/1000000)⟩,
   ⟨70,5,true,(65179/250000)⟩,
   ⟨0,6,false,(520703/1000000)⟩,
   ⟨1,7,false,(404429/1000000)⟩,
   ⟨3,6,false,(25777/50000)⟩,
   ⟨4,4,true,(119641/1000000)⟩,
   ⟨5,8,false,(336883/500000)⟩,
   ⟨6,11,true,(30967/62500)⟩,
   ⟨7,6,false,(498797/1000000)⟩,
   ⟨8,6,true,(50453/125000)⟩,
   ⟨9,7,true,(40343/125000)⟩,
   ⟨11,8,true,(593997/1000000)⟩,
   ⟨12,9,false,(689591/1000000)⟩,
   ⟨13,7,true,(341373/1000000)⟩,
   ⟨14,11,true,(496579/1000000)⟩,
   ⟨15,11,true,(102597/200000)⟩,
   ⟨52,13,true,(919223/1000000)⟩,
   ⟨28,10,true,(962541/1000000)⟩,
   ⟨28,13,true,(466087/500000)⟩,
   ⟨25,12,false,(82951/500000)⟩,
   ⟨45,0,false,(783827/1000000)⟩,
   ⟨45,3,true,(443163/1000000)⟩,
   ⟨45,13,true,(236817/250000)⟩,
   ⟨47,1,true,(101347/200000)⟩,
   ⟨38,2,true,(742047/1000000)⟩,
   ⟨38,11,false,(583341/1000000)⟩,
   ⟨23,8,false,(84043/125000)⟩,
   ⟨63,6,true,(26807/62500)⟩,
   ⟨32,6,true,(109359/250000)⟩,
   ⟨27,8,true,(614821/1000000)⟩,
   ⟨65,8,false,(660261/1000000)⟩,
   ⟨65,9,false,(664253/1000000)⟩,
   ⟨65,11,true,(270583/500000)⟩,
   ⟨65,13,true,(475423/500000)⟩,
   ⟨30,6,false,(118761/250000)⟩,
   ⟨61,4,true,(122843/1000000)⟩,
   ⟨29,4,false,(11131/62500)⟩,
   ⟨41,5,false,(322797/1000000)⟩,
   ⟨43,7,false,(398857/1000000)⟩,
   ⟨62,4,false,(35353/200000)⟩,
   ⟨62,5,true,(284047/1000000)⟩,
   ⟨42,7,false,(394577/1000000)⟩,
   ⟨66,7,false,(378209/1000000)⟩,
   ⟨68,0,true,(742047/1000000)⟩,
   ⟨68,2,false,(783827/1000000)⟩,
   ⟨71,3,false,(266027/500000)⟩,
   ⟨2,7,false,(75289/200000)⟩,
   ⟨8,6,true,(437451/1000000)⟩,
   ⟨10,6,true,(220583/500000)⟩,
   ⟨13,7,true,(69681/200000)⟩,
   ⟨55,12,true,(14831/125000)⟩,
   ⟨24,10,true,(965941/1000000)⟩,
   ⟨28,1,false,(507547/1000000)⟩,
   ⟨28,10,true,(999661/1000000)⟩,
   ⟨28,11,true,(582469/1000000)⟩,
   ⟨28,12,false,(29807/250000)⟩,
   ⟨28,13,true,(499657/500000)⟩,
   ⟨34,2,true,(749331/1000000)⟩,
   ⟨35,2,false,(775817/1000000)⟩,
   ⟨35,3,true,(244127/500000)⟩,
   ⟨45,0,false,(2422/3125)⟩,
   ⟨40,2,true,(30999/40000)⟩,
   ⟨40,4,false,(126663/1000000)⟩,
   ⟨40,11,false,(583311/1000000)⟩]

theorem midRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : midRootpppppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : boxRootpppppmpm.Holds x := by
  have hb := midRootpppppmpm_sound S hp
  have hf := factorsRootpppppmpm_sound S hp
  have b0 : Box.Holds [((270287/500000),(812403/1000000)),((223863/500000),(544677/1000000)),((131379/200000),(812403/1000000)),((46647/125000),(305097/500000)),((114467/1000000),(56883/200000)),((108723/500000),(470929/1000000)),((184917/500000),(282707/500000)),((76189/250000),(254863/500000)),((233003/500000),(370537/500000)),((320777/500000),(768977/1000000)),((951237/1000000),1),((113307/250000),(9588/15625)),((114467/1000000),(86329/500000)),((918707/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((89633/125000),(812403/1000000)),((223863/500000),(544677/1000000)),((89633/125000),(812403/1000000)),((46647/125000),(544677/1000000)),((119641/1000000),(10147/50000)),((65179/250000),(323523/1000000)),((199973/500000),(498797/1000000)),((76189/250000),(404429/1000000)),((289199/500000),(336883/500000)),((320777/500000),(691503/1000000)),((951237/1000000),1),((30967/62500),(9588/15625)),((114467/1000000),(86329/500000)),((918707/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppppmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((89633/125000),(783827/1000000)),((101347/200000),(544677/1000000)),((742047/1000000),(812403/1000000)),((443163/1000000),(544677/1000000)),((122843/1000000),(35353/200000)),((284047/1000000),(322797/1000000)),((109359/250000),(118761/250000)),((341373/1000000),(398857/1000000)),((614821/1000000),(660261/1000000)),((320777/500000),(664253/1000000)),((962541/1000000),1),((270583/500000),(583341/1000000)),((114467/1000000),(82951/500000)),((475423/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppppmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((742047/1000000),(2422/3125)),((101347/200000),(507547/1000000)),((30999/40000),(775817/1000000)),((244127/500000),(266027/500000)),((122843/1000000),(126663/1000000)),((284047/1000000),(322797/1000000)),((220583/500000),(118761/250000)),((69681/200000),(75289/200000)),((614821/1000000),(660261/1000000)),((320777/500000),(664253/1000000)),((999661/1000000),1),((582469/1000000),(583311/1000000)),((14831/125000),(29807/250000)),((499657/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppppmpm.drop 96).take 23) (by decide +kernel)
  exact b3

theorem terminalRootpppppmpm_checked : emptyBox polynomialsRootpppppmpm[46]! boxRootpppppmpm = true := by decide +kernel

theorem caseRootpppppmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppppmpm) : False :=
  by
  apply emptyBox_sound terminalRootpppppmpm_checked (boxRootpppppmpm_sound S hp)
  apply factorsRootpppppmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpppppmpm) (n := 46) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
