module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmppm

/-! Exact signed and affine deductions for rootppppmmppmm. -/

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

def pathRootppppmmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,7) false]

def inputRootppppmmppmm : Box := [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)]

theorem inputRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : inputRootppppmmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmm) (by decide +kernel) hp))) (boxRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmppmm : List SignStep := [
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
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true)]

def tableRootppppmmppmm : List SFact := conclusions (initial ++ pathRootppppmmppmm) traceRootppppmmppmm

theorem signsRootppppmmppmm_checked :
    replaySigns inputRootppppmmppmm (initial ++ pathRootppppmmppmm) traceRootppppmmppmm = some tableRootppppmmppmm := by decide +kernel

theorem signsRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : AllHold (SFact.Holds V) tableRootppppmmppmm :=
  S.stage_signs hp (inputRootppppmmppmm_sound S hp) signsRootppppmmppmm_checked

def seedsRootppppmmppmm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(347/500)⟩ 0,(347/500)),
   (.floor (0,1,3) false,(409403/500000)),
   (.floor (0,1,4) false,(63352248429/125000000000)),
   (.floor (0,1,8) false,(383756767871/500000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.floor (0,2,4) true,(197213/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨27,true,(206779/500000)⟩ 1,(206779/500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(93314683571/125000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.floor (0,3,9) true,(15070696303/20000000000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.floor (0,8,9) true,(395389006369/500000000000)),
   (.floor (1,2,3) true,(409403/500000)),
   (.floor (1,2,4) true,(199811991/312500000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨178,true,(125031/1000000)⟩ 3,(125031/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨279,true,(143431/1000000)⟩ 4,(143431/1000000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,7) false .box,(7115685829/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(61647751571/125000000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(45672200887/50000000000)),
   (.cap (0,4,6) false .box,(175041656933/250000000000)),
   (.cap (0,4,8) false .box,(233636082493/250000000000)),
   (.cap (1,2,3) true .box,(219939802787/250000000000)),
   (.cap (1,3,4) true .box,(90597/500000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,3,9) true .box,(90597/500000)),
   (.cap (2,3,4) true .box,(9015036473/25000000000)),
   (.cap (2,3,7) true .box,(107864003109/200000000000)),
   (.cap (2,3,8) false .box,(4085766587/25000000000)),
   (.cap (2,3,9) true .box,(406074161389/500000000000)),
   (.cap (2,4,8) false .box,(714444957/2500000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,9) true .box,(7333260329/50000000000))]

def ancestorsRootppppmmppmm : Array Endpoint := #[
   recordAt recordsRootppppmmppm 54,
   recordAt recordsRootppppmmppm 246,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmmppm 16,
   recordAt recordsRootppppmmppm 239]

theorem seedsRootppppmmppmm_checked :
    (seedsRootppppmmppmm.all (fun (b,v) => b.check inputRootppppmmppmm tableRootppppmmppmm ancestorsRootppppmmppmm v)) = true := by decide +kernel

theorem ancestorsRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : RecordsHold A ancestorsRootppppmmppmm := by
  intro i hi
  have h : i < 5 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmm) (by decide +kernel) hp)) 54
  · exact S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmm) (by decide +kernel) hp)) 246
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmppmm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmm) (by decide +kernel) hp)) 16
  · exact S.area_record (recordsRootppppmmppm_sound S (scope_sound (earlier := pathRootppppmmppm) (later := pathRootppppmmppmm) (by decide +kernel) hp)) 239

def stepsRootppppmmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,4,18,0,35],⟨129,true,(90689/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [20,4,21,3,36],⟨189,true,(18227/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [25,26,22,28,49],⟨269,true,(72203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,3,4⟩)) [29,4,19,13,47],⟨49,true,(217247/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,57,14,42],⟨279,true,(22709/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [34,16,56,23,21,24,51],⟨178,true,(19313/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,59,18,8,4,23,41],⟨127,true,(61419/250000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,3,4) [5,6,7] true)) [38],⟨234,true,(142539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (2,8,3,7) [6] false)) [50],⟨237,true,(285569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (2,8,4,7) [6] false)) [52],⟨247,true,(81611/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (2,8,4,9) [6,7] false)) [52],⟨249,true,(229111/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (3,4,9,6) [7] false)) [54],⟨369,true,(151167/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [62],⟨124,false,(857461/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,2,true⟩) [38,64,14,8,38],⟨27,false,(623217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,8,true⟩) [38,64,14,8,9,43],⟨78,false,(652433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,1,2,true⟩) [38,64,14,8,0,67],⟨127,false,(239419/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,1,3,true⟩) [38,64,14,8,1,16,45],⟨137,true,(110153/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,1,4,true⟩) [38,64,14,8,2,17],⟨147,true,(2021/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,1,9,true⟩) [38,64,14,8,4,55,19],⟨179,true,(20469/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,3,true⟩) [38,64,14,8,37,48],⟨237,false,(497619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [44,63,71,61,55,51],⟨279,false,(96991/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,9,false⟩) [44,63,71,61,18,25],⟨379,true,(125911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,61,19,65,29],⟨479,true,(17341/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,2,false⟩) [74,31,26,22,16,61],⟨126,true,(198941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [74,31,26,22,25,59],⟨269,true,(81827/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [51,66,79,22,38,39,58],⟨46,false,(325573/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [51,66,79,22,51],⟨369,false,(111099/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [81,33,76,31,16,78,55],⟨127,true,(11683/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [82,1,71,0,44],⟨17,true,(358733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,7,8,9⟩)) [60,4,73,3,36],⟨189,true,(163231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [22,0,78,5,44],⟨26,true,(115149/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [63,0,82,5,44],⟨27,true,(18227/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [59,85,26,10,68],⟨269,true,(178533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,6,9⟩)) [63,33,26,76,75],⟨367,true,(98637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,87,14,80],⟨279,true,(200223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [86,18,89,1,10,71,44],⟨79,true,(342079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [34,16,84,63,73,24,51],⟨178,true,(162877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 7 8)) [83,27,91,85,3,26,69],⟨126,true,(218031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,85,15,26,90,27,69],⟨269,true,(48577/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,33,18,26,55,88,51],⟨167,true,(25911/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,89,44],⟨79,true,(366411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,93],⟨369,false,(524841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,89,77],⟨249,true,(502173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [76,88,33],⟨369,true,(79387/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,82,19,97,29],⟨479,true,(144231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,98,93,22,5,10],⟨26,true,(10061/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [51,98,93,22,38,39,58],⟨46,false,(636567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [96,33,76,88,16,92,55],⟨127,true,(303121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,102,100,68],⟨126,true,(225899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,6⟩)) [63,94,26,71,70],⟨367,true,(98657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,93,14,101],⟨279,true,(207113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,100,15,26,95,27,69],⟨269,true,(100401/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,33,18,26,55,104,51],⟨167,true,(3239/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,105,44],⟨79,true,(372823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [104,71,107],⟨136,true,(33837/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [32,72,107],⟨146,true,(4803/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,106],⟨369,false,(518347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,105,99],⟨249,true,(257283/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [76,104,33],⟨369,true,(4962/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,102,19,112,29],⟨479,true,(145783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,113,106,22,5,10],⟨26,true,(128537/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [51,113,106,22,38,39,58],⟨46,false,(316739/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [111,33,76,104,16,103,55],⟨127,true,(306557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,117,115,68],⟨126,true,(46003/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [30,1,109,11,46],⟨36,true,(69519/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,6⟩)) [63,107,26,71,70],⟨367,true,(4933/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,106,14,116],⟨279,true,(209077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,115,15,26,108,27,69],⟨269,true,(202507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,120,5,107,1,26,44],⟨67,true,(66647/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,121,44],⟨79,true,(374651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [32,14,123],⟨46,true,(113147/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [120,71,107],⟨136,true,(338373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,122],⟨369,false,(258321/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,121,114],⟨249,true,(259041/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [76,120,33],⟨369,true,(317571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,118,2,38,39],⟨46,false,(631909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [44,22,126,118,44],⟨126,false,(448387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,117,19,128,29],⟨479,true,(146223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,122,22,5,10],⟨26,true,(258531/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [127,33,76,120,16,118,55],⟨127,true,(307973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,134,133,68],⟨126,true,(5783/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,122,14,130],⟨279,true,(209847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,133,15,26,124,27,69],⟨269,true,(6343/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,136,44],⟨79,true,(46921/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,137],⟨369,false,(516173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,136,132],⟨249,true,(129823/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,135,2,38,39],⟨46,false,(631337/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,134,19,140,29],⟨479,true,(1171/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,137,22,5,10],⟨26,true,(64733/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [139,33,76,120,16,135,55],⟨127,true,(308407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,144,143,68],⟨126,true,(115849/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,137,14,141],⟨279,true,(105053/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,143,15,26,138,27,69],⟨269,true,(40627/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,146,44],⟨79,true,(375609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,147],⟨369,false,(258007/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,146,142],⟨249,true,(519703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,145,2,38,39],⟨46,false,(631171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,144,19,150,29],⟨479,true,(73213/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,147,22,5,10],⟨26,true,(64767/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [149,33,76,120,16,145,55],⟨127,true,(154269/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,154,153,68],⟨126,true,(11591/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,147,14,151],⟨279,true,(42037/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,153,15,26,148,27,69],⟨269,true,(203189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,156,44],⟨79,true,(187841/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,157],⟨369,false,(12899/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,156,152],⟨249,true,(519833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,155,2,38,39],⟨46,false,(631117/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,154,19,160,29],⟨479,true,(73221/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,157,22,5,10],⟨26,true,(129557/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [159,33,76,120,16,155,55],⟨127,true,(308581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,164,163,68],⟨126,true,(11593/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,157,14,161],⟨279,true,(210211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,163,15,26,158,27,69],⟨269,true,(101603/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,166,44],⟨79,true,(187853/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,167],⟨369,false,(515943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,166,162],⟨249,true,(4159/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,165,2,38,39],⟨46,false,(631099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,164,19,170,29],⟨479,true,(9153/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,167,22,5,10],⟨26,true,(32391/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [169,33,76,120,16,165,55],⟨127,true,(61719/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,174,173,68],⟨126,true,(231873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,167,14,171],⟨279,true,(210219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,173,15,26,168,27,69],⟨269,true,(203211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,176,44],⟨79,true,(187857/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,177],⟨369,false,(257969/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,176,172],⟨249,true,(519889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,175,2,38,39],⟨46,false,(315547/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,174,19,180,29],⟨479,true,(146449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,177,22,5,10],⟨26,true,(259133/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [179,33,76,120,16,175,55],⟨127,true,(1543/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,184,183,68],⟨126,true,(115939/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,177,14,181],⟨279,true,(210221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,183,15,26,178,27,69],⟨269,true,(203213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,187],⟨369,false,(16123/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,186,182],⟨249,true,(129973/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [44,63,71,184,19,189,29],⟨479,true,(2929/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,187,22,5,10],⟨26,true,(129567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [188,33,76,120,16,185,55],⟨127,true,(308601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [190,32,33],⟨469,true,(6649/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,192,191,68],⟨126,true,(231879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [44,22,126,194,2,38,39],⟨46,false,(631091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [26,58,33,6,187,14,195],⟨279,true,(210223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,76,5,73,1,196,44],⟨79,true,(187859/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [64,196,190],⟨249,true,(103979/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [34,191,15,26,197,27,69],⟨269,true,(101607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [51,22,199],⟨369,false,(103187/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [51,129,199,22,5,10],⟨26,true,(51827/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [51,129,199,22,44,18],⟨136,false,(272561/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [51,129,199,22,53,54],⟨469,false,(528227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [200,33,76,120,16,194,55],⟨127,true,(154301/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [63,0,204,5,44],⟨27,true,(468713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [26,0,204,201,68],⟨126,true,(5797/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [204,68,0],⟨17,true,(75877/200000)⟩⟩]

def recordsRootppppmmppmm : Array Endpoint := recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 153

private theorem areaRootppppmmppmmSlice0 :
    runArea tableRootppppmmppmm (seedRecords seedsRootppppmmppmm) ((stepsRootppppmmppmm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 20) := by decide +kernel

private theorem areaRootppppmmppmmSlice1 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 20) ((stepsRootppppmmppmm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 40) := by decide +kernel

private theorem areaRootppppmmppmmSlice2 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 40) ((stepsRootppppmmppmm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 60) := by decide +kernel

private theorem areaRootppppmmppmmSlice3 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 60) ((stepsRootppppmmppmm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 80) := by decide +kernel

private theorem areaRootppppmmppmmSlice4 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 80) ((stepsRootppppmmppmm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 100) := by decide +kernel

private theorem areaRootppppmmppmmSlice5 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 100) ((stepsRootppppmmppmm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 120) := by decide +kernel

private theorem areaRootppppmmppmmSlice6 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 120) ((stepsRootppppmmppmm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 140) := by decide +kernel

private theorem areaRootppppmmppmmSlice7 :
    runArea tableRootppppmmppmm (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 140) ((stepsRootppppmmppmm.drop 140).take 13) =
      some (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 153) := by decide +kernel

theorem recordsRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : RecordsHold A recordsRootppppmmppmm := by
  have hsigns := signsRootppppmmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmppmm_sound S hp) (ancestorsRootppppmmppmm_sound S hp) seedsRootppppmmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 20) :=
    S.run_area hsigns hbase areaRootppppmmppmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 40) :=
    S.run_area hsigns h0 areaRootppppmmppmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 60) :=
    S.run_area hsigns h1 areaRootppppmmppmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 80) :=
    S.run_area hsigns h2 areaRootppppmmppmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 100) :=
    S.run_area hsigns h3 areaRootppppmmppmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 120) :=
    S.run_area hsigns h4 areaRootppppmmppmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 140) :=
    S.run_area hsigns h5 areaRootppppmmppmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmppmm stepsRootppppmmppmm 153) :=
    S.run_area hsigns h6 areaRootppppmmppmmSlice7
  exact h7

def factorsRootppppmmppmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,1),7,1,3,true⟩,35,71,207,12,1,0,0⟩,[((769607/1000000),[0]),((-10997/12500),[0,8]),((10997/12500),[2,8]),((-10997/12500),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,4,9,false⟩,35,71,207,12,58,29,19⟩,[((-203513323/500000000),[]),((93/1000),[0,3]),((-93/1000),[0,12]),((75877/200000),[2,3]),((-75877/200000),[2,12]),((-10997/12500),[3,9]),((148611/500000),[3,13]),((10997/12500),[8]),((-10997/12500),[8,13]),((10997/12500),[9,12]),((-148611/500000),[12]),((75877/200000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,2,3,false⟩,37,22,119,201,5,0,0⟩,[((680694375201/1000000000000),[1,2]),((-773694375201/1000000000000),[1,7]),((-773694375201/1000000000000),[2,6]),((773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),7,0,2,true⟩,38,64,14,205,0,0,38⟩,[((16984605407/125000000000),[]),((468713/1000000),[1]),((-879439/1000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),7,0,4,true⟩,38,64,14,205,0,6,0⟩,[((-93/1000),[1]),((-879439/1000000),[3,9]),((879439/1000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),7,1,3,true⟩,38,64,14,205,1,16,45⟩,[((31044262361/62500000000),[]),((19313/125000),[0]),((93/1000),[0,1]),((468713/1000000),[0,3]),((-879439/1000000),[0,8]),((-93/1000),[1,2]),((-468713/1000000),[2,3]),((879439/1000000),[2,8]),((-879439/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),7,4,9,false⟩,38,64,14,205,58,198,0⟩,[((-93/1000),[1]),((93/1000),[1,13]),((-879439/1000000),[3,9]),((623217/1000000),[3,13]),((879439/1000000),[8]),((-879439/1000000),[8,13]),((879439/1000000),[9,12]),((-623217/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,44,22,126,206,0,0,5⟩,[((-93/1000),[0,1]),((-5797/25000),[1,2]),((219939802787/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,44,22,126,206,16,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((196689802787/250000000000),[1,2]),((-219939802787/250000000000),[1,7]),((-219939802787/250000000000),[2,6]),((219939802787/250000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,44,63,71,204,0,0,1⟩,[((-154301/500000),[0]),((-110153/1000000),[0,1]),((219939802787/250000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,44,63,71,204,0,0,5⟩,[((-285569/1000000),[0,1]),((-154301/500000),[1,2]),((219939802787/250000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,1,2,false⟩,44,63,71,204,0,0,16⟩,[((-154301/500000),[0]),((-142789302787/250000000000),[0,1]),((219939802787/250000000000),[0,8]),((-154301/500000),[1,2]),((219939802787/250000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,0,2,false⟩,51,129,199,22,0,5,10⟩,[((-101607/500000),[1,2]),((406074161389/500000000000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,2,9,true⟩,51,76,196,63,0,25,0⟩,[((-210223/1000000),[1,2]),((406074161389/500000000000),[1,9]),((-300962661389/500000000000),[1,13]),((210223/1000000),[2,12]),((406074161389/500000000000),[8,13]),((-406074161389/500000000000),[9,12]),((-210223/1000000),[13])]⟩,
   ⟨.barycentric ⟨⟨(3,9,6),7,6,9,true⟩,200,33,120,76,129,0,0⟩,[((-93/1000),[2,6]),((93/1000),[2,12]),((103187/200000),[6,9]),((-84587/200000),[6,13]),((93/1000),[7]),((-103187/200000),[7,8]),((84587/200000),[7,12]),((103187/200000),[8,13]),((-103187/200000),[9,12]),((-93/1000),[13])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,4) true 62,[((857461/1000000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 24,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 22,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 196,[((-210223/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 26,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 27,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (1,2,7) true 204,[((-154301/500000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,7) false 71,[((-110153/1000000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,6) false 126,[((-338373/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 72,[((-2021/12500),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 19,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) true 107,[((-3239/25000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 5,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 205,[((-468713/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 201,[((-51827/200000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 11,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) false 14,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 125,[((-113147/250000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,7) false 207,[((-75877/200000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (7,8,9) false 34,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,9) true 33,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,3,4) [5,6,7] false) true,[((-2/91),[]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (0,2,8,4) [5,6,7] false) true,[((-93/91),[]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,4,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[10])]⟩,
   ⟨.relation (.quad (3,4,9,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,13]),((-1),[6,13]),((-1),[7]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),40,5⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,6,3,4) [7] true (.standard 0),(1,4,6),(1,3,6),(1,3,4),false,false,true,(2697/5000),110,202⟩,[((2062139517/6250000000),[]),((-3879/25000),[0]),((272561/500000),[0,3]),((-194981/500000),[0,6]),((-2697/5000),[2,3]),((4803/12500),[2,6]),((-2861/500000),[3,7]),((2861/500000),[6]),((-4803/12500),[7])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 1),(2,4,9),(2,3,9),(3,4,9),true,true,true,(53103/62500),53,25⟩,[((15633969/50000000),[]),((-2432/15625),[1]),((77373/100000),[1,2]),((-309041/500000),[1,13]),((-53103/62500),[2,3]),((37959/500000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-37959/500000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,6,3,4) [7] true (.standard 0),(4,6,9),(3,6,9),(3,4,9),false,false,true,(2697/5000),203,129⟩,[((371650423383/1000000000000),[]),((-2697/5000),[2,3]),((528227/1000000),[2,6]),((11173/1000000),[2,12]),((221829/1000000),[3,7]),((317571/1000000),[3,13]),((-221829/1000000),[6]),((-153199/500000),[6,13]),((-528227/1000000),[7]),((153199/500000),[7,12]),((-317571/1000000),[12]),((-11173/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,6,3,4) [7] true (.standard 0),(4,6,9),(3,6,9),(3,4,9),false,false,true,(2697/5000),193,200⟩,[((1471509637/4000000000),[]),((-2697/5000),[2,3]),((6649/20000),[2,6]),((4139/20000),[2,12]),((4693/200000),[3,7]),((103187/200000),[3,13]),((-4693/200000),[6]),((-61797/200000),[6,13]),((-6649/20000),[7]),((61797/200000),[7,12]),((-103187/200000),[12]),((-4139/20000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),131,55⟩,[((-40663768643/500000000000),[]),((78647/200000),[0,1]),((-420811/500000),[0,6]),((448387/1000000),[0,12]),((90689/500000),[1,7]),((-574613/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmmppmm : List Polynomial := factorsRootppppmmppmm.map PhysicalFactor.polynomial

theorem factorsRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : ∀ p ∈ polynomialsRootppppmmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmppmm_sound S hp) (signsRootppppmmppmm_sound S hp) (recordsRootppppmmppmm_sound S hp)
  decide +kernel

def midRootppppmmppmm : Box := [((409403/500000),(10997/12500)),((197213/250000),(879439/1000000)),((409403/500000),(879759/1000000)),((154743/250000),(10993/12500)),((225913/1000000),(560227/1000000)),((105749/1000000),(79973/200000)),((621201/1000000),(424567/500000)),((240669/1000000),(550249/1000000)),((23389/62500),(647057/1000000)),((102199/200000),(19669/25000)),((937357/1000000),1),((105749/1000000),(43931/100000)),((10571/100000),(4383/20000)),((473167/500000),1)]

def boxRootppppmmppmm : Box := [((207609/250000),(859423/1000000)),((796467/1000000),(859423/1000000)),((838743/1000000),(859423/1000000)),((163799/250000),(177143/250000)),((11461/50000),(272329/500000)),((106731/1000000),(390949/1000000)),((75883/100000),(815437/1000000)),((317087/1000000),(12739/31250)),((518273/1000000),(276459/500000)),((324539/500000),(140391/200000)),((61137/62500),1),((21523/200000),(53013/200000)),((106731/1000000),(167691/1000000)),((3047/3125),1)]

def cutsRootppppmmppmm : List Cut := [
   ⟨16,3,false,(218161/250000)⟩,
   ⟨26,0,false,(439369/500000)⟩,
   ⟨26,13,true,(14802/15625)⟩,
   ⟨32,7,true,(294659/1000000)⟩,
   ⟨29,9,true,(66621/125000)⟩,
   ⟨36,8,true,(215869/500000)⟩,
   ⟨22,9,true,(538383/1000000)⟩,
   ⟨25,9,false,(783377/1000000)⟩,
   ⟨19,8,true,(8917/20000)⟩,
   ⟨23,9,false,(384623/500000)⟩,
   ⟨35,6,true,(634973/1000000)⟩,
   ⟨24,7,false,(33827/62500)⟩,
   ⟨41,2,false,(439369/500000)⟩,
   ⟨40,1,false,(439369/500000)⟩,
   ⟨42,3,false,(26679/31250)⟩,
   ⟨48,2,true,(409577/500000)⟩,
   ⟨48,10,true,(14667/15625)⟩,
   ⟨43,3,false,(82871/100000)⟩,
   ⟨49,7,false,(540647/1000000)⟩,
   ⟨44,8,false,(639413/1000000)⟩,
   ⟨50,12,false,(218773/1000000)⟩,
   ⟨45,4,false,(17491/31250)⟩,
   ⟨46,8,false,(288723/500000)⟩,
   ⟨47,7,false,(33569/62500)⟩,
   ⟨51,7,false,(133137/250000)⟩,
   ⟨52,7,false,(526237/1000000)⟩,
   ⟨53,6,true,(669167/1000000)⟩,
   ⟨15,0,true,(409577/500000)⟩,
   ⟨0,9,false,(768713/1000000)⟩,
   ⟨1,9,false,(47889/62500)⟩,
   ⟨3,9,false,(182207/250000)⟩,
   ⟨5,9,false,(724471/1000000)⟩,
   ⟨6,9,false,(715943/1000000)⟩,
   ⟨7,7,true,(302499/1000000)⟩,
   ⟨9,8,true,(8991/20000)⟩,
   ⟨10,9,true,(553239/1000000)⟩,
   ⟨11,8,true,(450173/1000000)⟩,
   ⟨11,9,true,(583781/1000000)⟩,
   ⟨12,7,true,(156723/500000)⟩,
   ⟨13,8,true,(480127/1000000)⟩,
   ⟨30,11,true,(105833/1000000)⟩,
   ⟨28,1,true,(98721/125000)⟩,
   ⟨37,12,true,(105833/1000000)⟩,
   ⟨17,11,false,(43637/100000)⟩,
   ⟨26,0,false,(217837/250000)⟩,
   ⟨26,3,true,(310041/500000)⟩,
   ⟨26,13,true,(119309/125000)⟩,
   ⟨31,5,true,(105833/1000000)⟩,
   ⟨18,6,false,(845523/1000000)⟩,
   ⟨22,9,true,(152743/250000)⟩,
   ⟨19,8,true,(497003/1000000)⟩,
   ⟨19,12,false,(213077/1000000)⟩,
   ⟨39,7,false,(236179/500000)⟩,
   ⟨38,11,false,(168021/500000)⟩,
   ⟨20,6,true,(17891/25000)⟩,
   ⟨33,4,true,(226271/1000000)⟩,
   ⟨33,5,false,(398841/1000000)⟩,
   ⟨34,3,false,(792911/1000000)⟩,
   ⟨27,7,false,(116719/250000)⟩,
   ⟨41,2,false,(217837/250000)⟩,
   ⟨40,1,false,(217837/250000)⟩,
   ⟨48,2,true,(207609/250000)⟩,
   ⟨48,10,true,(478753/500000)⟩,
   ⟨45,4,false,(277701/500000)⟩,
   ⟨46,8,false,(276459/500000)⟩,
   ⟨15,0,true,(207609/250000)⟩,
   ⟨2,6,false,(838939/1000000)⟩,
   ⟨4,3,false,(384143/500000)⟩,
   ⟨6,9,false,(712007/1000000)⟩,
   ⟨8,6,false,(837967/1000000)⟩,
   ⟨11,9,true,(617889/1000000)⟩,
   ⟨12,7,true,(317087/1000000)⟩,
   ⟨13,9,true,(310719/500000)⟩,
   ⟨14,9,true,(633277/1000000)⟩,
   ⟨30,11,true,(106731/1000000)⟩,
   ⟨28,1,true,(796467/1000000)⟩,
   ⟨37,12,true,(106731/1000000)⟩,
   ⟨26,0,false,(859423/1000000)⟩,
   ⟨26,3,true,(163799/250000)⟩,
   ⟨26,13,true,(3047/3125)⟩,
   ⟨31,5,true,(106731/1000000)⟩,
   ⟨21,6,false,(815437/1000000)⟩,
   ⟨22,9,true,(641399/1000000)⟩,
   ⟨19,8,true,(508403/1000000)⟩,
   ⟨19,9,true,(324539/500000)⟩,
   ⟨19,12,false,(167691/1000000)⟩,
   ⟨39,7,false,(12739/31250)⟩,
   ⟨38,11,false,(53013/200000)⟩,
   ⟨20,6,true,(75883/100000)⟩,
   ⟨33,4,true,(11461/50000)⟩,
   ⟨33,5,false,(390949/1000000)⟩,
   ⟨34,3,false,(177143/250000)⟩,
   ⟨34,8,true,(518273/1000000)⟩,
   ⟨34,9,false,(140391/200000)⟩,
   ⟨41,2,false,(859423/1000000)⟩,
   ⟨40,1,false,(859423/1000000)⟩,
   ⟨48,2,true,(838743/1000000)⟩,
   ⟨48,10,true,(61137/62500)⟩,
   ⟨43,11,true,(21523/200000)⟩,
   ⟨45,4,false,(272329/500000)⟩]

theorem midRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : midRootppppmmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : boxRootppppmmppmm.Holds x := by
  have hb := midRootppppmmppmm_sound S hp
  have hf := factorsRootppppmmppmm_sound S hp
  have b0 : Box.Holds [((409577/500000),(439369/500000)),((197213/250000),(439369/500000)),((409577/500000),(439369/500000)),((154743/250000),(82871/100000)),((225913/1000000),(17491/31250)),((105749/1000000),(79973/200000)),((669167/1000000),(424567/500000)),((294659/1000000),(526237/1000000)),((8917/20000),(288723/500000)),((538383/1000000),(724471/1000000)),((14667/15625),1),((105749/1000000),(43931/100000)),((10571/100000),(218773/1000000)),((14802/15625),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((409577/500000),(217837/250000)),((98721/125000),(217837/250000)),((207609/250000),(217837/250000)),((310041/500000),(792911/1000000)),((226271/1000000),(277701/500000)),((105833/1000000),(398841/1000000)),((17891/25000),(845523/1000000)),((156723/500000),(116719/250000)),((497003/1000000),(288723/500000)),((152743/250000),(715943/1000000)),((478753/500000),1),((105833/1000000),(168021/500000)),((105833/1000000),(213077/1000000)),((119309/125000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((207609/250000),(859423/1000000)),((796467/1000000),(859423/1000000)),((207609/250000),(859423/1000000)),((163799/250000),(177143/250000)),((11461/50000),(277701/500000)),((106731/1000000),(390949/1000000)),((75883/100000),(815437/1000000)),((317087/1000000),(12739/31250)),((518273/1000000),(276459/500000)),((324539/500000),(140391/200000)),((478753/500000),1),((106731/1000000),(53013/200000)),((106731/1000000),(167691/1000000)),((3047/3125),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmmppmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((207609/250000),(859423/1000000)),((796467/1000000),(859423/1000000)),((838743/1000000),(859423/1000000)),((163799/250000),(177143/250000)),((11461/50000),(272329/500000)),((106731/1000000),(390949/1000000)),((75883/100000),(815437/1000000)),((317087/1000000),(12739/31250)),((518273/1000000),(276459/500000)),((324539/500000),(140391/200000)),((61137/62500),1),((21523/200000),(53013/200000)),((106731/1000000),(167691/1000000)),((3047/3125),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmmppmm.drop 96).take 4) (by decide +kernel)
  exact b3

theorem terminalRootppppmmppmm_checked : emptyBox polynomialsRootppppmmppmm[46]! boxRootppppmmppmm = true := by decide +kernel

theorem caseRootppppmmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmppmm) : False :=
  by
  apply emptyBox_sound terminalRootppppmmppmm_checked (boxRootppppmmppmm_sound S hp)
  apply factorsRootppppmmppmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootppppmmppmm) (n := 46) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
