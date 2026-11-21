module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmm

/-! Exact signed and affine deductions for rootppmmmmmm. -/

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

def pathRootppmmmmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) false]

def inputRootppmmmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((39313/100000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : inputRootppmmmmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmm) (by decide +kernel) hp))) (boxRootppmmmmm_sound S (scope_sound (earlier := pathRootppmmmmm) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmm : List SignStep := [
   .box (0,6,9) true (7988672699/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,7),[],3,Bracket.fact (1,6,3) true⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,7,6,(.quad (1,2,3,4)),2,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppmmmmmm : List SFact := conclusions (initial ++ pathRootppmmmmmm) traceRootppmmmmmm

theorem signsRootppmmmmmm_checked :
    replaySigns inputRootppmmmmmm (initial ++ pathRootppmmmmmm) traceRootppmmmmmm = some tableRootppmmmmmm := by decide +kernel

theorem signsRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : AllHold (SFact.Holds V) tableRootppmmmmmm :=
  S.stage_signs hp (inputRootppmmmmmm_sound S hp) signsRootppmmmmmm_checked

def seedsRootppmmmmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 2,(124879/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 3,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,5) false .box,(77401089429/100000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,5,7) false .box,(576590091633/1000000000000)),
   (.cap (3,5,9) false .box,(79971972679/100000000000))]

def ancestorsRootppmmmmmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 130,
   recordAt recordsGlobalFinal 132]

theorem seedsRootppmmmmmm_checked :
    (seedsRootppmmmmmm.all (fun (b,v) => b.check inputRootppmmmmmm tableRootppmmmmmm ancestorsRootppmmmmmm v)) = true := by decide +kernel

theorem ancestorsRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : RecordsHold A ancestorsRootppmmmmmm := by
  intro i hi
  have h : i < 4 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmm) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmm) (by decide +kernel) hp)) 132

def stepsRootppmmmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,10],⟨156,false,(588011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,28,33],⟨569,false,(15343/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,10,13,42],⟨137,true,(15559/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,44,31,9,40],⟨136,true,(132013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [29,11,30,44,38],⟨379,true,(154933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [46,28,30,31,40],⟨369,true,(136927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [21,2,11,5,36],⟨129,true,(114087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,44,37],⟨579,true,(103539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [29,17,49,45,30,15,42],⟨379,true,(35427/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,29,48,44,24,39],⟨157,true,(26087/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,29,41],⟨127,true,(135029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [45,49,31,14,15,30,43],⟨137,true,(141529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [25,52,15],⟨126,true,(321029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,45],⟨156,false,(274499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [53,38,51],⟨357,false,(502047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [51,15,35],⟨156,true,(63287/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,47],⟨569,false,(569793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,57],⟨136,false,(11393/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,45,51,55],⟨137,true,(148927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,60,31,9,56],⟨136,true,(31229/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,9⟩)) [30,61,28,11,38],⟨369,true,(77223/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [21,28,19,62,41],⟨236,true,(104823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [50,28,30,31,56],⟨369,true,(16137/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [63,15,31,54,59],⟨267,true,(10863/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,57,59],⟨567,true,(104443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,60,37],⟨579,true,(26743/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [29,17,67,61,30,15,55],⟨379,true,(781/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,29,48,60,24,39],⟨157,true,(133959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [61,67,31,14,15,30,58],⟨137,true,(78883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [65,52,15],⟨126,true,(336659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,61],⟨156,false,(262433/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [70,38,69],⟨357,false,(241143/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [69,15,66],⟨156,true,(165701/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,66],⟨357,true,(290443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,64],⟨569,false,(10907/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,74],⟨136,false,(349609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,61,69,72],⟨137,true,(8141/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,61,28,7,38],⟨236,true,(54289/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,78,31,9,73],⟨136,true,(82611/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [68,28,30,31,73],⟨369,true,(6859/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [79,15,31,71,77],⟨267,true,(59219/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,74,77],⟨567,true,(22579/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,78,37],⟨579,true,(54461/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [75,17,84,80,30,15,72],⟨379,true,(208719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,75,48,78,24,39],⟨157,true,(68743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,75,41],⟨127,true,(68331/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [80,84,31,14,15,30,76],⟨137,true,(20901/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [82,87,15],⟨126,true,(3481/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,80],⟨156,false,(515789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [88,38,86],⟨357,false,(469317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [86,15,83],⟨156,true,(343381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,83],⟨357,true,(59779/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,81],⟨569,false,(107049/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,92],⟨136,false,(33763/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,80,86,90],⟨137,true,(169173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,80,28,7,38],⟨236,true,(110043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,96,31,9,91],⟨136,true,(85523/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [85,28,30,31,91],⟨369,true,(178883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [97,15,31,89,95],⟨267,true,(25239/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,92,95],⟨567,true,(601/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,96,37],⟨579,true,(109813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [93,17,102,98,30,15,90],⟨379,true,(215441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,93,48,96,24,39],⟨157,true,(139527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,93,41],⟨127,true,(34467/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [98,102,31,14,15,30,94],⟨137,true,(34367/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [100,105,15],⟨126,true,(357063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,98],⟨156,false,(101993/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [106,38,104],⟨357,false,(462649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [104,15,101],⟨156,true,(352727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,101],⟨357,true,(1531/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,99],⟨569,false,(527837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,110],⟨136,false,(82071/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,98,104,108],⟨137,true,(2167/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,98,28,7,38],⟨236,true,(110983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,114,31,9,109],⟨136,true,(174353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [103,28,30,31,109],⟨369,true,(45703/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [115,15,31,107,113],⟨267,true,(132593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,110,113],⟨567,true,(12627/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,114,37],⟨579,true,(110401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [111,17,120,116,30,15,108],⟨379,true,(220147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,111,48,114,24,39],⟨157,true,(141103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,111,41],⟨127,true,(13891/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [116,120,31,14,15,30,112],⟨137,true,(175129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [118,123,15],⟨126,true,(364503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,116],⟨156,false,(253329/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [124,38,122],⟨357,false,(457779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [122,15,119],⟨156,true,(360373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,119],⟨357,true,(31227/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,117],⟨569,false,(130977/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,128],⟨136,false,(160319/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,116,122,126],⟨137,true,(21993/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,116,28,7,38],⟨236,true,(27879/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,132,31,9,127],⟨136,true,(176733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [121,28,30,31,127],⟨369,true,(185713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [133,15,31,125,131],⟨267,true,(138067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,128,131],⟨567,true,(131499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,132,37],⟨579,true,(27691/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [129,17,138,134,30,15,126],⟨379,true,(223343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,129,48,132,24,39],⟨157,true,(35571/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,129,41],⟨127,true,(2184/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [134,138,31,14,15,30,130],⟨137,true,(88533/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [136,141,15],⟨126,true,(370843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,134],⟨156,false,(252139/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [142,38,140],⟨357,false,(454661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [140,15,137],⟨156,true,(366783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,137],⟨357,true,(317499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,135],⟨569,false,(521007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,146],⟨136,false,(78557/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,134,140,144],⟨137,true,(88927/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,134,28,7,38],⟨236,true,(1119/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,150,31,9,145],⟨136,true,(35667/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,5,6,7,9⟩)) [139,28,30,31,145],⟨369,true,(4691/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [151,15,31,143,149],⟨267,true,(71437/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,146,149],⟨567,true,(68039/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,150,37],⟨579,true,(13879/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,147,48,150,24,39],⟨157,true,(17907/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,147,41],⟨127,true,(70261/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [152,156,31,14,15,30,148],⟨137,true,(44621/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [154,158,15],⟨126,true,(94099/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,152],⟨156,false,(125669/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [159,38,157],⟨357,false,(452271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [157,15,155],⟨156,true,(186167/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,155],⟨357,true,(161039/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [41,28,153],⟨569,false,(12977/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,163],⟨136,false,(308677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,152,157,161],⟨137,true,(179219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,152,28,7,38],⟨236,true,(112159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,167,31,9,162],⟨136,true,(179559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [168,15,31,160,166],⟨267,true,(73597/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,163,166],⟨567,true,(70099/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,167,37],⟨579,true,(111223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,164,48,167,24,39],⟨157,true,(72031/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,164,41],⟨127,true,(5647/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 6 7)) [169,172,31,14,15,30,165],⟨137,true,(7179/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [170,174,15],⟨126,true,(381369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,169],⟨156,false,(125363/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [175,38,173],⟨357,false,(225237/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [173,15,171],⟨156,true,(18863/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,171],⟨357,true,(163099/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,179],⟨136,false,(303751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,169,173,177],⟨137,true,(36059/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,169,28,7,38],⟨236,true,(28089/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,182,31,9,178],⟨136,true,(180497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [183,15,31,176,181],⟨267,true,(37791/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,179,181],⟨567,true,(7199/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,180,48,182,24,39],⟨157,true,(72383/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,180,41],⟨127,true,(141763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [185,188,15],⟨126,true,(385927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,184],⟨156,false,(250257/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [182,38,187],⟨357,false,(8979/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [187,15,186],⟨156,true,(190873/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,186],⟨357,true,(16499/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,192],⟨136,false,(59853/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,184,187,190],⟨137,true,(181157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,184,28,7,38],⟨236,true,(112507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,195,31,9,191],⟨136,true,(22661/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [196,15,31,189,194],⟨267,true,(77447/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,192,194],⟨567,true,(36883/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,193,48,195,24,39],⟨157,true,(72697/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,193,41],⟨127,true,(71151/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [198,201,15],⟨126,true,(97549/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,197],⟨156,false,(499723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [195,38,200],⟨357,false,(22373/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [200,15,199],⟨156,true,(192963/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,199],⟨357,true,(83383/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,205],⟨136,false,(59017/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,197,200,203],⟨137,true,(181901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,197,28,7,38],⟨236,true,(22527/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,208,31,9,204],⟨136,true,(182047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [209,15,31,202,207],⟨267,true,(158473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,205,207],⟨567,true,(150939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,208,37],⟨579,true,(279/2500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 5 7)) [9,26,206,48,208,24,39],⟨157,true,(72987/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 7 9)) [26,9,18,19,48,206,41],⟨127,true,(142809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [211,215,15],⟨126,true,(197141/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,210],⟨156,false,(124741/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [208,38,214],⟨357,false,(55767/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [214,15,212],⟨156,true,(389913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [209,211,31],⟨237,true,(91027/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,212],⟨357,true,(336939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [221,41,213],⟨379,false,(351181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,219],⟨136,false,(145549/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,210,214,217],⟨137,true,(18261/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,210,28,7,38],⟨236,true,(112757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,224,31,9,218],⟨136,true,(36547/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [225,15,31,216,223],⟨267,true,(40497/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,219,223],⟨567,true,(154281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [220,18,26,224,222],⟨127,true,(72391/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [221,18,224,213,222],⟨157,true,(147259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,224,37],⟨579,true,(111699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [227,229,15],⟨126,true,(39977/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,226],⟨156,false,(124569/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [224,38,230],⟨357,false,(222071/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [230,15,228],⟨156,true,(19727/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [225,227,31],⟨237,true,(73549/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,228],⟨357,true,(340281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [237,41,231],⟨379,false,(17387/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [225,232,226],⟨123,true,(347631/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,235],⟨136,false,(286471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,237,230],⟨137,false,(286471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,226,230,233],⟨137,true,(36707/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,9⟩)) [11,15,226,18,241],⟨169,true,(19669/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,226,28,239,38],⟨236,true,(5651/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,242,31,9,234],⟨136,true,(183749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [244,15,31,232,240],⟨267,true,(20809/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,235,240],⟨567,true,(6331/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [236,18,26,242,238],⟨127,true,(73717/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [237,18,242,231,238],⟨157,true,(149959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,242,37],⟨579,true,(111829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [237,243,250,245,30,15,233],⟨379,true,(237931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [246,248,15],⟨126,true,(203453/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,245],⟨156,false,(248631/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [242,38,249],⟨357,false,(440517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [249,15,247],⟨156,true,(200617/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [244,246,31],⟨237,true,(93123/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,247],⟨357,true,(13771/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [257,41,250],⟨379,false,(5369/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [251,257,250],⟨359,true,(138807/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [244,252,245],⟨123,true,(28147/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,255],⟨136,false,(279777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,257,249],⟨137,false,(279777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,245,249,253],⟨137,true,(185207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,9⟩)) [11,15,245,18,262],⟨169,true,(20207/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,245,28,260,38],⟨236,true,(57097/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,263,31,9,254],⟨136,true,(92807/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [265,15,31,252,261],⟨267,true,(173217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,255,261],⟨567,true,(164287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [256,18,26,263,258],⟨127,true,(150941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [257,18,263,250,258],⟨157,true,(153453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,263,37],⟨579,true,(1751/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [257,264,271,266,259,15,253],⟨379,true,(120791/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [19,18,9,26,8,272,37],⟨579,true,(56051/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [267,269,15],⟨126,true,(208579/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,266],⟨156,false,(495397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [263,38,270],⟨357,false,(435351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [270,15,268],⟨156,true,(20537/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [270,275,15],⟨567,false,(15559/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [265,267,31],⟨237,true,(380411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [39,26,272],⟨237,false,(261051/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,268],⟨357,true,(350287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [281,41,273],⟨379,false,(337331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [272,281,273],⟨359,true,(703971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [272,281,41],⟨579,false,(207851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [265,274,266],⟨123,true,(358483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,277],⟨136,false,(270271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,281,270],⟨137,false,(270271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [9,15,266,270,275],⟨137,true,(93889/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,9⟩)) [11,15,266,18,287],⟨169,true,(105231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,266,28,285,38],⟨236,true,(29023/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,288,31,9,276],⟨136,true,(94183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [290,15,31,274,286],⟨267,true,(18349/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,277,286],⟨567,true,(21667/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [279,18,26,288,282],⟨127,true,(78323/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [281,15,31,270,278],⟨137,true,(94093/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [281,18,295,273,282],⟨157,true,(159109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [280,284,26,281,272],⟨257,false,(78589/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,9,24,295,37],⟨579,true,(56241/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [281,289,298,291,283,15,275],⟨379,true,(249331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [19,18,9,26,8,299,37],⟨579,true,(112921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [292,294,15],⟨126,true,(27071/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,291],⟨156,false,(98529/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [296,15,293],⟨156,true,(85089/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [302,15,293],⟨157,false,(226309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [296,302,15],⟨567,false,(30067/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,7))) [280,297,281],⟨235,false,(486171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [290,292,31],⟨237,true,(196291/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [39,26,299],⟨237,false,(514353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,293],⟨357,true,(44917/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [309,41,300],⟨379,false,(327463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [299,309,300],⟨359,true,(180397/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [299,309,41],⟨579,false,(191053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [290,301,291],⟨123,true,(368797/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [28,291,303],⟨135,true,(706811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [38,28,303],⟨136,false,(127783/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,309,296],⟨137,false,(127783/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,5,6,7⟩)) [314,15,291,296,302],⟨137,true,(38853/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,6,7,9⟩)) [11,15,291,18,316],⟨169,true,(112287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,8⟩)) [20,8,23,313,306],⟨128,true,(39721/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [19,291,28,313,38],⟨236,true,(23803/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [310,38,311,317,309],⟨139,false,(1261/4000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,7⟩)) [320,15,31,301,315],⟨267,true,(100463/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,303,305],⟨136,true,(200449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,5,7⟩)) [28,15,31,303,315],⟨567,true,(188661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,9⟩)) [307,18,26,317,310],⟨127,true,(33333/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,6⟩)) [309,15,31,296,305],⟨137,true,(200449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [309,18,326,300,310],⟨157,true,(171173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [308,312,26,309,299],⟨257,false,(130049/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [27,14,311,12,321],⟨459,true,(120153/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 2 3 7 9)) [307,2,299,0,26,1,39],⟨17,true,(181159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [22,11,26,314,24,326,37],⟨579,true,(115557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 3 5 7 9)) [309,318,331,323,311,15,302],⟨379,true,(265139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 8 1 3 5 6)) [28,319,303,20,323,23,38],⟨268,true,(94293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 1 3 5 6)) [28,12,303,27,323,329,38],⟨469,true,(62263/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 5 9)) [311,15,14,31,11,324,38],⟨679,true,(63587/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [19,18,314,26,8,332,37],⟨579,true,(57973/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [15,330,6],⟨16,true,(367159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,5,7))) [328,325,304],⟨125,false,(159871/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [322,325,15],⟨126,true,(460591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [28,38,323],⟨156,false,(240281/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [309,326,327],⟨135,true,(365479/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [309,38,327],⟨137,false,(121751/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [32,323,16],⟨138,true,(386449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [327,15,324],⟨156,true,(226417/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [340,15,324],⟨157,false,(198901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [327,340,15],⟨567,false,(216389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [320,322,31],⟨237,true,(412941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [347,26,332],⟨239,true,(19277/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [26,328,312],⟨259,false,(358151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,322,335],⟨269,true,(4211/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [28,31,324],⟨357,true,(374661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [351,41,336],⟨379,false,(309113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [332,351,336],⟨359,true,(377873/500000)⟩⟩]

def recordsRootppmmmmmm : Array Endpoint := recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 312

private theorem areaRootppmmmmmmSlice0 :
    runArea tableRootppmmmmmm (seedRecords seedsRootppmmmmmm) ((stepsRootppmmmmmm.drop 0).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 12) := by decide +kernel

private theorem areaRootppmmmmmmSlice1 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 12) ((stepsRootppmmmmmm.drop 12).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 24) := by decide +kernel

private theorem areaRootppmmmmmmSlice2 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 24) ((stepsRootppmmmmmm.drop 24).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 36) := by decide +kernel

private theorem areaRootppmmmmmmSlice3 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 36) ((stepsRootppmmmmmm.drop 36).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 48) := by decide +kernel

private theorem areaRootppmmmmmmSlice4 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 48) ((stepsRootppmmmmmm.drop 48).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 60) := by decide +kernel

private theorem areaRootppmmmmmmSlice5 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 60) ((stepsRootppmmmmmm.drop 60).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 72) := by decide +kernel

private theorem areaRootppmmmmmmSlice6 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 72) ((stepsRootppmmmmmm.drop 72).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 84) := by decide +kernel

private theorem areaRootppmmmmmmSlice7 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 84) ((stepsRootppmmmmmm.drop 84).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 96) := by decide +kernel

private theorem areaRootppmmmmmmSlice8 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 96) ((stepsRootppmmmmmm.drop 96).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 108) := by decide +kernel

private theorem areaRootppmmmmmmSlice9 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 108) ((stepsRootppmmmmmm.drop 108).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 120) := by decide +kernel

private theorem areaRootppmmmmmmSlice10 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 120) ((stepsRootppmmmmmm.drop 120).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 132) := by decide +kernel

private theorem areaRootppmmmmmmSlice11 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 132) ((stepsRootppmmmmmm.drop 132).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 144) := by decide +kernel

private theorem areaRootppmmmmmmSlice12 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 144) ((stepsRootppmmmmmm.drop 144).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 156) := by decide +kernel

private theorem areaRootppmmmmmmSlice13 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 156) ((stepsRootppmmmmmm.drop 156).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 168) := by decide +kernel

private theorem areaRootppmmmmmmSlice14 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 168) ((stepsRootppmmmmmm.drop 168).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 180) := by decide +kernel

private theorem areaRootppmmmmmmSlice15 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 180) ((stepsRootppmmmmmm.drop 180).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 192) := by decide +kernel

private theorem areaRootppmmmmmmSlice16 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 192) ((stepsRootppmmmmmm.drop 192).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 204) := by decide +kernel

private theorem areaRootppmmmmmmSlice17 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 204) ((stepsRootppmmmmmm.drop 204).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 216) := by decide +kernel

private theorem areaRootppmmmmmmSlice18 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 216) ((stepsRootppmmmmmm.drop 216).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 228) := by decide +kernel

private theorem areaRootppmmmmmmSlice19 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 228) ((stepsRootppmmmmmm.drop 228).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 240) := by decide +kernel

private theorem areaRootppmmmmmmSlice20 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 240) ((stepsRootppmmmmmm.drop 240).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 252) := by decide +kernel

private theorem areaRootppmmmmmmSlice21 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 252) ((stepsRootppmmmmmm.drop 252).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 264) := by decide +kernel

private theorem areaRootppmmmmmmSlice22 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 264) ((stepsRootppmmmmmm.drop 264).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 276) := by decide +kernel

private theorem areaRootppmmmmmmSlice23 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 276) ((stepsRootppmmmmmm.drop 276).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 288) := by decide +kernel

private theorem areaRootppmmmmmmSlice24 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 288) ((stepsRootppmmmmmm.drop 288).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 300) := by decide +kernel

private theorem areaRootppmmmmmmSlice25 :
    runArea tableRootppmmmmmm (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 300) ((stepsRootppmmmmmm.drop 300).take 12) =
      some (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 312) := by decide +kernel

theorem recordsRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : RecordsHold A recordsRootppmmmmmm := by
  have hsigns := signsRootppmmmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmm_sound S hp) (ancestorsRootppmmmmmm_sound S hp) seedsRootppmmmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 12) :=
    S.run_area hsigns hbase areaRootppmmmmmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 24) :=
    S.run_area hsigns h0 areaRootppmmmmmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 36) :=
    S.run_area hsigns h1 areaRootppmmmmmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 48) :=
    S.run_area hsigns h2 areaRootppmmmmmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 60) :=
    S.run_area hsigns h3 areaRootppmmmmmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 72) :=
    S.run_area hsigns h4 areaRootppmmmmmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 84) :=
    S.run_area hsigns h5 areaRootppmmmmmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 96) :=
    S.run_area hsigns h6 areaRootppmmmmmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 108) :=
    S.run_area hsigns h7 areaRootppmmmmmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 120) :=
    S.run_area hsigns h8 areaRootppmmmmmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 132) :=
    S.run_area hsigns h9 areaRootppmmmmmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 144) :=
    S.run_area hsigns h10 areaRootppmmmmmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 156) :=
    S.run_area hsigns h11 areaRootppmmmmmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 168) :=
    S.run_area hsigns h12 areaRootppmmmmmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 180) :=
    S.run_area hsigns h13 areaRootppmmmmmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 192) :=
    S.run_area hsigns h14 areaRootppmmmmmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 204) :=
    S.run_area hsigns h15 areaRootppmmmmmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 216) :=
    S.run_area hsigns h16 areaRootppmmmmmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 228) :=
    S.run_area hsigns h17 areaRootppmmmmmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 240) :=
    S.run_area hsigns h18 areaRootppmmmmmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 252) :=
    S.run_area hsigns h19 areaRootppmmmmmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 264) :=
    S.run_area hsigns h20 areaRootppmmmmmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 276) :=
    S.run_area hsigns h21 areaRootppmmmmmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 288) :=
    S.run_area hsigns h22 areaRootppmmmmmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 300) :=
    S.run_area hsigns h23 areaRootppmmmmmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootppmmmmmm stepsRootppmmmmmm 312) :=
    S.run_area hsigns h24 areaRootppmmmmmmSlice25
  exact h25

def factorsRootppmmmmmm : List PhysicalFactor := [
   ⟨.endpoint (2,5,9) false 349,[((358151/1000000),[]),(1,[1,5]),((-1),[1,13]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (3,7,9) false 352,[((309113/1000000),[]),((-1),[2,8]),(1,[2,12]),(1,[8,13]),(1,[9]),((-1),[9,12]),((-1),[13])]⟩,
   ⟨.endpoint (1,2,5) false 338,[((159871/500000),[]),((-1),[0,1]),(1,[0,4]),(1,[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 342,[((121751/500000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,6) false 315,[((127783/500000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,5,7) true 345,[((198901/1000000),[]),(1,[0,4]),((-1),[0,8]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (5,6,7) true 346,[((216389/1000000),[]),((-1),[4,7]),(1,[4,9]),(1,[5,6]),((-1),[5,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,3,7) true 347,[((-412941/1000000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 20,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 348,[((-19277/25000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 320,[((-23803/200000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 26,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 23,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,8) false 333,[((-94293/1000000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 350,[((-4211/10000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 27,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 34,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 332,[((-265139/1000000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,7) false 351,[((-374661/1000000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,9) false 353,[((-377873/500000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) false 28,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 31,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,6,9) false 334,[((-62263/500000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 325,[((-33333/200000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,6) true 339,[((-460591/1000000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 326,[((-200449/1000000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 343,[((-386449/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 341,[((-365479/500000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 323,[((-200449/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 12,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 18,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 327,[((-171173/1000000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,6) true 344,[((-226417/500000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 15,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,6) false 337,[((-367159/1000000),[]),(1,[0,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩]

def polynomialsRootppmmmmmm : List Polynomial := factorsRootppmmmmmm.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : ∀ p ∈ polynomialsRootppmmmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmm_sound S hp) (signsRootppmmmmmm_sound S hp) (recordsRootppmmmmmm_sound S hp)
  decide +kernel

def midRootppmmmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((39313/100000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmm : Box := [((798309/1000000),(12874/15625)),((354807/500000),(36551/50000)),((762729/1000000),(218087/250000)),((566811/1000000),(36551/50000)),((196529/500000),(7366/15625)),((127219/1000000),(131057/1000000)),((5797/8000),(50909/62500)),((264447/500000),(679311/1000000)),((87951/250000),(186499/500000)),((639397/1000000),(20951/31250)),((4183/5000),1),((21359/125000),(441923/1000000)),((5591/50000),(14809/100000)),((984547/1000000),1)]

def cutsRootppmmmmmm : List Cut := [
   ⟨9,2,true,(606053/1000000)⟩,
   ⟨9,12,false,(101507/500000)⟩,
   ⟨26,11,false,(493311/1000000)⟩,
   ⟨22,7,false,(419529/500000)⟩,
   ⟨36,6,true,(417339/1000000)⟩,
   ⟨16,8,false,(31977/50000)⟩,
   ⟨7,8,false,(129469/250000)⟩,
   ⟨14,6,true,(115429/200000)⟩,
   ⟨11,8,true,(235303/1000000)⟩,
   ⟨20,7,true,(268007/1000000)⟩,
   ⟨25,9,false,(679311/1000000)⟩,
   ⟨3,9,true,(303019/1000000)⟩,
   ⟨21,7,false,(22523/31250)⟩,
   ⟨19,4,false,(7366/15625)⟩,
   ⟨19,5,false,(154921/1000000)⟩,
   ⟨19,12,false,(38721/200000)⟩,
   ⟨19,13,true,(237707/250000)⟩,
   ⟨28,7,false,(679311/1000000)⟩,
   ⟨4,7,true,(317567/1000000)⟩,
   ⟨1,9,true,(214429/500000)⟩,
   ⟨27,0,true,(798309/1000000)⟩,
   ⟨27,5,false,(74401/500000)⟩,
   ⟨32,6,true,(76553/125000)⟩,
   ⟨31,8,true,(124263/500000)⟩,
   ⟨18,8,false,(191041/500000)⟩,
   ⟨18,9,true,(122041/250000)⟩,
   ⟨29,3,true,(566811/1000000)⟩,
   ⟨35,1,true,(624991/1000000)⟩,
   ⟨2,4,true,(10797/100000)⟩,
   ⟨13,10,true,(754671/1000000)⟩,
   ⟨24,6,true,(332971/500000)⟩,
   ⟨24,7,true,(102489/250000)⟩,
   ⟨10,6,false,(848953/1000000)⟩,
   ⟨23,8,true,(60387/200000)⟩,
   ⟨23,9,true,(288469/500000)⟩,
   ⟨14,6,true,(693337/1000000)⟩,
   ⟨11,1,false,(36551/50000)⟩,
   ⟨11,8,true,(87951/250000)⟩,
   ⟨11,9,true,(623871/1000000)⟩,
   ⟨11,12,false,(14809/100000)⟩,
   ⟨20,7,true,(61467/125000)⟩,
   ⟨25,2,true,(180543/250000)⟩,
   ⟨33,7,true,(105323/200000)⟩,
   ⟨19,13,true,(29719/31250)⟩,
   ⟨0,4,true,(83569/500000)⟩,
   ⟨17,9,false,(20951/31250)⟩,
   ⟨5,4,true,(169677/1000000)⟩,
   ⟨18,2,true,(5941/8000)⟩,
   ⟨18,4,true,(196529/500000)⟩,
   ⟨18,5,false,(131057/1000000)⟩,
   ⟨18,8,false,(186499/500000)⟩,
   ⟨18,9,true,(639397/1000000)⟩,
   ⟨6,6,false,(820513/1000000)⟩,
   ⟨37,3,false,(36551/50000)⟩,
   ⟨34,11,true,(127219/1000000)⟩,
   ⟨8,10,true,(78493/100000)⟩,
   ⟨9,2,true,(762729/1000000)⟩,
   ⟨15,2,false,(218087/250000)⟩,
   ⟨29,0,false,(425637/500000)⟩,
   ⟨29,13,true,(477347/500000)⟩,
   ⟨35,1,true,(354807/500000)⟩,
   ⟨35,5,true,(127219/1000000)⟩,
   ⟨12,11,true,(21359/125000)⟩,
   ⟨13,10,true,(4183/5000)⟩,
   ⟨10,6,false,(50909/62500)⟩,
   ⟨16,11,false,(441923/1000000)⟩,
   ⟨30,0,false,(12874/15625)⟩,
   ⟨30,12,true,(5591/50000)⟩,
   ⟨30,13,true,(984547/1000000)⟩,
   ⟨14,6,true,(5797/8000)⟩,
   ⟨14,7,true,(264447/500000)⟩]

theorem midRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : midRootppmmmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : boxRootppmmmmmm.Holds x := by
  have hb := midRootppmmmmmm_sound S hp
  have hf := factorsRootppmmmmmm_sound S hp
  have b0 : Box.Holds [((798309/1000000),(10997/12500)),((624991/1000000),(879439/1000000)),((606053/1000000),(879759/1000000)),((566811/1000000),(10993/12500)),((10797/100000),(7366/15625)),((105749/1000000),(74401/500000)),((332971/500000),(171459/200000)),((102489/250000),(679311/1000000)),((124263/500000),(191041/500000)),((122041/250000),(679311/1000000)),((754671/1000000),1),((105749/1000000),(493311/1000000)),((10571/100000),(38721/200000)),((237707/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((798309/1000000),(425637/500000)),((354807/500000),(36551/50000)),((762729/1000000),(218087/250000)),((566811/1000000),(36551/50000)),((196529/500000),(7366/15625)),((127219/1000000),(131057/1000000)),((693337/1000000),(820513/1000000)),((105323/200000),(679311/1000000)),((87951/250000),(186499/500000)),((639397/1000000),(20951/31250)),((4183/5000),1),((21359/125000),(493311/1000000)),((10571/100000),(14809/100000)),((477347/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((798309/1000000),(12874/15625)),((354807/500000),(36551/50000)),((762729/1000000),(218087/250000)),((566811/1000000),(36551/50000)),((196529/500000),(7366/15625)),((127219/1000000),(131057/1000000)),((5797/8000),(50909/62500)),((264447/500000),(679311/1000000)),((87951/250000),(186499/500000)),((639397/1000000),(20951/31250)),((4183/5000),1),((21359/125000),(441923/1000000)),((5591/50000),(14809/100000)),((984547/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmmmmmm.drop 64).take 7) (by decide +kernel)
  exact b2

theorem terminalRootppmmmmmm_checked : emptyBox polynomialsRootppmmmmmm[11]! boxRootppmmmmmm = true := by decide +kernel

theorem caseRootppmmmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmmm) : False :=
  by
  apply emptyBox_sound terminalRootppmmmmmm_checked (boxRootppmmmmmm_sound S hp)
  apply factorsRootppmmmmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootppmmmmmm) (n := 11) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
