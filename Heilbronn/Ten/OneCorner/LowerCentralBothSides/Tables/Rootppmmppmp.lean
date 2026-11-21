module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmppm

/-! Exact signed and affine deductions for rootppmmppmp. -/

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

def pathRootppmmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) true,Bracket.fact (6,7,9) true,Bracket.fact (6,7,8) false,Bracket.fact (2,6,7) true]

def inputRootppmmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(574223/1000000)),((134643/500000),(171459/200000)),((37733/200000),(1447/2000)),((259381/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmp) : inputRootppmmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmp) (by decide +kernel) hp))) (boxRootppmmppm_sound S (scope_sound (earlier := pathRootppmmppm) (later := pathRootppmmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmppmp : List SignStep := [
   .box (0,5,9) true (78724766857/1000000000000),
   .box (0,6,9) true (-1817617783/125000000000),
   .box (0,7,9) true (6070604923/500000000000),
   .box (1,4,5) false (-940183207/100000000000),
   .box (3,5,9) false (-5629971411/200000000000),
   .box (4,5,8) true (14715859743/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨8,2,5,6,7⟩ (Bracket.fact (8,5,7) false),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,5,7) false)]

def tableRootppmmppmp : List SFact := conclusions (initial ++ pathRootppmmppmp) traceRootppmmppmp

theorem signsRootppmmppmp_checked :
    replaySigns inputRootppmmppmp (initial ++ pathRootppmmppmp) traceRootppmmppmp = some tableRootppmmppmp := by decide +kernel

theorem signsRootppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmp) : AllHold (SFact.Holds V) tableRootppmmppmp :=
  S.stage_signs hp (inputRootppmmppmp_sound S hp) signsRootppmmppmp_checked

def seedsRootppmmppmp : List (Seed × ℚ) := [
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(132729/1000000)⟩ 1,(132729/1000000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [7],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 3,(124879/1000000)),
   (.ancestor ⟨236,true,(94139/1000000)⟩ 4,(94139/1000000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨279,true,(29637/250000)⟩ 6,(29637/250000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [7],(279/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,3,9) true .box,(95418116331/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,5) false .box,(77401089429/100000000000)),
   (.cap (2,3,7) true .box,(320177089191/500000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,5,7) false .box,(1396662193/2500000000)),
   (.cap (3,5,9) false .box,(79971972679/100000000000))]

def ancestorsRootppmmppmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppmmppm 34,
   recordAt recordsGlobalFinal 137,
   recordAt recordsGlobalFinal 130,
   recordAt recordsRootppmmppm 33,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootppmmppm 29]

theorem seedsRootppmmppmp_checked :
    (seedsRootppmmppmp.all (fun (b,v) => b.check inputRootppmmppmp tableRootppmmppmp ancestorsRootppmmppmp v)) = true := by decide +kernel

theorem ancestorsRootppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmp) : RecordsHold A ancestorsRootppmmppmp := by
  intro i hi
  have h : i < 7 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppmmppm_sound S (scope_sound (earlier := pathRootppmmppm) (later := pathRootppmmppmp) (by decide +kernel) hp)) 34
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmp) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsRootppmmppm_sound S (scope_sound (earlier := pathRootppmmppm) (later := pathRootppmmppmp) (by decide +kernel) hp)) 33
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmppmp) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootppmmppm_sound S (scope_sound (earlier := pathRootppmmppm) (later := pathRootppmmppmp) (by decide +kernel) hp)) 29

def stepsRootppmmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [32,22,9],⟨136,false,(588011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [15,20,25],⟨237,true,(280139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [36,22,28],⟨369,false,(15343/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [15,4,20,2,33],⟨126,true,(120303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [16,20,15,21,33],⟨269,true,(59109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [23,8,24,7,32],⟨379,true,(63357/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [16,0,8,1,30],⟨129,true,(7179/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 6 7 9)) [25,43,29,2,42,40,39],⟨127,true,(147409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 6 9)) [17,8,41,5,19,6,31],⟨569,true,(145121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [20,8,29,2,41,7,37],⟨279,true,(147471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 5 6 7 9)) [27,8,29,5,45,7,37],⟨579,true,(75863/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 5 6)) [5,20,22,44,6,18,33],⟨156,true,(162719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 5 9)) [5,46,10,38,8,18,36],⟨127,true,(174531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [20,5,11,14,49,22,35],⟨126,true,(165371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [20,24,29,14,46,22,35],⟨269,true,(80433/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 5)) [14,11,5,20,3,25,31],⟨567,true,(19279/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 5 9)) [5,29,10,25,8,52,36],⟨167,true,(106009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 5 9)) [14,29,24,20,19,25,34],⟨567,true,(1023/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 5)) [14,12,5,51,3,26,31],⟨569,true,(169593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 5 7)) [5,29,23,12,7,55,39],⟨157,true,(86571/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [25,7,53],⟨136,true,(292009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [34,46,42],⟨237,false,(582499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [22,25,54],⟨357,true,(2883/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [42,25,29],⟨369,true,(156357/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,3,false⟩) [32,22,48,57,2,14],⟨236,true,(130499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,9,false⟩) [32,22,48,57,43,34,19],⟨269,false,(370167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,9,false⟩) [32,59,56,7,8,24],⟨379,true,(64079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [58,25,20,61,3,5,56],⟨156,true,(51727/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [58,25,20,61,19,24,47],⟨569,true,(220893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,3,false⟩) [36,65,60,22,32,8],⟨136,false,(456231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,3,9,true⟩) [36,65,60,22,36],⟨369,false,(485827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [67,29,63,25,2,50,43],⟨127,true,(239049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [67,29,63,25,5,64,10],⟨157,true,(47619/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,2,5,true⟩) [67,29,63,25,14,17,19],⟨257,true,(13117/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [31,68,7],⟨237,false,(547711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [32,7,69],⟨357,false,(110729/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [72,22,54],⟨367,false,(3869/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [63,25,29],⟨369,true,(157079/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [61,29,20,74,73],⟨269,true,(41751/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [61,29,20,74,62],⟨367,true,(55857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [20,8,29,2,75,7,66],⟨279,true,(200013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 5 6 7 9)) [54,8,29,5,65,7,66],⟨579,true,(26681/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 5 6)) [5,20,22,68,57,70,71],⟨156,true,(343/1600)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [20,5,53,14,68,22,72],⟨126,true,(225803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [20,24,29,14,77,22,72],⟨269,true,(106969/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 5 9)) [5,29,10,76,8,54,36],⟨167,true,(109073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 5 9)) [14,29,24,20,19,76,34],⟨567,true,(104997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [76,7,82],⟨136,true,(313787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [34,77,63],⟨237,false,(528513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [22,76,83],⟨357,true,(309711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [63,76,29],⟨369,true,(41609/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,3,false⟩) [32,22,79,84,2,14],⟨236,true,(33503/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,9,false⟩) [32,22,79,84,43,34,19],⟨269,false,(342589/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,5,9,false⟩) [32,22,79,84,10,36],⟨569,false,(46031/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,9,false⟩) [32,86,69,7,8,24],⟨379,true,(131483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [85,76,20,88,43,8,13],⟨169,true,(12801/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [85,76,20,88,19,24,78],⟨569,true,(123341/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [34,87,81,88,3,5,10],⟨156,true,(121543/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,3,false⟩) [36,93,87,22,32,8],⟨136,false,(431271/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,3,9,true⟩) [36,93,87,22,36],⟨369,false,(230019/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [96,29,91,76,2,80,43],⟨127,true,(263647/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [96,29,91,76,5,94,10],⟨157,true,(16087/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [32,7,98],⟨357,false,(423619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [88,20,76],⟨237,true,(169363/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [91,76,29],⟨369,true,(336197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,5,9⟩)) [17,101,81,22,90],⟨236,true,(27787/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [102,29,20,101,89],⟨367,true,(6449/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [20,8,29,2,81,7,95],⟨279,true,(221709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 5 6 7 9)) [83,8,29,5,93,7,95],⟨579,true,(116057/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [20,5,82,14,97,22,99],⟨126,true,(30299/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 2 6 7 9)) [20,24,29,14,104,22,99],⟨269,true,(228447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 5 9)) [5,29,10,103,8,83,36],⟨167,true,(55743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 5 9)) [14,29,24,20,19,103,34],⟨567,true,(53743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 5 7)) [5,29,86,92,7,93,96],⟨157,true,(259109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [100,97,7],⟨123,true,(695373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [103,7,108],⟨136,true,(166733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [102,20,103],⟨237,true,(72183/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [34,104,91],⟨237,false,(125873/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [22,103,109],⟨357,true,(164733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [91,103,29],⟨369,true,(353463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,9,false⟩) [32,22,94,112,43,34,19],⟨269,false,(79417/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,5,9,false⟩) [32,22,94,112,10,36],⟨569,false,(69583/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,5,true⟩) [32,115,110,7,32],⟨157,false,(70309/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,9,false⟩) [32,115,110,7,8,24],⟨379,true,(134551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [114,103,20,102,43,8,13],⟨169,true,(829/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [114,103,20,102,19,24,105],⟨569,true,(51767/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,3,false⟩) [36,122,116,22,32,8],⟨136,false,(419509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,3,9,true⟩) [36,122,116,22,36],⟨369,false,(89577/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [124,29,120,103,111,106,43],⟨127,true,(273713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [113,125,7],⟨123,true,(181907/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [22,116,122],⟨359,true,(352649/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [120,103,29],⟨369,true,(356531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,5,9⟩)) [17,128,107,22,118],⟨236,true,(9773/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,7,9⟩)) [129,29,20,128,117],⟨367,true,(30031/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [115,13,7,105,119],⟨379,true,(37141/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [20,8,29,126,107,7,123],⟨279,true,(238597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 5 6 7 9)) [109,8,29,5,122,7,123],⟨579,true,(242029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 2 3 5 9)) [14,29,127,20,19,130,34],⟨567,true,(27941/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 5 7)) [5,29,115,121,7,122,124],⟨157,true,(68519/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [34,132,131],⟨237,false,(469523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [22,130,134],⟨357,true,(354919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [131,137,133],⟨359,true,(93189/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [131,130,29],⟨369,true,(391719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,5,true⟩) [32,137,135,7,32],⟨157,false,(81523/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,5,9,true⟩) [136,130,20,129,19,138,133],⟨569,true,(286167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,7,false⟩) [36,141,139,22,7,140,13],⟨167,false,(127391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,3,9,true⟩) [36,141,139,22,36],⟨369,false,(420553/1000000)⟩⟩]

def recordsRootppmmppmp : Array Endpoint := recordsThrough seedsRootppmmppmp stepsRootppmmppmp 107

theorem recordsRootppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppmp) : RecordsHold A recordsRootppmmppmp := by
  have hsigns := signsRootppmmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmppmp_sound S hp) (ancestorsRootppmmppmp_sound S hp) seedsRootppmmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmppmp stepsRootppmmppmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmppmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmmppmp stepsRootppmmppmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmmppmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmmppmp stepsRootppmmppmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmmppmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmmppmp stepsRootppmmppmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmmppmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmmppmp stepsRootppmmppmp 107) :=
    S.run_area hsigns h3 (ss := (stepsRootppmmppmp.drop 96).take 11) (by decide +kernel)
  exact h4

def endRootppmmppmp : ScalarEnd := .baryZero ⟨(3,9,6),7,1,7,false⟩ [143,29,131,130,7,142,13]

theorem terminalRootppmmppmp_checked : endRootppmmppmp.check tableRootppmmppmp recordsRootppmmppmp = true := by decide +kernel

theorem caseRootppmmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmppmp) : False :=
  S.scalar_end (signsRootppmmppmp_sound S hp) (recordsRootppmmppmp_sound S hp) terminalRootppmmppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
