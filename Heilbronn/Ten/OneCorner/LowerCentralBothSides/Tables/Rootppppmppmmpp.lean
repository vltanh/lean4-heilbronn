module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmp

/-! Exact signed and affine deductions for rootppppmppmmpp. -/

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

def pathRootppppmppmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) true]

def inputRootppppmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : inputRootppppmppmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp))) (boxRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmpp : List SignStep := [
   .box (0,6,9) true (-215888393/15625000000),
   .box (0,7,8) false (5444209739/62500000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (77341666319/1000000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (6,7,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (16783673787/25000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmpp : List SFact := conclusions (initial ++ pathRootppppmppmmpp) traceRootppppmppmmpp

theorem signsRootppppmppmmpp_checked :
    replaySigns inputRootppppmppmmpp (initial ++ pathRootppppmppmmpp) traceRootppppmppmmpp = some tableRootppppmppmmpp := by decide +kernel

theorem signsRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : AllHold (SFact.Holds V) tableRootppppmppmmpp :=
  S.stage_signs hp (inputRootppppmppmmpp_sound S hp) signsRootppppmppmmpp_checked

def seedsRootppppmppmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(101219012687/500000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 4,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(484364563/1250000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(19247/200000)⟩ 5,(19247/200000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(33843/200000)⟩ 6,(33843/200000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 7,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 8,(60101/500000)),
   (.ancestor ⟨145,true,(39297/125000)⟩ 9,(39297/125000)),
   (.ancestor ⟨146,true,(297617/1000000)⟩ 10,(297617/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(16047/125000)⟩ 11,(16047/125000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 12,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(69801/250000)⟩ 13,(69801/250000)),
   (.ancestor ⟨247,true,(102259/1000000)⟩ 14,(102259/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 15,(113207/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(103821/1000000)⟩ 16,(103821/1000000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 17,(119711/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨467,true,(23569/250000)⟩ 18,(23569/250000)),
   (.ancestor ⟨469,true,(70069/250000)⟩ 19,(70069/250000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 20,(12089/15625)),
   (.cap (0,2,6) true .box,(1752721927/3125000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(107178503/125000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 21,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,4) true .box,(61250831439/100000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 22,(674361/1000000)),
   (.ancestor ⟨247,false,(277909/500000)⟩ 23,(277909/500000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(74869976031/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 121,
   recordAt recordsRootppppmppmmp 10,
   recordAt recordsRootppppmppmmp 11,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmppmmp 15,
   recordAt recordsRootppppmppmmp 16,
   recordAt recordsRootppppmppmmp 19,
   recordAt recordsGlobalFinal 134,
   recordAt recordsRootppppmppmmp 56,
   recordAt recordsRootppppmppmmp 50,
   recordAt recordsGlobalFinal 142,
   recordAt recordsRootppppmppmmp 54,
   recordAt recordsGlobalFinal 138,
   recordAt recordsRootppppmppmmp 55,
   recordAt recordsRootppppmppmmp 58,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootppppmppmmp 42,
   recordAt recordsRootppppmppmmp 45,
   recordAt recordsRootppppmppmmp 46]

theorem seedsRootppppmppmmpp_checked :
    (seedsRootppppmppmmpp.all (fun (b,v) => b.check inputRootppppmppmmpp tableRootppppmppmmpp ancestorsRootppppmppmmpp v)) = true := by decide +kernel

theorem ancestorsRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : RecordsHold A ancestorsRootppppmppmmpp := by
  intro i hi
  have h : i < 24 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 10
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 11
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 15
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 16
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 19
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 56
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 50
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 142
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 54
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 58
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 45
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpp) (by decide +kernel) hp)) 46

def stepsRootppppmppmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [40,26,54,14,41,25,67],⟨279,true,(104267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 4)) [32,29,18,38,14,46,62],⟨468,true,(101519/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [24,65],⟨136,true,(60197/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [40,70],⟨248,true,(127413/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,8,3,4) true) [51,73],⟨369,true,(141723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,33,78,16,55,56],⟨16,false,(187143/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,4,false⟩) [64,38,29,16,18,32,43],⟨346,true,(118847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,16,20,34,47],⟨367,true,(116891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,38,29,16,30,76,54],⟨679,true,(94363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [65,42,25,20,56,60],⟨37,false,(742041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [65,42,25,20,62,68],⟨237,false,(148591/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,6,8,false⟩) [65,42,25,20,29,46,77],⟨678,true,(943/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [69,44,36,33,14,18,23],⟨146,true,(7471/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [86,83,37,33,59,85],⟨67,false,(15933/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [86,83,37,33,15,19,27],⟨156,true,(5523/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,1,9,true⟩) [72,87,38,37,17,30,31],⟨169,true,(48719/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [74,84,53,50,23,90,28],⟨157,true,(128863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [75,54,53,52,2,4,5],⟨17,true,(147941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [75,54,53,52,88,29,91],⟨167,true,(30119/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [75,54,53,52,79,71],⟨247,false,(138719/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,25,92],⟨145,true,(314863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [50,25,94],⟨146,true,(38469/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,83],⟨237,true,(302891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,80],⟨239,true,(327723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [37,38,87],⟨278,true,(2803/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,96,15,18,63],⟨135,true,(21179/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [100,26,54,14,41,25,67],⟨279,true,(10441/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,37,20,8,93,33,85],⟨126,true,(24099/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [38,103,29],⟨128,true,(70599/250000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [97,65],⟨136,true,(62247/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [100,95],⟨248,true,(25653/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [81,90,11,3,57,66],⟨145,false,(83721/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,33,105,103,55,56],⟨16,false,(11687/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,103,20,98,47],⟨367,true,(1497/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,38,29,103,22,99,48],⟨369,true,(72473/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,7,9,false⟩) [64,38,29,103,30,102,54],⟨679,true,(4719/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [107,49,92,25,21,43,45],⟨378,true,(103829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [86,109,37,33,15,101,92],⟨156,true,(11057/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [74,111,53,50,96,113,28],⟨157,true,(128959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [75,54,53,52,97,29,91],⟨167,true,(121641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [75,54,53,52,106,71],⟨247,false,(110953/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,25,114],⟨145,true,(314959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [50,25,115],⟨146,true,(308917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,109],⟨237,true,(1911/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,110],⟨239,true,(165473/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [53,50,111],⟨469,true,(35207/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,117,15,18,63],⟨135,true,(84737/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [119,1,20,6,62],⟨37,true,(4887/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 7 8 9)) [54,1,31,123,30,10,61],⟨178,true,(24311/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 1 2 3)) [0,112,6,124,1,100,62],⟨78,true,(53361/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [100,116],⟨248,true,(25659/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [108,113,11,3,57,66],⟨145,false,(167421/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,103,20,119,112],⟨367,true,(120109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,38,29,103,22,120,48],⟨369,true,(18167/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,8,true⟩) [127,49,114,25,21,43,45],⟨378,true,(103831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [86,128,37,33,15,122,114],⟨156,true,(1728/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [74,111,53,50,117,131,28],⟨157,true,(8061/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [75,54,53,52,118,29,91],⟨167,true,(121793/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [75,54,53,52,126,71],⟨247,false,(554761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,25,132],⟨145,true,(9843/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [50,25,133],⟨146,true,(309069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,128],⟨237,true,(306109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,129],⟨239,true,(41417/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,135,15,18,63],⟨135,true,(84741/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [125,26,54,2,12,25,67],⟨79,true,(24739/250000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [100,134],⟨248,true,(16037/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [55,15,7,3,140,30,102],⟨579,true,(95087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,103,20,137,130],⟨367,true,(120151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,38,29,103,22,138,48],⟨369,true,(145383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [86,143,37,33,15,139,132],⟨156,true,(27649/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [74,111,53,50,135,145,28],⟨157,true,(128979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [75,54,53,52,136,29,91],⟨167,true,(121813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,25,146],⟨145,true,(314979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [50,25,147],⟨146,true,(309089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,143],⟨237,true,(306151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,144],⟨239,true,(331383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [53,49,142],⟨459,true,(281087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,103,20,150,130],⟨367,true,(30039/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,38,29,103,22,151,48],⟨369,true,(145389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [74,111,53,50,148,145,28],⟨157,true,(6449/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,6,false⟩) [75,54,53,52,149,29,91],⟨167,true,(15227/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,25,155],⟨145,true,(15749/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [50,25,156],⟨146,true,(77273/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,153],⟨237,true,(76539/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,154],⟨239,true,(331389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,157,15,18,63],⟨135,true,(42371/250000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [158,65],⟨136,true,(31259/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,7,false⟩) [64,38,29,103,20,159,130],⟨367,true,(120157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,3,9,false⟩) [64,38,29,103,22,160,48],⟨369,true,(14539/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [86,163,37,33,15,161,155],⟨156,true,(110597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [165,3,11],⟨16,true,(296597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,37,163],⟨237,true,(306157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,39,164],⟨239,true,(33139/100000)⟩⟩]

def recordsRootppppmppmmpp : Array Endpoint := recordsThrough seedsRootppppmppmmpp stepsRootppppmppmmpp 93

theorem recordsRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : RecordsHold A recordsRootppppmppmmpp := by
  have hsigns := signsRootppppmppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmpp_sound S hp) (ancestorsRootppppmppmmpp_sound S hp) seedsRootppppmppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmpp stepsRootppppmppmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmpp stepsRootppppmppmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmpp stepsRootppppmppmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmpp stepsRootppppmppmmpp 93) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmppmmpp.drop 72).take 21) (by decide +kernel)
  exact h3

def factorsRootppppmppmmpp : List PhysicalFactor := [
   ⟨.endpoint (4,5,9) false 152,[((-281087/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 121,[((-35207/125000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),89,166⟩,[((-4725680001/25000000000),[]),((-4821/12500),[0,6]),((1023/1000),[0,8]),((296597/1000000),[6,9]),((-296597/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),58,9⟩,[((-657030599721001/3125000000000000),[]),((374863/1000000),[1,7]),((-1444153073/3125000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmmpp : List Polynomial := factorsRootppppmppmmpp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : ∀ p ∈ polynomialsRootppppmppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmpp_sound S hp) (signsRootppppmppmmpp_sound S hp) (recordsRootppppmppmmpp_sound S hp)
  decide +kernel

def midRootppppmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmmpp : List Cut := [
   ⟨0,3,true,(385893/1000000)⟩,
   ⟨1,7,false,(635977/1000000)⟩,
   ⟨2,8,true,(6499/25000)⟩,
   ⟨3,6,true,(91067/250000)⟩,
   ⟨2,8,true,(129987/500000)⟩]

theorem midRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : midRootppppmppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpp) : boxRootppppmppmmpp.Holds x := by
  have hb := midRootppppmppmmpp_sound S hp
  have hf := factorsRootppppmppmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((385893/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((91067/250000),(171459/200000)),((37733/200000),(635977/1000000)),((129987/500000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmpp.drop 0).take 5) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
