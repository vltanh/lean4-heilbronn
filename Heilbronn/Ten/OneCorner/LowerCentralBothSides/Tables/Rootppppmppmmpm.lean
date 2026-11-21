module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmp

/-! Exact signed and affine deductions for rootppppmppmmpm. -/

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

def pathRootppppmppmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false]

def inputRootppppmppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : inputRootppppmppmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp))) (boxRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmpm : List SignStep := [
   .box (0,6,9) true (-215888393/15625000000),
   .box (0,7,8) false (5444209739/62500000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (77341666319/1000000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (16783673787/25000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmpm : List SFact := conclusions (initial ++ pathRootppppmppmmpm) traceRootppppmppmmpm

theorem signsRootppppmppmmpm_checked :
    replaySigns inputRootppppmppmmpm (initial ++ pathRootppppmppmmpm) traceRootppppmppmmpm = some tableRootppppmppmmpm := by decide +kernel

theorem signsRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : AllHold (SFact.Holds V) tableRootppppmppmmpm :=
  S.stage_signs hp (inputRootppppmppmmpm_sound S hp) signsRootppppmppmmpm_checked

def seedsRootppppmppmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(101219012687/500000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(14821/50000)⟩ 0,(14821/50000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 1,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 2,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 3,(374863/1000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(484364563/1250000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(33843/200000)⟩ 4,(33843/200000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(39297/125000)⟩ 5,(39297/125000)),
   (.ancestor ⟨146,true,(297617/1000000)⟩ 6,(297617/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(140391/500000)⟩ 7,(140391/500000)),
   (.ancestor ⟨157,true,(16047/125000)⟩ 8,(16047/125000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 9,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 10,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 11,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨467,true,(23569/250000)⟩ 12,(23569/250000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 13,(12089/15625)),
   (.cap (0,2,6) true .box,(1752721927/3125000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(107178503/125000000)),
   (.cap (0,4,8) false .box,(479735424879/500000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 14,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨126,false,(509311/1000000)⟩ 15,(509311/1000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨135,false,(2168/3125)⟩ 16,(2168/3125)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.ancestor ⟨145,false,(134059/200000)⟩ 17,(134059/200000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,4) true .box,(61250831439/100000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 18,(674361/1000000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.ancestor ⟨247,false,(277909/500000)⟩ 19,(277909/500000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 20,(423169/1000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmmpm : Array Endpoint := #[
   recordAt recordsRootppppmppmmp 49,
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 144,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmppmmp 11,
   recordAt recordsRootppppmppmmp 15,
   recordAt recordsRootppppmppmmp 16,
   recordAt recordsRootppppmppmmp 61,
   recordAt recordsRootppppmppmmp 19,
   recordAt recordsGlobalFinal 131,
   recordAt recordsGlobalFinal 134,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootppppmppmmp 55,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootppppmppmmp 42,
   recordAt recordsRootppppmppmmp 43,
   recordAt recordsRootppppmppmmp 48,
   recordAt recordsRootppppmppmmp 51,
   recordAt recordsRootppppmppmmp 45,
   recordAt recordsRootppppmppmmp 46,
   recordAt recordsRootppppmppmmp 47]

theorem seedsRootppppmppmmpm_checked :
    (seedsRootppppmppmmpm.all (fun (b,v) => b.check inputRootppppmppmmpm tableRootppppmppmmpm ancestorsRootppppmppmmpm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : RecordsHold A ancestorsRootppppmppmmpm := by
  intro i hi
  have h : i < 21 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 49
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 144
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 11
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 15
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 16
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 61
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 19
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 131
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 134
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 55
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 43
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 48
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 51
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 45
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 46
  · exact S.area_record (recordsRootppppmppmmp_sound S (scope_sound (earlier := pathRootppppmppmmp) (later := pathRootppppmppmmpm) (by decide +kernel) hp)) 47

def stepsRootppppmppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.six 1 6 0 2 4 8)) [8,27,33,4,10,21,53],⟨126,true,(6659/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [14,39,20,32,15,37,65],⟨136,true,(4777/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,40,7,27,1,36,54],⟨68,true,(12447/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [40,71,27],⟨138,true,(14077/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [47,15,9,3,72,27,36],⟨568,true,(48391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [54,32,71,70,47,48],⟨16,false,(188057/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [57,38,22,19,48,52],⟨37,false,(742041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [57,38,22,19,54,63],⟨237,false,(148591/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,71,15,31,34],⟨256,true,(28837/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [60,41,24,22,71,37,39],⟨367,true,(11669/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [64,39,78,32,14,17,20],⟨146,true,(7471/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [77,79,35,32,51,76],⟨67,false,(15933/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [77,79,35,32,15,18,24],⟨156,true,(5523/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [68,45,44,42,20,82,26],⟨157,true,(64191/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,42,23,27,29],⟨178,true,(125111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [69,46,44,43,2,5,6],⟨17,true,(147941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [82,3,12],⟨16,true,(14823/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [41,22,83],⟨145,true,(157191/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [43,22,84],⟨148,true,(311111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,78,39],⟨235,true,(75337/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,8) 6)) [39,40,74],⟨358,true,(141391/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,87,15,17,55],⟨135,true,(84609/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 4 8)) [8,73,33,1,10,17,54],⟨48,true,(71863/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 4 8)) [8,27,33,86,10,80,53],⟨126,true,(106667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [14,39,87,32,15,37,65],⟨136,true,(95541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [13,41,89,22,15,38,58],⟨247,true,(21051/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,46,92,28,5,44,62],⟨79,true,(98579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [40,94,27],⟨138,true,(281541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [75,82,12,3,49,61],⟨145,false,(670273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [75,82,12,3,96,28,45],⟨579,true,(93819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,94,15,89,34],⟨256,true,(118033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [98,41,83,22,62,25],⟨178,false,(148003/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [64,39,100,32,14,17,87],⟨146,true,(298841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [64,39,100,32,95,38,41],⟨467,true,(9469/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [77,79,35,32,15,91,83],⟨156,true,(55231/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [68,45,44,103,14,93,16],⟨127,true,(34663/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [68,45,44,103,87,104,26],⟨157,true,(2006/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,103,88,27,29],⟨178,true,(129623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [104,3,12],⟨16,true,(148231/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [41,22,106],⟨145,true,(19649/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [43,22,107],⟨148,true,(315623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,100,39],⟨235,true,(304033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [44,41,99],⟨459,true,(279819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [13,109,15,17,55],⟨135,true,(169219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [13,41,111,22,15,38,58],⟨247,true,(52807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,94,15,111,34],⟨256,true,(29589/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [64,39,115,32,105,19,106],⟨167,true,(4167/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [64,39,115,32,114,38,41],⟨467,true,(94739/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,117,110,27,29],⟨178,true,(65147/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [43,22,118],⟨148,true,(158147/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,115,39],⟨235,true,(76089/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [13,41,120,22,15,38,58],⟨247,true,(52829/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,79,7,116,1,35,54],⟨67,true,(31763/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,94,15,120,34],⟨256,true,(23679/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [64,39,123,32,121,38,41],⟨467,true,(18949/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,124,119,27,29],⟨178,true,(65197/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [43,22,125],⟨148,true,(158197/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,123,39],⟨235,true,(60879/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [13,41,127,22,15,38,58],⟨247,true,(105663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,94,15,127,34],⟨256,true,(118399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [64,39,129,32,128,38,41],⟨467,true,(47373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,130,126,27,29],⟨178,true,(130409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [43,22,131],⟨148,true,(316409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,129,39],⟨235,true,(304399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [44,130,45],⟨469,true,(140373/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 4)) [30,104,17,129,14,39,54],⟨456,true,(28567/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [59,40,27,94,15,133,34],⟨256,true,(74/625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,8,false⟩) [68,45,44,130,132,27,29],⟨178,true,(130411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [32,136,39],⟨235,true,(761/2500)⟩⟩]

def recordsRootppppmppmmpm : Array Endpoint := recordsThrough seedsRootppppmppmmpm stepsRootppppmppmmpm 69

theorem recordsRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : RecordsHold A recordsRootppppmppmmpm := by
  have hsigns := signsRootppppmppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmpm_sound S hp) (ancestorsRootppppmppmmpm_sound S hp) seedsRootppppmppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmpm stepsRootppppmppmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmpm stepsRootppppmppmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmpm stepsRootppppmppmmpm 69) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmmpm.drop 48).take 21) (by decide +kernel)
  exact h2

def factorsRootppppmppmmpm : List PhysicalFactor := [
   ⟨.endpoint (2,3,5) true 138,[((-761/2500),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (3,5,8) true 90,[((-141391/500000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,7) false 41,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 112,[((-279819/1000000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 134,[((-140373/500000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 19,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 97,[((-281541/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,5,6) false 12,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,75⟩,[((-52467903/250000000),[]),((-67693/250000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),81,108⟩,[((-2361764523/12500000000),[]),((-4821/12500),[0,6]),((1023/1000),[0,8]),((148231/500000),[6,9]),((-148231/500000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),50,11⟩,[((-657030599721001/3125000000000000),[]),((374863/1000000),[1,7]),((-1444153073/3125000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmmpm : List Polynomial := factorsRootppppmppmmpm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : ∀ p ∈ polynomialsRootppppmppmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmpm_sound S hp) (signsRootppppmppmmpm_sound S hp) (recordsRootppppmppmmpm_sound S hp)
  decide +kernel

def midRootppppmppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((191629/500000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((11379/31250),(171459/200000)),((37733/200000),(1993/3125)),((32483/125000),(45669/62500)),((63383/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmmpm : List Cut := [
   ⟨6,11,false,(598219/1000000)⟩,
   ⟨1,11,false,(563551/1000000)⟩,
   ⟨3,3,true,(38409/100000)⟩,
   ⟨4,7,false,(637153/1000000)⟩,
   ⟨0,4,false,(307829/500000)⟩,
   ⟨8,11,false,(472527/1000000)⟩,
   ⟨9,7,true,(57891/250000)⟩,
   ⟨10,8,true,(263877/1000000)⟩,
   ⟨11,6,true,(91053/250000)⟩,
   ⟨3,3,true,(192203/500000)⟩,
   ⟨2,8,false,(73049/100000)⟩,
   ⟨7,5,true,(68517/500000)⟩,
   ⟨8,11,false,(14763/31250)⟩,
   ⟨3,3,true,(77257/200000)⟩,
   ⟨5,9,true,(253549/500000)⟩,
   ⟨2,8,false,(729677/1000000)⟩,
   ⟨8,11,false,(117939/250000)⟩,
   ⟨5,9,true,(20289/40000)⟩]

theorem midRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : midRootppppmppmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpm) : boxRootppppmppmmpm.Holds x := by
  have hb := midRootppppmppmmpm_sound S hp
  have hf := factorsRootppppmppmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmpm.drop 0).take 18) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
