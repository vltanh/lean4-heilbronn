module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmp

/-! Exact signed and affine deductions for rootppppmmpm. -/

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

def pathRootppppmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) false]

def inputRootppppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : inputRootppppmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp))) (boxRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpm : List SignStep := [
   .box (0,5,9) true (86037429573/1000000000000),
   .box (0,6,9) true (-1568683971/125000000000),
   .box (0,7,9) true (-68195677/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-6335729811/1000000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,4,6) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) true)]

def tableRootppppmmpm : List SFact := conclusions (initial ++ pathRootppppmmpm) traceRootppppmmpm

theorem signsRootppppmmpm_checked :
    replaySigns inputRootppppmmpm (initial ++ pathRootppppmmpm) traceRootppppmmpm = some tableRootppppmmpm := by decide +kernel

theorem signsRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : AllHold (SFact.Holds V) tableRootppppmmpm :=
  S.stage_signs hp (inputRootppppmmpm_sound S hp) signsRootppppmmpm_checked

def seedsRootppppmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨128,true,(116957/1000000)⟩ 1,(116957/1000000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 3,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (2,4,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 6,(18341/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 7,(12089/15625)),
   (.cap (0,1,7) false .box,(216212017/312500000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,7) true .box,(816201163/1250000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 8,(153/500)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨279,false,(58773/100000)⟩ 9,(58773/100000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmmpm : Array Endpoint := #[
   ⟨29,true,(374863/1000000)⟩,
   ⟨128,true,(116957/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨279,false,(58773/100000)⟩]

theorem seedsRootppppmmpm_checked :
    (seedsRootppppmmpm.all (fun (b,v) => b.check inputRootppppmmpm tableRootppppmmpm ancestorsRootppppmmpm v)) = true := by decide +kernel

private theorem ancestorRootppppmmpmValue0 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue1 :
    recordAt recordsRootppppmmp 30 = (⟨128,true,(116957/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue2 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue3 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue4 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue5 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue6 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue7 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue8 :
    recordAt recordsRootppppmmp 33 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmValue9 :
    recordAt recordsRootppppmmp 28 = (⟨279,false,(58773/100000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : RecordsHold A ancestorsRootppppmmpm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 141)
  · change (⟨128,true,(116957/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue1 ▸ (S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpm) (by decide +kernel) hp)) 30)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 137)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 134)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 127)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpm) (by decide +kernel) hp)) 120)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue8 ▸ (S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpm) (by decide +kernel) hp)) 33)
  · change (⟨279,false,(58773/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmValue9 ▸ (S.area_record (recordsRootppppmmp_sound S (scope_sound (earlier := pathRootppppmmp) (later := pathRootppppmmpm) (by decide +kernel) hp)) 28)

def stepsRootppppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [55,39,15],⟨26,false,(126477/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [17,4,24,0,53],⟨129,true,(29239/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [39,9,40,8,65],⟨26,true,(12933/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [33,19,39,17,60],⟨246,true,(11209/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [71,69,40,17,64],⟨126,true,(2509/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,7,9⟩)) [29,41,32,33,64],⟨237,true,(126889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,6,7,9⟩)) [73,40,32,39,65],⟨236,true,(64947/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [35,2,24,6,59],⟨49,true,(199801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [64,61,29,24,17],⟨349,false,(324999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [35,4,24,9,57],⟨129,true,(64237/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [16,14,30,4,18,11,56],⟨135,true,(164227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [37,23,41,78,38,22,58],⟨579,true,(51627/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 4 9)) [6,25,35,3,75,18,56],⟨145,true,(138771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 7 8 9)) [51,17,28,33,27,34,64],⟨178,true,(56239/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 7)) [21,41,43,77,22,35,63],⟨147,true,(25689/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [35,22,24,73,77,43,59],⟨379,true,(50197/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [39,70,15],⟨27,true,(36183/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [13,14,79],⟨79,true,(144627/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [39,72,26],⟨127,true,(7159/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [48,82,81],⟨148,true,(333923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [47,83,51],⟨389,true,(143197/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [17],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [52,18,7,3,10,21,29],⟨345,true,(133027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,85,27,41],⟨579,true,(138947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,3,true⟩) [55,39,15,70,1,16,22],⟨136,true,(232277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,3,4,false⟩) [55,39,15,70,10,29,43],⟨346,true,(57311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,3,9,false⟩) [55,39,15,70,11,32,83],⟨369,true,(61161/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [58,74,92,72,24,35,45],⟨469,true,(251677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [58,73,22,86,24,35,45],⟨479,true,(39133/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,0,9,false⟩) [64,96,41,33,56,57],⟨79,false,(11494/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,4,true⟩) [64,96,41,33,64],⟨247,false,(169099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,9,false⟩) [64,96,41,33,64],⟨279,false,(262099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [64,96,41,33,31,44,88],⟨378,true,(23249/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [99,50,40,39,84,9],⟨26,true,(5893/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [99,50,40,39,73,32],⟨236,true,(145637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [99,50,40,39,33,35],⟨246,true,(17453/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [39,101,15],⟨27,true,(15193/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,91],⟨79,true,(324947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [102,36,46],⟨235,true,(331637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,103,40],⟨469,false,(270553/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [100,83,51],⟨389,true,(309639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [48,96,51],⟨489,true,(85633/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [39,9,40,104,99],⟨26,true,(60207/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [103,77,40,17,64],⟨126,true,(533/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [16,14,106,4,18,11,56],⟨135,true,(169793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [39,110,15],⟨27,true,(153207/500000)⟩⟩,
   ⟨.support (.pentagon (2,5,1,9,7) false) [37,99],⟨259,true,(34009/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,105,27,41],⟨579,true,(71619/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,2,7,true⟩) [97,115,14,13,55,99],⟨257,false,(583231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [63,94,40,102,18,112,25],⟨156,true,(12667/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [63,83,41,73,18,112,25],⟨157,true,(118009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [64,96,41,33,31,44,108],⟨378,true,(119039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,4,true⟩) [116,49,39,36,17,80,82],⟨146,true,(13767/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [99,50,40,39,113,9],⟨26,true,(120867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [117,3,12],⟨16,true,(35917/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [118,3,13],⟨17,true,(304009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [39,121,15],⟨27,true,(306867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,115],⟨79,true,(164619/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [119,83,51],⟨389,true,(312433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [39,9,40,124,99],⟨26,true,(30237/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 6)) [90,40,46,35,93,114,63],⟨456,true,(107981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [39,127,15],⟨27,true,(76737/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [103,36,128],⟨245,true,(68121/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,125,27,41],⟨579,true,(71877/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [64,96,41,33,31,44,126],⟨378,true,(191/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [99,50,40,39,129,9],⟨26,true,(60481/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [39,133,15],⟨27,true,(153481/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,131],⟨79,true,(164877/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [132,83,51],⟨389,true,(312769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [39,9,40,134,99],⟨26,true,(24193/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [39,137,15],⟨27,true,(61393/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,135,27,41],⟨579,true,(17977/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [64,96,41,33,31,44,136],⟨378,true,(23883/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,139],⟨79,true,(41227/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [140,83,51],⟨389,true,(312809/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,141,27,41],⟨579,true,(143823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,8,true⟩) [64,96,41,33,31,44,142],⟨378,true,(5971/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,143],⟨79,true,(329823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [144,22,81],⟨138,true,(162449/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [144,83,51],⟨389,true,(156407/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [52,18,7,3,145,27,41],⟨579,true,(8989/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,8,true⟩) [99,50,40,39,31,144,147],⟨368,true,(27337/200000)⟩⟩]

def recordsRootppppmmpm : Array Endpoint := recordsThrough seedsRootppppmmpm stepsRootppppmmpm 82

theorem recordsRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : RecordsHold A recordsRootppppmmpm := by
  have hsigns := signsRootppppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpm_sound S hp) (ancestorsRootppppmmpm_sound S hp) seedsRootppppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpm stepsRootppppmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpm stepsRootppppmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpm stepsRootppppmmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpm stepsRootppppmmpm 82) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpm.drop 72).take 10) (by decide +kernel)
  exact h3

def factorsRootppppmmpm : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 58)) [6,7] 20 16 146 31,[((-15107757/500000000),[]),((-23189895383/250000000000),[0,1]),((23189895383/250000000000),[0,10]),((-787/1000),[1,2]),((219939895383/250000000000),[1,11]),((787/1000),[2,10]),((-787/1000),[11])]⟩,
   ⟨.quadArea (1,2,3,9) false (.original (.scalar 58)) [6,7] 16 77 23 32,[((-20855047/250000000),[]),((-411237/500000),[0]),((-14321395383/250000000000),[0,1]),((219939895383/250000000000),[0,12]),((14321395383/250000000000),[1,13]),((-411237/500000),[2,12]),((411237/500000),[13])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 59)) [6,7] 17 77 24 35,[((-32271/500000),[]),((-712073497/12500000000),[0,1]),((-411237/500000),[0,3]),((10992998497/12500000000),[0,12]),((712073497/12500000000),[1,13]),((411237/500000),[3,13]),((-411237/500000),[12])]⟩,
   ⟨.quadArea (4,1,8,3) true (.original (.contact 2)) [7] 87 21 44 146,[((-15107757/500000000),[]),((449/1000),[0]),((-1),[0,2,3]),(1,[0,2,10]),((551/1000),[0,3]),((-1),[0,10]),(1,[2,3,11]),((-551/1000),[2,10]),((-551/1000),[3,11]),((551/1000),[10]),((-449/1000),[11])]⟩,
   ⟨.quadArea (9,2,8,3) true (.original (.scalar 63)) [6,7] 42 32 147 31,[((-14545851/500000000),[]),((-787/1000),[1,2]),((428341832661/500000000000),[1,11]),((-34841832661/500000000000),[1,13]),((787/1000),[2,10]),((34841832661/500000000000),[10,13]),((-787/1000),[11]),((-34841832661/500000000000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,0,2,false⟩,54,118,3,13,0,138,0⟩,[((-93/1000),[0,1]),((216212017/312500000),[1,5]),((-93/1000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,0,2,true⟩,55,39,15,137,0,0,55⟩,[((166465328061180772481/625000000000000000000),[]),((-17297685691/25000000000),[1,7]),((24193/200000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,1,3,true⟩,55,39,15,137,1,16,22⟩,[((-894991144263/25000000000000),[]),((9623560691/25000000000),[0]),((93/1000),[0,1]),((-17297685691/25000000000),[0,6]),((24193/200000),[0,8]),((-93/1000),[1,2]),((17297685691/25000000000),[2,6]),((-24193/200000),[2,8]),((-17297685691/25000000000),[7]),((24193/200000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),6,2,7,false⟩,55,39,15,137,138,0,0⟩,[((-17297685691/25000000000),[1,7]),((14972685691/25000000000),[1,9]),((-17297685691/25000000000),[6,9]),((17297685691/25000000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,7,9),5,0,2,false⟩,97,148,14,13,0,138,9⟩,[((11494/15625),[1,5]),((-93/1000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,58,102,92,111,0,0,5⟩,[((-145637/1000000),[0,1]),((-533/5000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,59,103,120,111,0,0,6⟩,[((-17453/125000),[0,1]),((-533/5000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,0,1,true⟩,63,94,40,102,0,1,4⟩,[((-17363223937473/500000000000000),[]),((-93/1000),[0]),((-61161/250000),[0,1]),((428341832661/500000000000),[0,6]),((-145637/1000000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,2,9,true⟩,63,94,40,102,0,32,0⟩,[((-93/1000),[1,2]),((428341832661/500000000000),[1,7]),((-381841832661/500000000000),[1,13]),((93/1000),[2,12]),((428341832661/500000000000),[6,13]),((-428341832661/500000000000),[7,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,63,83,41,73,0,1,4⟩,[((-16293630937473/500000000000000),[]),((-279/1000),[0]),((-50197/500000),[0,1]),((428341832661/500000000000),[0,8]),((-126889/1000000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,0,2,false⟩,64,95,40,103,0,6,9⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-17453/125000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,2,9,true⟩,64,95,40,103,0,35,0⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-68073/100000),[1,13]),((-93/1000),[3,13]),((77373/100000),[6,13]),((-77373/100000),[7,12]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),7,0,1,true⟩,64,96,41,33,0,2,4⟩,[((-11401707/500000000),[]),((-39133/250000),[0,1]),((-279/1000),[0,3]),((77373/100000),[0,8]),((-93/1000),[0,12])]⟩,
   ⟨.endpoint (2,3,4) true 89,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (3,4,9) true 76,[((-675001/1000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,4) true 61,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 31,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 32,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 102,[((-145637/1000000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 35,[((-347/500),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,4,5) true 130,[((-68121/200000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,4,6) true 103,[((-17453/125000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) true 41,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 37,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) false 39,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 40,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,8,9) false 147,[((-156407/500000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 149,[((-27337/200000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,9) false 95,[((-251677/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,8) false 146,[((-162449/500000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,9) true 23,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 92,[((-232277/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 24,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 138,[((-61393/200000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,1,7) false 123,[((-304009/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,6) false 122,[((-35917/125000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 13,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 14,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,2,8,7) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.relation (.quad (2,8,7,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 58)) [6,7] (.standard 1),[((-7527895383/250000000000),[0,1]),((7527895383/250000000000),[0,10]),((-53103/62500),[1,2]),((219939895383/250000000000),[1,11]),((53103/62500),[2,10]),((-53103/62500),[11])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 59)) [6,7] (.opposite [] [6,7] (139/10)),[((5165751503/12500000000),[0,1]),((-12927/10000),[0,3]),((10992998497/12500000000),[0,12]),((-5165751503/12500000000),[1,13]),((12927/10000),[3,13]),((-12927/10000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,7,9,1) [6] true (.standard 0),(1,2,7),(2,7,9),(1,2,9),true,true,true,(2697/5000),60,41⟩,[((-227720124477/1250000000000),[]),((-279/1000),[0,1]),((-651/2500),[0,8]),((2697/5000),[0,12]),((490701163/1250000000),[1,9]),((-141951163/1250000000),[1,13]),((816201163/1250000000),[8,13]),((-816201163/1250000000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,3,4) [7] true (.standard 0),(1,4,8),(1,3,8),(1,3,4),false,false,true,(2697/5000),62,146⟩,[((829396988320211/3125000000000000),[]),((1899499661/6250000000),[0]),((162449/500000),[0,3]),((-3930112161/6250000000),[0,10]),((-2697/5000),[2,3]),((5270749661/6250000000),[2,10]),((107251/500000),[3,11]),((-107251/500000),[10]),((-5270749661/6250000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 2),(2,4,9),(2,3,9),(3,4,9),true,true,true,(897/1000),64,32⟩,[((18001569/50000000),[]),((-203/1000),[1]),((77373/100000),[1,2]),((-57073/100000),[1,13]),((-897/1000),[2,3]),((12327/100000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-12327/100000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,9,2,8) [6,7] true (.standard 1),(3,8,9),(2,3,9),(2,3,8),false,true,false,(53103/62500),66,32⟩,[((-126092924849789/250000000000000),[]),((-61443813113/500000000000),[1,2]),((53103/62500),[1,11]),((-363380186887/500000000000),[1,13]),((347/500),[2,10]),((-285556186887/500000000000),[2,12]),((2432/15625),[10,13]),((-347/500),[11]),((-2432/15625),[11,12]),((285556186887/500000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,2,8) [6,7] true (.standard 1),(4,8,9),(2,4,9),(2,4,8),false,true,false,(53103/62500),109,64⟩,[((-6625682109/25000000000),[]),((-126779/250000),[1]),((53103/62500),[1,11]),((-85633/250000),[1,13]),((-77373/100000),[3,11]),((133307/500000),[3,13]),((77373/100000),[10]),((37959/500000),[10,13]),((-37959/500000),[11,12]),((-133307/500000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,8,3,4) [7] true (.standard 0),(4,8,9),(3,8,9),(3,4,9),false,false,true,(2697/5000),67,147⟩,[((15838201484146247/50000000000000000),[]),((-2697/5000),[2,3]),((71171996879/100000000000),[2,10]),((-17231996879/100000000000),[2,12]),((113293/500000),[3,11]),((156407/500000),[3,13]),((-113293/500000),[10]),((-48513396879/100000000000),[10,13]),((-71171996879/100000000000),[11]),((48513396879/100000000000),[11,12]),((-156407/500000),[12]),((17231996879/100000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,9,1,0) true,(0,2,6),(0,1,2),(1,2,6),true,false,true,(1023/1000),68,0⟩,[((-35287083/250000000),[]),((-129273/250000),[0,1]),((1023/1000),[0,6]),((279/1000),[1,7])]⟩]

def polynomialsRootppppmmpm : List Polynomial := factorsRootppppmmpm.map PhysicalFactor.polynomial

theorem factorsRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : ∀ p ∈ polynomialsRootppppmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpm_sound S hp) (signsRootppppmmpm_sound S hp) (recordsRootppppmmpm_sound S hp)
  decide +kernel

def midRootppppmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpm : Box := [((793123/1000000),(10997/12500)),((793123/1000000),(879439/1000000)),((708623/1000000),(879759/1000000)),((793123/1000000),(10993/12500)),((22637/200000),(502239/1000000)),((95519/500000),(599997/1000000)),((465711/1000000),(363661/500000)),((286881/1000000),(287631/500000)),((509669/1000000),(19661/25000)),((505761/1000000),(19669/25000)),((9237/10000),1),((105749/1000000),(430217/1000000)),((10571/100000),(90071/500000)),((923739/1000000),1)]

def cutsRootppppmmpm : List Cut := [
   ⟨18,3,true,(226989/500000)⟩,
   ⟨24,3,true,(24501/31250)⟩,
   ⟨24,12,false,(1159/6250)⟩,
   ⟨31,11,false,(568627/1000000)⟩,
   ⟨34,11,false,(277431/500000)⟩,
   ⟨19,2,true,(22853/50000)⟩,
   ⟨20,2,true,(64283/100000)⟩,
   ⟨32,6,false,(823407/1000000)⟩,
   ⟨33,7,false,(674723/1000000)⟩,
   ⟨40,6,true,(326607/1000000)⟩,
   ⟨23,6,false,(806361/1000000)⟩,
   ⟨38,9,true,(174523/500000)⟩,
   ⟨39,8,true,(345559/1000000)⟩,
   ⟨27,8,true,(225701/500000)⟩,
   ⟨25,4,false,(107767/200000)⟩,
   ⟨28,4,false,(1601/3125)⟩,
   ⟨41,5,true,(165171/1000000)⟩,
   ⟨26,6,false,(92477/125000)⟩,
   ⟨36,7,false,(647483/1000000)⟩,
   ⟨45,0,true,(64283/100000)⟩,
   ⟨43,1,true,(24501/31250)⟩,
   ⟨44,0,true,(24501/31250)⟩,
   ⟨49,10,true,(805877/1000000)⟩,
   ⟨0,10,true,(836357/1000000)⟩,
   ⟨1,13,true,(211347/250000)⟩,
   ⟨50,13,true,(215619/250000)⟩,
   ⟨2,13,true,(110707/125000)⟩,
   ⟨46,9,true,(13973/31250)⟩,
   ⟨51,8,true,(117071/250000)⟩,
   ⟨3,11,false,(548887/1000000)⟩,
   ⟨52,11,false,(541743/1000000)⟩,
   ⟨4,10,true,(419617/500000)⟩,
   ⟨54,2,true,(655337/1000000)⟩,
   ⟨54,10,true,(842629/1000000)⟩,
   ⟨55,10,true,(85027/100000)⟩,
   ⟨47,9,true,(249833/500000)⟩,
   ⟨48,11,false,(31823/62500)⟩,
   ⟨56,11,false,(497999/1000000)⟩,
   ⟨57,6,true,(24731/62500)⟩,
   ⟨5,5,true,(3451/20000)⟩,
   ⟨6,7,false,(314263/500000)⟩,
   ⟨7,7,false,(287631/500000)⟩,
   ⟨8,6,false,(184733/250000)⟩,
   ⟨9,5,true,(87569/500000)⟩,
   ⟨10,7,true,(52299/250000)⟩,
   ⟨11,7,true,(24569/100000)⟩,
   ⟨12,6,true,(396501/1000000)⟩,
   ⟨13,6,true,(105343/250000)⟩,
   ⟨14,8,true,(476449/1000000)⟩,
   ⟨15,7,true,(140009/500000)⟩,
   ⟨16,6,true,(217749/500000)⟩,
   ⟨17,8,true,(487537/1000000)⟩,
   ⟨21,10,true,(457851/500000)⟩,
   ⟨21,11,false,(22457/50000)⟩,
   ⟨22,2,true,(704727/1000000)⟩,
   ⟨24,3,true,(98677/125000)⟩,
   ⟨35,13,true,(889527/1000000)⟩,
   ⟨37,13,true,(45787/50000)⟩,
   ⟨30,6,true,(459471/1000000)⟩,
   ⟨27,8,true,(505921/1000000)⟩,
   ⟨29,6,false,(364067/500000)⟩,
   ⟨42,4,true,(111513/1000000)⟩,
   ⟨28,4,false,(252059/500000)⟩,
   ⟨41,5,true,(11819/62500)⟩,
   ⟨43,1,true,(98677/125000)⟩,
   ⟨44,0,true,(98677/125000)⟩,
   ⟨53,12,false,(182519/1000000)⟩,
   ⟨47,9,true,(503627/1000000)⟩,
   ⟨15,7,true,(285447/1000000)⟩,
   ⟨21,10,true,(920439/1000000)⟩,
   ⟨21,11,false,(438131/1000000)⟩,
   ⟨22,2,true,(176763/250000)⟩,
   ⟨24,3,true,(792373/1000000)⟩,
   ⟨37,13,true,(920477/1000000)⟩,
   ⟨30,6,true,(463161/1000000)⟩,
   ⟨27,8,true,(101627/200000)⟩,
   ⟨29,6,false,(181873/250000)⟩,
   ⟨42,4,true,(11299/100000)⟩,
   ⟨28,4,false,(125617/250000)⟩,
   ⟨41,5,true,(190611/1000000)⟩,
   ⟨43,1,true,(792373/1000000)⟩,
   ⟨44,0,true,(792373/1000000)⟩,
   ⟨53,12,false,(180819/1000000)⟩,
   ⟨47,9,true,(252637/500000)⟩,
   ⟨15,7,true,(143151/500000)⟩,
   ⟨21,10,true,(5769/6250)⟩,
   ⟨21,11,false,(431841/1000000)⟩,
   ⟨22,2,true,(708313/1000000)⟩,
   ⟨24,3,true,(792821/1000000)⟩,
   ⟨37,13,true,(923079/1000000)⟩,
   ⟨30,6,true,(93039/200000)⟩,
   ⟨27,8,true,(127341/250000)⟩,
   ⟨29,6,false,(727391/1000000)⟩,
   ⟨42,4,true,(113149/1000000)⟩,
   ⟨28,4,false,(502289/1000000)⟩,
   ⟨41,5,true,(3819/20000)⟩,
   ⟨43,1,true,(792821/1000000)⟩,
   ⟨44,0,true,(792821/1000000)⟩,
   ⟨53,12,false,(180333/1000000)⟩,
   ⟨47,9,true,(505579/1000000)⟩,
   ⟨15,7,true,(286771/1000000)⟩,
   ⟨21,10,true,(184687/200000)⟩,
   ⟨21,11,false,(53859/125000)⟩,
   ⟨22,2,true,(88563/125000)⟩,
   ⟨24,3,true,(396533/500000)⟩,
   ⟨37,13,true,(923473/1000000)⟩,
   ⟨30,6,true,(465503/1000000)⟩,
   ⟨27,8,true,(509551/1000000)⟩,
   ⟨29,6,false,(145467/200000)⟩,
   ⟨42,4,true,(22637/200000)⟩,
   ⟨28,4,false,(502249/1000000)⟩,
   ⟨41,5,true,(191017/1000000)⟩,
   ⟨43,1,true,(396533/500000)⟩,
   ⟨44,0,true,(396533/500000)⟩,
   ⟨53,12,false,(90097/500000)⟩,
   ⟨47,9,true,(126431/250000)⟩,
   ⟨15,7,true,(143421/500000)⟩,
   ⟨21,10,true,(18473/20000)⟩,
   ⟨21,11,false,(430341/1000000)⟩,
   ⟨22,2,true,(11072/15625)⟩,
   ⟨24,3,true,(396551/500000)⟩,
   ⟨37,13,true,(115461/125000)⟩,
   ⟨30,6,true,(58209/125000)⟩,
   ⟨27,8,true,(254827/500000)⟩,
   ⟨41,5,true,(95519/500000)⟩,
   ⟨43,1,true,(396551/500000)⟩,
   ⟨44,0,true,(396551/500000)⟩,
   ⟨53,12,false,(90077/500000)⟩,
   ⟨47,9,true,(505749/1000000)⟩,
   ⟨15,7,true,(286881/1000000)⟩,
   ⟨21,10,true,(461841/500000)⟩,
   ⟨21,11,false,(430263/1000000)⟩,
   ⟨22,2,true,(708623/1000000)⟩,
   ⟨24,3,true,(793123/1000000)⟩,
   ⟨37,13,true,(23093/25000)⟩,
   ⟨30,6,true,(465697/1000000)⟩,
   ⟨27,8,true,(509669/1000000)⟩,
   ⟨29,6,false,(363661/500000)⟩,
   ⟨28,4,false,(502239/1000000)⟩,
   ⟨43,1,true,(793123/1000000)⟩,
   ⟨44,0,true,(793123/1000000)⟩,
   ⟨53,12,false,(90071/500000)⟩,
   ⟨47,9,true,(505761/1000000)⟩,
   ⟨21,10,true,(9237/10000)⟩,
   ⟨21,11,false,(430217/1000000)⟩,
   ⟨37,13,true,(923739/1000000)⟩,
   ⟨30,6,true,(465711/1000000)⟩]

theorem midRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : midRootppppmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpm) : boxRootppppmmpm.Holds x := by
  have hb := midRootppppmmpm_sound S hp
  have hf := factorsRootppppmmpm_sound S hp
  have b0 : Box.Holds [((24501/31250),(10997/12500)),((24501/31250),(879439/1000000)),((64283/100000),(879759/1000000)),((24501/31250),(10993/12500)),((10571/100000),(1601/3125)),((165171/1000000),(599997/1000000)),((326607/1000000),(92477/125000)),((37733/200000),(647483/1000000)),((117071/250000),(19661/25000)),((13973/31250),(19669/25000)),((419617/500000),1),((105749/1000000),(541743/1000000)),((10571/100000),(1159/6250)),((110707/125000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((24501/31250),(10997/12500)),((24501/31250),(879439/1000000)),((704727/1000000),(879759/1000000)),((98677/125000),(10993/12500)),((111513/1000000),(252059/500000)),((11819/62500),(599997/1000000)),((459471/1000000),(364067/500000)),((140009/500000),(287631/500000)),((505921/1000000),(19661/25000)),((249833/500000),(19669/25000)),((457851/500000),1),((105749/1000000),(22457/50000)),((10571/100000),(1159/6250)),((45787/50000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((792373/1000000),(10997/12500)),((792373/1000000),(879439/1000000)),((708313/1000000),(879759/1000000)),((792821/1000000),(10993/12500)),((113149/1000000),(502289/1000000)),((3819/20000),(599997/1000000)),((93039/200000),(727391/1000000)),((143151/500000),(287631/500000)),((127341/250000),(19661/25000)),((252637/500000),(19669/25000)),((5769/6250),1),((105749/1000000),(431841/1000000)),((10571/100000),(180819/1000000)),((923079/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((396551/500000),(10997/12500)),((396551/500000),(879439/1000000)),((11072/15625),(879759/1000000)),((396551/500000),(10993/12500)),((22637/200000),(502249/1000000)),((95519/500000),(599997/1000000)),((58209/125000),(145467/200000)),((143421/500000),(287631/500000)),((254827/500000),(19661/25000)),((126431/250000),(19669/25000)),((18473/20000),1),((105749/1000000),(430341/1000000)),((10571/100000),(90077/500000)),((115461/125000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmmpm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((793123/1000000),(10997/12500)),((793123/1000000),(879439/1000000)),((708623/1000000),(879759/1000000)),((793123/1000000),(10993/12500)),((22637/200000),(502239/1000000)),((95519/500000),(599997/1000000)),((465711/1000000),(363661/500000)),((286881/1000000),(287631/500000)),((509669/1000000),(19661/25000)),((505761/1000000),(19669/25000)),((9237/10000),1),((105749/1000000),(430217/1000000)),((10571/100000),(90071/500000)),((923739/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppppmmpm.drop 128).take 19) (by decide +kernel)
  exact b4

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
