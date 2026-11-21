module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmp

/-! Exact signed and affine deductions for rootpppmmmpm. -/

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

def pathRootpppmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false]

def inputRootpppmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : inputRootpppmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpm) (by decide +kernel) hp))) (boxRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpm : List SignStep := [
   .box (0,5,9) true (62351921391/1000000000000),
   .box (0,6,9) true (-90981661323/500000000000),
   .box (0,7,9) true (4488600767/62500000000),
   .box (1,4,5) false (-107287881/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨9,0,3,6,7⟩ (Bracket.fact (9,3,7) false),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (67025163747/100000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,7) false),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true)]

def tableRootpppmmmpm : List SFact := conclusions (initial ++ pathRootpppmmmpm) traceRootpppmmmpm

theorem signsRootpppmmmpm_checked :
    replaySigns inputRootpppmmmpm (initial ++ pathRootpppmmmpm) traceRootpppmmmpm = some tableRootpppmmmpm := by decide +kernel

theorem signsRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : AllHold (SFact.Holds V) tableRootpppmmmpm :=
  S.stage_signs hp (inputRootpppmmmpm_sound S hp) signsRootpppmmmpm_checked

def seedsRootpppmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 1,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(105929/1000000)⟩ 2,(105929/1000000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,5) false [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(36639/125000)⟩ 4,(36639/125000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(153041/500000)⟩ 6,(153041/500000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,6) true .box,(79838110737/125000000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,6) true .box,(43123792817/62500000000)),
   (.cap (1,3,5) false .box,(774010865947/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,5) true .box,(728096280291/1000000000000)),
   (.cap (2,3,8) false .box,(11252789583/25000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨269,false,(39763/62500)⟩ 7,(39763/62500)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootpppmmmpm : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 123,
   recordAt recordsRootpppmmmp 52,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootpppmmmp 72,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootpppmmmp 75,
   recordAt recordsRootpppmmmp 73]

theorem seedsRootpppmmmpm_checked :
    (seedsRootpppmmmpm.all (fun (b,v) => b.check inputRootpppmmmpm tableRootpppmmmpm ancestorsRootpppmmmpm v)) = true := by decide +kernel

theorem ancestorsRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : RecordsHold A ancestorsRootpppmmmpm := by
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 72
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 75
  · exact S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpm) (by decide +kernel) hp)) 73

def stepsRootpppmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [11,20,13,16,53],⟨137,true,(107819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [24,33,25,30,59],⟨256,true,(108863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,15,37,11,57],⟨136,true,(124281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,9⟩)) [26,17,27,62,52],⟨379,true,(123173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,39,57],⟨369,true,(6387/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [27,3,17,6,51],⟨129,true,(114087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 2 3 7 9)) [26,3,65,0,34,1,59],⟨17,true,(63871/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [5,17,34,1,6,62,52],⟨79,true,(139897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 2 3 7 9)) [26,21,34,64,27,20,53],⟨379,true,(73949/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,34,17,5,3,26,51],⟨127,true,(113051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [64,34,40,67,20,27,60],⟨137,true,(34073/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,20,17,31,67,40,52],⟨679,true,(9813/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [11,46,17,32,67,41,59],⟨168,true,(100773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [25,52,64],⟨126,false,(662479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [31,71,20],⟨126,true,(299051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [25,63,37],⟨235,true,(294863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [59,34,70],⟨237,false,(307893/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [34,31,73],⟨269,true,(28413/100000)⟩⟩,
   ⟨.support (.quad (2,3,4,9) [6,7] true (.standard 1)) [27,56],⟨249,true,(46613/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [11],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [47,12,4,2,7,14,23],⟨345,true,(133027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,69,22,34],⟨579,true,(98637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [48,20,10,68,47,50],⟨27,false,(65543/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [48,20,10,68,7,14,35],⟨347,true,(28199/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,4,9,false⟩) [48,20,10,68,8,18,43],⟨479,true,(26039/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,0,2,true⟩) [84,28,9,4,84],⟨25,false,(46943/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [84,28,9,4,3,67,22],⟨159,true,(11999/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [84,28,9,4,49,78],⟨235,false,(160377/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,4,9,false⟩) [84,28,9,4,8,80,86],⟨459,true,(127087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [75,31,20,71,17,27,66],⟨379,true,(202039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [55,41,74,64,12,77,29],⟨256,true,(119281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [89,37,92,25,49,87],⟨26,false,(308711/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [89,37,92,25,52,12],⟨126,false,(611199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [89,37,92,25,67,17,88],⟨169,true,(25779/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [89,37,92,25,59,30],⟨269,false,(118079/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [89,37,92,25,80,36,90],⟨469,true,(111489/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,91,34,26,0,1,3],⟨17,true,(18411/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,91,34,26,59],⟨237,false,(112329/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,91,34,26,58,61],⟨378,false,(582621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [96,73,34,31,12,19,88],⟨157,true,(12277/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [100,45,41,40,77,28,29],⟨256,true,(62611/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,98,10],⟨16,true,(37011/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,72,101],⟨135,true,(176031/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [101,20,44],⟨156,true,(30877/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,102,37],⟨235,true,(155611/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [91,38,83],⟨359,true,(98419/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,104,37,11,89],⟨136,true,(4739/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,107,89],⟨369,true,(157681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,95,34,103,6,20,94],⟨79,true,(6417/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [108,34,40,67,20,27,96],⟨137,true,(151179/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,110,22,34],⟨579,true,(6319/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [48,20,10,98,47,93],⟨27,false,(320073/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,0,2,true⟩) [113,28,9,4,113],⟨25,false,(227073/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [113,28,9,4,3,67,22],⟨159,true,(96063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [113,28,9,4,49,99],⟨235,false,(630487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [94,31,20,71,47,93],⟨27,false,(125413/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [94,31,20,71,17,27,109],⟨379,true,(214443/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [94,31,20,71,18,80,97],⟨479,true,(110639/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [116,37,102,25,49,114],⟨26,false,(153109/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [116,37,102,25,52,12],⟨126,false,(75813/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [116,37,102,25,67,17,115],⟨169,true,(20703/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [116,37,102,25,59,30],⟨269,false,(29287/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,118,34,26,0,1,3],⟨17,true,(186803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,118,34,26,59],⟨237,false,(549241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,118,34,26,58,61],⟨378,false,(115723/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [123,73,34,31,12,105,115],⟨157,true,(1996/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [126,45,41,40,106,28,29],⟨256,true,(64037/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,124,10],⟨16,true,(372803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [117,28,9],⟨25,false,(88213/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,111,127],⟨135,true,(371923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [127,20,44],⟨156,true,(19609/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,128,37],⟨235,true,(157037/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [118,38,112],⟨359,true,(408547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,131,37,11,116],⟨136,true,(39307/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,134,116],⟨369,true,(162631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,122,34,129,6,20,121],⟨79,true,(162263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [135,34,40,67,20,27,123],⟨137,true,(76633/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,137,22,34],⟨579,true,(4053/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [117,28,9,4,3,67,22],⟨159,true,(96127/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [117,28,9,4,49,125],⟨235,false,(31283/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,4,9,false⟩) [117,28,9,4,8,80,119],⟨459,true,(26537/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [121,31,20,71,47,120],⟨27,false,(625001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [121,31,20,71,17,27,136],⟨379,true,(43219/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [141,37,128,25,49,130],⟨26,false,(19039/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [141,37,128,25,52,12],⟨126,false,(151099/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [141,37,128,25,67,17,140],⟨169,true,(25931/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [141,37,128,25,59,30],⟨269,false,(11673/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [141,37,128,25,80,36,142],⟨469,true,(112789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,144,34,26,0,1,3],⟨17,true,(93581/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,144,34,26,59],⟨237,false,(547589/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,144,34,26,58,61],⟨378,false,(289041/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [148,73,34,31,12,132,140],⟨157,true,(4021/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [152,45,41,40,133,28,29],⟨256,true,(25713/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,150,10],⟨16,true,(186581/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [143,28,9],⟨25,false,(439001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,138,153],⟨135,true,(187469/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [153,20,44],⟨156,true,(19667/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,154,37],⟨235,true,(62913/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [144,38,139],⟨359,true,(20521/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,157,37,11,141],⟨136,true,(15889/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,160,141],⟨369,true,(41041/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,147,34,155,6,20,146],⟨79,true,(162981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [161,34,40,67,20,27,148],⟨137,true,(963/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,163,22,34],⟨579,true,(101411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [143,28,9,4,3,67,22],⟨159,true,(96137/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [143,28,9,4,49,151],⟨235,false,(24997/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [146,31,20,71,47,145],⟨27,false,(311943/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [146,31,20,71,17,27,162],⟨379,true,(54179/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [146,31,20,71,18,80,149],⟨479,true,(111081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [167,37,154,25,49,156],⟨26,false,(608747/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [167,37,154,25,52,12],⟨126,false,(75509/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [167,37,154,25,67,17,166],⟨169,true,(103759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [167,37,154,25,59,30],⟨269,false,(583329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,169,34,26,0,1,3],⟨17,true,(187297/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,169,34,26,59],⟨237,false,(68371/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,169,34,26,58,61],⟨378,false,(577881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [174,73,34,31,12,158,166],⟨157,true,(128841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [177,45,41,40,159,28,29],⟨256,true,(128657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,175,10],⟨16,true,(373297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [168,28,9],⟨25,false,(218943/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,164,178],⟨135,true,(375921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [178,20,44],⟨156,true,(314841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,179,37],⟨235,true,(314657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [169,38,165],⟨359,true,(411127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,182,37,11,167],⟨136,true,(159223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,185,167],⟨369,true,(82231/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,173,34,180,6,20,172],⟨79,true,(32621/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [186,34,40,67,20,27,174],⟨137,true,(154217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,188,22,34],⟨579,true,(50713/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [168,28,9,4,3,67,22],⟨159,true,(96143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [168,28,9,4,49,176],⟨235,false,(312283/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,4,9,false⟩) [168,28,9,4,8,80,170],⟨459,true,(133107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [172,31,20,71,47,171],⟨27,false,(19491/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [172,31,20,71,17,27,187],⟨379,true,(27103/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [192,37,179,25,49,181],⟨26,false,(304243/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [192,37,179,25,52,12],⟨126,false,(301957/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [192,37,179,25,67,17,191],⟨169,true,(10377/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [192,37,179,25,59,30],⟨269,false,(145793/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [192,37,179,25,80,36,193],⟨469,true,(112887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,195,34,26,0,1,3],⟨17,true,(4683/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,195,34,26,59],⟨237,false,(27343/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,195,34,26,58,61],⟨378,false,(288923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [199,73,34,31,12,183,191],⟨157,true,(64439/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [203,45,41,40,184,28,29],⟨256,true,(64337/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,201,10],⟨16,true,(9333/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [48,20,201],⟨67,false,(236947/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [194,28,9],⟨25,false,(27357/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,189,204],⟨135,true,(75219/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [204,20,44],⟨156,true,(157439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,205,37],⟨235,true,(157337/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [195,38,190],⟨359,true,(329/800)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,209,37,11,192],⟨136,true,(7967/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,212,192],⟨369,true,(6583/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,198,34,206,6,20,197],⟨79,true,(163157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [213,34,40,67,20,27,199],⟨137,true,(77139/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [5,207],⟨26,true,(37439/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,215,22,34],⟨579,true,(101433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [194,28,9,4,3,67,22],⟨159,true,(6009/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [194,28,9,4,49,202],⟨235,false,(624509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [197,31,20,71,47,196],⟨27,false,(77953/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [197,31,20,71,48,217],⟨67,false,(23691/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [197,31,20,71,17,27,214],⟨379,true,(21687/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [197,31,20,71,18,80,200],⟨479,true,(111113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [220,37,205,25,49,208],⟨26,false,(121689/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [220,37,205,25,52,12],⟨126,false,(603889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [220,37,205,25,67,17,219],⟨169,true,(25943/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [220,37,205,25,59,30],⟨269,false,(583147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [59,223,34,26,0,1,3],⟨17,true,(18733/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,223,34,26,59],⟨237,false,(273407/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,223,34,26,58,61],⟨378,false,(577831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [228,73,34,31,12,210,219],⟨157,true,(64443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [231,45,41,40,211,28,29],⟨256,true,(128677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [20,229,10],⟨16,true,(37333/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [221,28,9],⟨25,false,(54703/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [38,216,232],⟨135,true,(94041/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [232,20,44],⟨156,true,(157443/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,233,37],⟨235,true,(314677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [223,38,218],⟨359,true,(411303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,236,37,11,220],⟨136,true,(31873/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,239,220],⟨369,true,(82299/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,227,34,234,6,20,226],⟨79,true,(81583/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [240,34,40,67,20,27,228],⟨137,true,(9643/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [38,243,232],⟨135,true,(188087/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [5,222],⟨26,true,(9361/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,12,4,2,242,22,34],⟨579,true,(50717/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [221,28,9,4,49,230],⟨235,false,(624481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,4,9,false⟩) [221,28,9,4,8,80,224],⟨459,true,(133139/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [226,31,20,71,47,225],⟨27,false,(62361/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [226,31,20,71,48,245],⟨67,false,(236903/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [226,31,20,71,17,27,241],⟨379,true,(216879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [247,37,233,25,49,235],⟨26,false,(24337/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [247,37,233,25,52,12],⟨126,false,(150969/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [247,37,233,25,11,244],⟨136,true,(79687/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [247,37,233,25,59,30],⟨269,false,(116627/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [247,37,233,25,80,36,248],⟨469,true,(56447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,251,34,26,59],⟨237,false,(109361/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [59,251,34,26,58,61],⟨378,false,(144457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [255,73,34,31,12,237,219],⟨157,true,(16111/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [258,45,41,40,238,28,29],⟨256,true,(64339/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [249,28,9],⟨25,false,(43761/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [259,20,44],⟨156,true,(39361/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,260,37],⟨235,true,(157339/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [251,38,246],⟨359,true,(411313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,264,247],⟨369,true,(164607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [254,34,40,67,20,27,255],⟨137,true,(154293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [38,266,259],⟨135,true,(376181/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [5,250],⟨26,true,(7489/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [249,28,9,4,49,257],⟨235,false,(156119/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [253,31,20,71,47,252],⟨27,false,(623603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [253,31,20,71,48,268],⟨67,false,(473799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [253,31,20,71,17,27,265],⟨379,true,(108441/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [253,31,20,71,18,80,256],⟨479,true,(27779/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [269,37,260,25,49,261],⟨26,false,(608421/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [269,37,260,25,52,12],⟨126,false,(301937/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [269,37,260,25,11,267],⟨136,true,(9961/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [269,37,260,25,59,30],⟨269,false,(145783/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,272,34,26,59],⟨237,false,(273401/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [272,38,246],⟨359,true,(102829/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,279,269],⟨369,true,(164609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [276,34,40,67,20,27,277],⟨137,true,(77147/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [38,281,259],⟨135,true,(188091/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [5,271],⟨26,true,(74891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [270,28,9,4,49,278],⟨235,false,(312237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [275,31,20,71,47,274],⟨27,false,(623601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [275,31,20,71,17,27,280],⟨379,true,(216883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [284,37,260,25,52,12],⟨126,false,(603873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [284,37,260,25,11,282],⟨136,true,(159377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [59,286,34,26,59],⟨237,false,(546801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [285,28,9],⟨25,false,(437601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [286,38,246],⟨359,true,(411317/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [285,28,9,4,47,71],⟨125,false,(131517/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [285,28,9,4,49,289],⟨235,false,(624473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [293,37,260,25,49,290],⟨26,false,(608419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [293,37,260,25,292,54],⟨156,false,(77727/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [293,37,260,25,59,30],⟨269,false,(583131/1000000)⟩⟩]

def recordsRootpppmmmpm : Array Endpoint := recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 235

theorem recordsRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : RecordsHold A recordsRootpppmmmpm := by
  have hsigns := signsRootpppmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpm_sound S hp) (ancestorsRootpppmmmpm_sound S hp) seedsRootpppmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmmpm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpppmmmpm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpppmmmpm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 168) :=
    S.run_area hsigns h5 (ss := (stepsRootpppmmmpm.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 192) :=
    S.run_area hsigns h6 (ss := (stepsRootpppmmmpm.drop 168).take 24) (by decide +kernel)
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 216) :=
    S.run_area hsigns h7 (ss := (stepsRootpppmmmpm.drop 192).take 24) (by decide +kernel)
  have h9 : RecordsHold A (recordsThrough seedsRootpppmmmpm stepsRootpppmmmpm 235) :=
    S.run_area hsigns h8 (ss := (stepsRootpppmmmpm.drop 216).take 19) (by decide +kernel)
  exact h9

def factorsRootpppmmmpm : List PhysicalFactor := [
   ⟨.endpoint (2,3,5) true 263,[((-157339/500000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,7,9) true 34,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 79,[((-28413/100000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 42,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,9) false 291,[((-411317/1000000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) true 37,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (4,7,9) false 273,[((-27779/250000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 11,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,7) false 281,[((-77147/500000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,5) false 282,[((-188091/500000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 288,[((-159377/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,5,6) true 262,[((-39361/125000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 20,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,5,7) true 9,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) true 246,[((-50717/500000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpppmmmpm : List Polynomial := factorsRootpppmmmpm.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : ∀ p ∈ polynomialsRootpppmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpm_sound S hp) (signsRootpppmmmpm_sound S hp) (recordsRootpppmmmpm_sound S hp)
  decide +kernel

def midRootpppmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootpppmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootpppmmmpm : List Cut := [
   ⟨7,2,true,(87171/200000)⟩,
   ⟨6,9,false,(85639/100000)⟩,
   ⟨2,6,true,(475453/1000000)⟩,
   ⟨13,4,true,(135027/1000000)⟩,
   ⟨12,9,false,(366477/500000)⟩,
   ⟨4,5,false,(543913/1000000)⟩,
   ⟨0,4,false,(59629/100000)⟩,
   ⟨9,5,false,(251789/500000)⟩,
   ⟨11,5,false,(12207/25000)⟩,
   ⟨14,8,true,(227893/1000000)⟩,
   ⟨10,7,false,(720383/1000000)⟩,
   ⟨8,9,false,(362733/500000)⟩,
   ⟨3,11,false,(518411/1000000)⟩,
   ⟨2,6,true,(119323/250000)⟩,
   ⟨1,8,true,(258243/1000000)⟩,
   ⟨5,7,false,(141531/200000)⟩,
   ⟨13,4,true,(41459/250000)⟩,
   ⟨12,9,false,(719437/1000000)⟩,
   ⟨0,4,false,(294333/500000)⟩,
   ⟨11,5,false,(119791/250000)⟩,
   ⟨3,11,false,(251813/500000)⟩,
   ⟨2,6,true,(481273/1000000)⟩,
   ⟨1,8,true,(521/2000)⟩,
   ⟨5,7,false,(699739/1000000)⟩,
   ⟨13,4,true,(83779/500000)⟩,
   ⟨12,9,false,(358289/500000)⟩,
   ⟨0,4,false,(587417/1000000)⟩,
   ⟨11,5,false,(477271/1000000)⟩,
   ⟨3,11,false,(251239/500000)⟩,
   ⟨2,6,true,(483749/1000000)⟩,
   ⟨1,8,true,(26157/100000)⟩,
   ⟨5,7,false,(349521/500000)⟩,
   ⟨13,4,true,(2631/15625)⟩,
   ⟨12,9,false,(716141/1000000)⟩,
   ⟨0,4,false,(587157/1000000)⟩,
   ⟨11,5,false,(476961/1000000)⟩,
   ⟨3,11,false,(501931/1000000)⟩,
   ⟨2,6,true,(483967/1000000)⟩,
   ⟨1,8,true,(261733/1000000)⟩,
   ⟨5,7,false,(698809/1000000)⟩,
   ⟨13,4,true,(168511/1000000)⟩,
   ⟨12,9,false,(143207/200000)⟩,
   ⟨0,4,false,(117423/200000)⟩,
   ⟨11,5,false,(59611/125000)⟩,
   ⟨3,11,false,(501847/1000000)⟩,
   ⟨2,6,true,(484039/1000000)⟩,
   ⟨1,8,true,(261773/1000000)⟩,
   ⟨5,7,false,(698769/1000000)⟩,
   ⟨13,4,true,(84271/500000)⟩,
   ⟨12,9,false,(143203/200000)⟩,
   ⟨0,4,false,(117421/200000)⟩,
   ⟨11,5,false,(238437/500000)⟩,
   ⟨3,11,false,(501827/1000000)⟩,
   ⟨2,6,true,(121013/250000)⟩]

theorem midRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : midRootpppmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpm) : boxRootpppmmmpm.Holds x := by
  have hb := midRootpppmmmpm_sound S hp
  have hf := factorsRootpppmmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((83779/500000),(587417/1000000)),((105749/1000000),(477271/1000000)),((483749/1000000),(171459/200000)),((37733/200000),(349521/500000)),((26157/100000),(31977/50000)),((317247/1000000),(358289/500000)),((356243/500000),1),((105749/1000000),(251239/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmpm.drop 32).take 22) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
