module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmp

/-! Exact signed and affine deductions for rootpppmmmpp. -/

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

def pathRootpppmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) true]

def inputRootpppmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : inputRootpppmmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp))) (boxRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpp : List SignStep := [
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
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,4,7,9⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (67025163747/100000000000) .box,
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true)]

def tableRootpppmmmpp : List SFact := conclusions (initial ++ pathRootpppmmmpp) traceRootpppmmmpp

theorem signsRootpppmmmpp_checked :
    replaySigns inputRootpppmmmpp (initial ++ pathRootpppmmmpp) traceRootpppmmmpp = some tableRootpppmmmpp := by decide +kernel

theorem signsRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : AllHold (SFact.Holds V) tableRootpppmmmpp :=
  S.stage_signs hp (inputRootpppmmmpp_sound S hp) signsRootpppmmmpp_checked

def seedsRootpppmmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (0,8,9) true,(55361507997/125000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 4,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(36639/125000)⟩ 5,(36639/125000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 6,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.ancestor ⟨359,true,(153041/500000)⟩ 7,(153041/500000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.ancestor ⟨379,true,(60041/500000)⟩ 8,(60041/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,6,9) true .box,(16747024457/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,9) true .box,(56842779157/100000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(517194121687/1000000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,8,9) true .box,(297287191783/500000000000)),
   (.cap (2,3,5) true .box,(728096280291/1000000000000)),
   (.cap (2,3,8) false .box,(11252789583/25000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨245,false,(693439/1000000)⟩ 9,(693439/1000000)),
   (.ancestor ⟨269,false,(39763/62500)⟩ 10,(39763/62500)),
   (.cap (3,4,5) true .box,(88838404103/125000000000)),
   (.cap (3,5,9) false .box,(796311736127/1000000000000)),
   (.cap (3,7,8) true .box,(60832774143/100000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000))]

def ancestorsRootpppmmmpp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨235,true,(36639/125000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨359,true,(153041/500000)⟩,
   ⟨379,true,(60041/500000)⟩,
   ⟨245,false,(693439/1000000)⟩,
   ⟨269,false,(39763/62500)⟩]

theorem seedsRootpppmmmpp_checked :
    (seedsRootpppmmmpp.all (fun (b,v) => b.check inputRootpppmmmpp tableRootpppmmmpp ancestorsRootpppmmmpp v)) = true := by decide +kernel

private theorem ancestorRootpppmmmppValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue4 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue5 :
    recordAt recordsRootpppmmmp 72 = (⟨235,true,(36639/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue6 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue7 :
    recordAt recordsRootpppmmmp 75 = (⟨359,true,(153041/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue8 :
    recordAt recordsRootpppmmmp 74 = (⟨379,true,(60041/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue9 :
    recordAt recordsRootpppmmmp 30 = (⟨245,false,(693439/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmppValue10 :
    recordAt recordsRootpppmmmp 73 = (⟨269,false,(39763/62500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : RecordsHold A ancestorsRootpppmmmpp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 141)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 137)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 131)
  · change (⟨235,true,(36639/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue5 ▸ (S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 72)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 132)
  · change (⟨359,true,(153041/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue7 ▸ (S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 75)
  · change (⟨379,true,(60041/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue8 ▸ (S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 74)
  · change (⟨245,false,(693439/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue9 ▸ (S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 30)
  · change (⟨269,false,(39763/62500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmppValue10 ▸ (S.area_record (recordsRootpppmmmp_sound S (scope_sound (earlier := pathRootpppmmmp) (later := pathRootpppmmmpp) (by decide +kernel) hp)) 73)

def stepsRootpppmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [29,38,30,36,69],⟨256,true,(108863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [33,41,30,43,67],⟨369,true,(6387/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,6⟩)) [38,5,26,11,60],⟨129,true,(9743/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,7⟩)) [39,13,47,11,69],⟨79,true,(115507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [33,51,39,78,71],⟨379,true,(3003/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [1,38,20,9,5,30,59],⟨126,true,(4351/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 8 9)) [4,51,16,24,5,50,66],⟨67,true,(18377/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [30,77,41],⟨235,true,(294863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [69,39,81],⟨237,false,(160891/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [81,42,49],⟨359,true,(7653/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [53,18,8,3,83,24,37],⟨567,true,(24873/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,18,8,3,80,27,39],⟨579,true,(19141/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [57,34,15,8,55,85],⟨235,false,(662893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,9,false⟩) [61,30,19,82,62,64],⟨169,false,(124551/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [63,45,25,19,18,84,35],⟨256,true,(58627/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [90,51,27,24,18,91,36],⟨257,true,(6451/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [89,41,91,30,55,56],⟨26,false,(630633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [89,41,91,30,69,36],⟨269,false,(299493/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [89,41,91,30,33,86],⟨369,true,(14031/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [69,95,38,30,61,20],⟨136,false,(484691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,9,false⟩) [69,95,38,30,62,64],⟨169,false,(98007/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [94,51,39,37,93,58],⟨27,false,(140853/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [94,51,39,37,33,95],⟨379,true,(2024/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [74,50,45,44,84,92,35],⟨256,true,(62711/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [75,52,95,45,6,10,11],⟨26,true,(137357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [98,92,15],⟨25,false,(508049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,100,41],⟨235,true,(155711/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [99,42,88],⟨359,true,(318241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,103,79,61],⟨259,true,(25709/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [33,41,30,104,89],⟨369,true,(142011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,7⟩)) [39,13,99,11,69],⟨79,true,(29911/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [33,51,39,106,94],⟨379,true,(129801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [69,39,108],⟨237,false,(633883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [108,42,88],⟨359,true,(159253/500000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,96],⟨139,true,(146811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,18,8,3,107,27,39],⟨579,true,(48101/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [98,92,15,8,55,109],⟨235,false,(81633/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,100,105],⟨257,true,(52949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [113,41,100,30,55,102],⟨26,false,(625687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [113,41,100,30,69,105],⟨269,false,(118877/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [113,41,100,30,33,110],⟨369,true,(72093/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [69,117,38,30,61,111],⟨136,false,(240901/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [69,108,39,31,68,75],⟨378,false,(151487/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [116,51,39,37,115,58],⟨27,false,(87767/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [116,51,39,37,33,117],⟨379,true,(65573/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [119,50,45,44,103,114,35],⟨256,true,(64251/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [120,114,15],⟨25,false,(251619/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,122,41],⟨235,true,(157251/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [121,42,112],⟨359,true,(80087/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,124,79,61],⟨259,true,(129091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [33,41,30,125,113],⟨369,true,(2257/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,7⟩)) [39,13,121,11,69],⟨79,true,(30087/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [33,51,39,127,116],⟨379,true,(131187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [69,39,129],⟨237,false,(632497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [129,42,112],⟨359,true,(320389/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,118],⟨139,true,(147599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,18,8,3,128,27,39],⟨579,true,(96287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [120,114,15,8,5,79,27],⟨159,true,(101329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [120,114,15,8,55,130],⟨235,false,(130503/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,122,126],⟨257,true,(106587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [135,41,122,30,55,123],⟨26,false,(624877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [135,41,122,30,69,126],⟨269,false,(594087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [135,41,122,30,33,131],⟨369,true,(2259/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [69,139,38,30,61,132],⟨136,false,(481717/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [69,129,39,31,68,75],⟨378,false,(605501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [138,51,39,37,137,58],⟨27,false,(4387/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [138,51,39,37,33,139],⟨379,true,(16409/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [141,50,45,44,124,136,35],⟨256,true,(129107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [142,136,15],⟨25,false,(502333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,144,41],⟨235,true,(315107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [143,42,133],⟨359,true,(320559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,146,79,61],⟨259,true,(64599/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [33,41,30,147,135],⟨369,true,(723/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,7⟩)) [39,13,143,11,69],⟨79,true,(120403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [33,51,39,149,138],⟨379,true,(32819/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [6,134,33,3,13,18,58],⟨135,true,(76451/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [69,39,151],⟨237,false,(79051/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [151,42,133],⟨359,true,(320563/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,140],⟨139,true,(73811/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,18,8,3,150,27,39],⟨579,true,(96293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [142,136,15,8,5,79,27],⟨159,true,(25333/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [142,136,15,8,55,153],⟨235,false,(326233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,144,148],⟨257,true,(53361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [158,41,144,30,55,145],⟨26,false,(624737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [158,41,144,30,69,148],⟨269,false,(148513/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [158,41,144,30,33,154],⟨369,true,(144611/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [69,162,38,30,61,155],⟨136,false,(240857/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [69,151,39,31,18,152,157],⟨157,true,(12777/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [69,151,39,31,68,75],⟨378,false,(18921/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [161,51,39,37,160,58],⟨27,false,(10967/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [161,51,39,37,33,162],⟨379,true,(65643/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [165,50,45,44,152,164,23],⟨156,true,(113439/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [165,50,45,44,146,159,35],⟨256,true,(129223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [166,159,15],⟨25,false,(251083/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,169,41],⟨235,true,(315223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [69,39,167],⟨237,false,(316199/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [167,42,156],⟨359,true,(320579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,171,79,61],⟨259,true,(64609/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,7⟩)) [39,13,167,11,69],⟨79,true,(12041/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [175,83,51],⟨69,true,(180213/500000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,163],⟨139,true,(147623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [53,18,8,3,176,26,38],⟨569,true,(288787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,18,8,3,175,27,39],⟨579,true,(48147/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [166,159,15,8,55,172],⟨235,false,(652459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,169,174],⟨257,true,(26687/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [180,41,169,30,55,170],⟨26,false,(624711/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [180,41,169,30,69,174],⟨269,false,(297023/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [180,41,169,30,33,173],⟨369,true,(28923/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,1,true⟩) [69,184,38,30,0,1,5],⟨16,true,(66533/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [69,167,39,31,68,75],⟨378,false,(605469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [183,51,39,37,182,58],⟨27,false,(350941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,3,9,false⟩) [183,51,39,37,33,184],⟨379,true,(16411/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [186,50,45,44,171,181,35],⟨256,true,(25849/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [187,181,15],⟨25,false,(251067/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,189,41],⟨235,true,(63049/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [69,39,188],⟨237,false,(158099/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,191,79,61],⟨259,true,(64611/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 9)) [1,38,177,101,5,30,59],⟨126,true,(183511/1000000)⟩⟩,
   ⟨.support (.pentagon (5,6,3,4,9) true) [178,76],⟨456,true,(18693/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [187,181,15,8,55,192],⟨235,false,(326229/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,9,true⟩) [187,181,15,8,58,39],⟨259,false,(39629/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,189,193],⟨257,true,(1668/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [196,41,189,30,55,190],⟨26,false,(312353/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [196,41,189,30,69,193],⟨269,false,(118809/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,5,9,false⟩) [196,41,189,30,197,73],⟨569,false,(659681/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,false⟩) [69,188,39,31,68,75],⟨378,false,(151367/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [200,51,39,37,199,58],⟨27,false,(701881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [202,50,45,44,191,198,35],⟨256,true,(129249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,204,41],⟨235,true,(315249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [28,18,205,17,61],⟨245,true,(74209/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [33,18,205,79,61],⟨259,true,(129223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,4,true⟩) [203,198,15,8,2,17,22],⟨145,true,(3667/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [203,198,15,8,55,192],⟨235,false,(652457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [97,51,27,24,18,204,207],⟨257,true,(106753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,4,true⟩) [209,41,204,30,7,12,14],⟨46,true,(82899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,5,false⟩) [209,41,204,30,209],⟨256,false,(466457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [209,41,204,30,70,72],⟨456,false,(606943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [210,8,15],⟨27,true,(292753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [203,210,15],⟨25,false,(31383/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [209,41,204,30,55,215],⟨26,false,(124941/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,2,true⟩) [200,51,39,37,216,58],⟨27,false,(17547/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,9,true⟩) [217,210,15,8,58,39],⟨259,false,(634063/1000000)⟩⟩]

def recordsRootpppmmmpp : Array Endpoint := recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 142

theorem recordsRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : RecordsHold A recordsRootpppmmmpp := by
  have hsigns := signsRootpppmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpp_sound S hp) (ancestorsRootpppmmmpp_sound S hp) seedsRootpppmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmmpp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpppmmmpp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpp stepsRootpppmmmpp 142) :=
    S.run_area hsigns h4 (ss := (stepsRootpppmmmpp.drop 120).take 22) (by decide +kernel)
  exact h5

def factorsRootpppmmmpp : List PhysicalFactor := [
   ⟨.quadArea (1,0,2,6) false (.original (.scalar 53)) [5] 0 185 194 101,[((-25206520427/1000000000000),[]),((-462511/1000000),[0,1]),((9671190683/12500000000),[0,6]),((462511/1000000),[1,7])]⟩,
   ⟨.quadArea (1,0,6,4) false (.original (.scalar 54)) [7] 185 2 21 211,[((-23128821/500000000),[]),((1885534623/2500000000),[0,3]),((-136283/250000),[0,6]),((-136283/250000),[3,7]),((136283/250000),[6])]⟩,
   ⟨.quadArea (5,6,4,1) false (.original (.scalar 213)) [7] 195 168 208 21,[((-2120515227/200000000000),[]),((449/1000),[0,3]),((-606943/1000000),[0,4]),((157943/1000000),[0,6]),((-449/1000),[3,5]),((449/1000),[4]),((157943/1000000),[4,7]),((-157943/1000000),[5,6])]⟩,
   ⟨.quadArea (9,5,2,6) true (.original (.scalar 201)) [7] 207 178 38 204,[((-36060471/1000000000),[]),((-659681/1000000),[1,5]),((449/1000),[1,7]),((210681/1000000),[1,13]),((-449/1000),[4,7]),((-210681/1000000),[4,13]),((449/1000),[5,6]),((210681/1000000),[5,12])]⟩,
   ⟨.endpoint (2,5,9) false 218,[((634063/1000000),[]),(1,[1,5]),((-1),[1,13]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (2,5,6) false 212,[((466457/1000000),[]),(1,[1,5]),((-1),[1,7]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,3,9) true 64,[((517194121687/1000000000000),[]),(1,[0]),((-1),[0,12]),(1,[2,12]),((-1),[13])]⟩,
   ⟨.endpoint (0,2,6) true 216,[((124941/200000),[]),((-1),[1,7])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 32,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 33,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,5) true 205,[((-315249/1000000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 30,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,5) true 206,[((-74209/500000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,7,9) true 39,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,6) false 204,[((-129249/1000000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,9) true 38,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 40,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 46,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,9) false 188,[((-16411/125000),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) true 41,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 45,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 48,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,6) false 19,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,7,9) true 27,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 24,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 26,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 214,[((-292753/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 8,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,5) false 14,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,1,2) false 0,[((-279/1000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 185,[((-66533/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 15,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) true 179,[((-48147/500000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,7) true 87,[((-24873/250000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,9) true 178,[((-288787/1000000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,7,8) true 50,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 51,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 52,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.relation (.quad (0,2,4,9) [5] false) true,[((-449/1000),[]),(1,[1]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,8,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,6,9) [7] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (3,7,5,8) [6] false) true,[((-449/1000),[]),((-1),[2,8]),(1,[2,10]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (6,9,1,0) true (.original (.scalar 60)) [7] (.standard 0),[((-5959024457/20000000000),[0,6]),((16747024457/20000000000),[0,12]),((5959024457/20000000000),[6,13]),((-5959024457/20000000000),[7,12])]⟩,
   ⟨.quadSupport (2,6,7,0) true (.original (.scalar 216)) [5] (.opposite [5] [] (149/20)),[((-13629/200000),[1,7]),((13629/200000),[1,9]),((124941/200000),[6,9]),((-124941/200000),[7,8])]⟩,
   ⟨.quadSupport (4,1,5,6) false (.original (.scalar 65)) [7] (.standard 0),[((336696307/1562500000),[0,3]),((-336696307/1562500000),[0,6]),((2697/5000),[3,5]),((-1179508807/1562500000),[3,7]),((-2697/5000),[4]),((2697/5000),[4,7]),((-2697/5000),[5,6]),((1179508807/1562500000),[6])]⟩,
   ⟨.quadSupport (5,2,6,9) false (.original (.scalar 212)) [7] (.opposite [7] [7] 12),[((649543/1000000),[1,5]),((-649543/1000000),[1,13]),((279/250),[4,7]),((-466457/1000000),[4,13]),((-279/250),[5,6]),((466457/1000000),[5,12]),((279/250),[6,13]),((-279/250),[7,12])]⟩]

def polynomialsRootpppmmmpp : List Polynomial := factorsRootpppmmmpp.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : ∀ p ∈ polynomialsRootpppmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpp_sound S hp) (signsRootpppmmmpp_sound S hp) (recordsRootpppmmmpp_sound S hp)
  decide +kernel

def midRootpppmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootpppmmmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((67253/500000),(603327/1000000)),((105749/1000000),(599997/1000000)),((9407/20000),(171459/200000)),((37733/200000),(363089/500000)),((43563/200000),(31977/50000)),((166443/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootpppmmmpp : List Cut := [
   ⟨29,9,true,(166443/500000)⟩,
   ⟨12,4,false,(603327/1000000)⟩,
   ⟨37,8,true,(43549/200000)⟩,
   ⟨48,11,false,(119091/250000)⟩,
   ⟨36,4,true,(67253/500000)⟩,
   ⟨37,8,true,(43563/200000)⟩,
   ⟨21,7,false,(363089/500000)⟩,
   ⟨17,6,true,(9407/20000)⟩]

theorem midRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : midRootpppmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : boxRootpppmmmpp.Holds x := by
  have hb := midRootpppmmmpp_sound S hp
  have hf := factorsRootpppmmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((67253/500000),(603327/1000000)),((105749/1000000),(599997/1000000)),((9407/20000),(171459/200000)),((37733/200000),(363089/500000)),((43563/200000),(31977/50000)),((166443/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpp.drop 0).take 8) (by decide +kernel)
  exact b0

def combinationRootpppmmmpp : Combination := ⟨[.coordinate 1 false,.coordinate 13 false,.physical 44,.coordinate 0 true,.coordinate 4 true,.coordinate 2 false,.coordinate 6 false,.coordinate 7 false,.coordinate 9 false,.coordinate 12 false,.coordinate 5 true,.coordinate 6 true,.physical 45,.coordinate 7 true,.coordinate 10 false,.coordinate 8 true,.coordinate 11 true,.coordinate 0 false,.coordinate 8 false,.coordinate 12 true,.coordinate 1 true,.coordinate 10 true,.coordinate 11 false,.coordinate 3 true,.coordinate 9 true,.physical 43,.coordinate 3 false,.coordinate 4 false,.coordinate 5 false,.coordinate 13 true,.physical 30,.physical 33,.physical 34,.physical 10,.physical 11,.physical 18,.physical 6,.physical 31,.physical 24,.physical 7,.physical 22,.physical 28,.physical 35,.physical 13,.physical 29,.physical 19,.physical 23,.physical 26,.physical 15,.coordinate 2 true,.physical 21,.physical 41,.physical 42,.physical 32,.physical 36,.physical 27,.physical 14,.physical 4,.physical 12,.physical 16,.physical 5,.physical 39,.physical 37,.physical 25,.physical 40,.physical 38,.physical 20,.physical 0,.physical 46,.physical 1,.physical 53,.physical 47,.physical 54,.physical 2,.physical 55,.physical 49,.physical 50,.physical 3,.physical 56,.physical 51,.physical 52,.physical 8,.physical 9],
   [(2,[0,1]),
    (105,[1,2]),
    (105,[3,4,5]),
    (349,[3,4,6]),
    (337,[3,4,7]),
    (266,[3,4,8]),
    (1,[3,4,9]),
    (75,[2,3,10]),
    (268,[3,11,12]),
    (304,[3,13,14]),
    (33,[3,14,15]),
    (30,[3,16,17]),
    (24,[0,3,16]),
    (47,[3,16,18]),
    (11,[2,3,19]),
    (123,[3,6,17]),
    (159,[0,1,3]),
    (80,[0,2,3]),
    (33,[3,6,14]),
    (103,[3,8,14]),
    (431,[3,9,12]),
    (155,[10,17,20]),
    (6,[0,10,20]),
    (119,[7,10,20]),
    (517,[12,15,20]),
    (21,[12,20,21]),
    (345,[5,6,20]),
    (56,[6,8,20]),
    (139,[6,12,20]),
    (82,[7,12,20]),
    (76,[8,14,20]),
    (95,[8,12,20]),
    (27,[12,20,22]),
    (1,[1,4,23]),
    (56,[6,10,23]),
    (103,[7,10,23]),
    (101,[1,17,23]),
    (109,[1,6,23]),
    (209,[4,12,24]),
    (15,[4,16,17]),
    (142,[4,6,16]),
    (2,[4,8,16]),
    (39,[1,4,17]),
    (280,[1,4,6]),
    (326,[4,7,8]),
    (1,[4,8,25]),
    (8,[2,4,8]),
    (8,[1,1,4]),
    (148,[10,11,12]),
    (60,[10,13,14]),
    (6,[10,14,15]),
    (19,[0,10,16]),
    (65,[10,17,19]),
    (262,[6,10,19]),
    (8,[1,10,19]),
    (53,[0,1,10]),
    (15,[10,12,26]),
    (88,[6,10,14]),
    (2,[8,10,14]),
    (52,[1,10,14]),
    (6,[10,12,14]),
    (172,[9,10,12]),
    (153,[1,11,15]),
    (10,[1,11,21]),
    (59,[11,12,21]),
    (83,[2,11,16]),
    (72,[1,11,19]),
    (150,[1,5,11]),
    (82,[1,11,26]),
    (74,[11,12,18]),
    (72,[1,8,11]),
    (168,[8,13,19]),
    (53,[13,14,19]),
    (14,[12,15,16]),
    (1,[1,15,19]),
    (38,[12,15,27]),
    (122,[6,12,15]),
    (206,[1,7,15]),
    (18,[1,14,15]),
    (83,[17,19,24]),
    (27,[12,14,24]),
    (6,[12,21,27]),
    (60,[12,18,21]),
    (52,[16,19,28]),
    (18,[16,18,19]),
    (10,[9,16,19]),
    (56,[2,16,18]),
    (30,[2,2,16]),
    (14,[17,19,19]),
    (41,[5,17,19]),
    (196,[6,17,19]),
    (22,[1,17,19]),
    (5,[0,1,19]),
    (1,[1,5,19]),
    (139,[6,8,19]),
    (10,[1,14,19]),
    (37,[12,25,29]),
    (6,[6,8,17]),
    (37,[12,17,25]),
    (542,[0,6,28]),
    (5,[0,1,18]),
    (39,[0,1,8]),
    (42,[0,1,14]),
    (6,[0,1,12]),
    (193,[5,6,27]),
    (38,[5,6,25]),
    (11,[2,5,14]),
    (33,[6,26,28]),
    (238,[6,12,27]),
    (64,[8,12,27]),
    (1,[9,12,27]),
    (107,[1,12,27]),
    (6,[1,2,27]),
    (326,[6,8,28]),
    (18,[6,9,28]),
    (108,[2,6,28]),
    (52,[1,18,28]),
    (1,[2,18,28]),
    (22,[2,14,28]),
    (75,[2,2,28]),
    (153,[6,8,25]),
    (23,[1,6,14]),
    (123,[1,2,6]),
    (6,[7,12,18]),
    (110,[7,8,9]),
    (79,[7,8,25]),
    (106,[7,9,12]),
    (13,[12,18,22]),
    (58,[9,12,14]),
    (15,[4,30]),
    (19,[10,30]),
    (226,[11,30]),
    (89,[17,30]),
    (30,[0,30]),
    (146,[18,30]),
    (80,[12,31]),
    (65,[10,32]),
    (763,[13,32]),
    (43,[9,32]),
    (27,[7,33]),
    (471,[3,34]),
    (163,[4,34]),
    (219,[7,34]),
    (57,[14,34]),
    (38,[6,35]),
    (1,[1,36]),
    (118,[12,37]),
    (23,[13,38]),
    (80,[0,38]),
    (237,[5,38]),
    (163,[18,38]),
    (6,[14,38]),
    (201,[1,39]),
    (135,[4,40]),
    (60,[11,40]),
    (63,[17,40]),
    (6,[28,40]),
    (60,[18,40]),
    (420,[3,41]),
    (215,[20,41]),
    (714,[15,41]),
    (202,[1,42]),
    (248,[43]),
    (465,[15,43]),
    (296,[21,43]),
    (329,[29,43]),
    (154,[17,43]),
    (766,[27,43]),
    (157,[28,43]),
    (278,[8,43]),
    (27,[22,43]),
    (373,[9,43]),
    (66,[12,44]),
    (37,[2,45]),
    (1,[4,46]),
    (153,[6,46]),
    (79,[7,46]),
    (910,[6,47]),
    (230,[48]),
    (278,[48,49]),
    (256,[11,48]),
    (15,[21,48]),
    (5,[19,48]),
    (50,[29,48]),
    (169,[27,48]),
    (357,[7,48]),
    (288,[50]),
    (60,[11,50]),
    (209,[15,50]),
    (142,[21,50]),
    (64,[29,50]),
    (391,[0,50]),
    (272,[8,50]),
    (335,[9,50]),
    (132,[2,50]),
    (898,[51]),
    (243,[3,51]),
    (114,[49,51]),
    (60,[11,51]),
    (33,[21,51]),
    (4,[19,51]),
    (50,[29,51]),
    (341,[27,51]),
    (52,[28,51]),
    (5,[2,51]),
    (52,[10,52]),
    (10,[19,52]),
    (89,[6,53]),
    (103,[7,53]),
    (103,[54]),
    (165,[49,54]),
    (2,[16,54]),
    (1,[0,54]),
    (209,[6,54]),
    (54,[7,54]),
    (6,[14,54]),
    (96,[2,54]),
    (307,[55]),
    (81,[49,55]),
    (93,[21,55]),
    (83,[29,55]),
    (29,[17,55]),
    (354,[0,55]),
    (125,[27,55]),
    (714,[9,55]),
    (15,[12,56]),
    (26,[1,57]),
    (15,[13,58]),
    (6,[19,59]),
    (2,[1,60]),
    (60,[6,61]),
    (165,[12,62]),
    (15,[4,63]),
    (24,[64]),
    (39,[3,64]),
    (127,[20,64]),
    (27,[49,64]),
    (2,[10,64]),
    (60,[11,64]),
    (18,[19,64]),
    (6,[27,64]),
    (243,[2,65]),
    (171,[4,66]),
    (1000,[1,67]),
    (29,[12,68]),
    (107,[1,69]),
    (28,[1,70]),
    (37,[12,71]),
    (169,[1,72]),
    (32,[1,73]),
    (27,[1,74]),
    (170,[20,75]),
    (58,[19,75]),
    (154,[11,76]),
    (34,[12,77]),
    (38,[1,78]),
    (201,[3,79]),
    (15,[2,80]),
    (154,[21,81]),
    (80,[27,81]),
    (110,[7,81]),
    (373,[9,81]),
    (37,[12,82])]⟩

theorem terminalRootpppmmmpp_checked : combinationRootpppmmmpp.check polynomialsRootpppmmmpp boxRootpppmmmpp = true := by decide +kernel

theorem caseRootpppmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmpp) : False :=
  Combination.false_of_check (boxRootpppmmmpp_sound S hp) (factorsRootpppmmmpp_sound S hp) terminalRootpppmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
