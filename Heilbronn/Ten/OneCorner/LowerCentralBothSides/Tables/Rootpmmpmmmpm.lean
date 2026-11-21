module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmp

/-! Exact signed and affine deductions for rootpmmpmmmpm. -/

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

def pathRootpmmpmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false]

def inputRootpmmpmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : inputRootpmmpmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))) (boxRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpm : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (21309160019/250000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) false),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmpm : List SFact := conclusions (initial ++ pathRootpmmpmmmpm) traceRootpmmpmmmpm

theorem signsRootpmmpmmmpm_checked :
    replaySigns inputRootpmmpmmmpm (initial ++ pathRootpmmpmmmpm) traceRootpmmpmmmpm = some tableRootpmmpmmmpm := by decide +kernel

theorem signsRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : AllHold (SFact.Holds V) tableRootpmmpmmmpm :=
  S.stage_signs hp (inputRootpmmpmmmpm_sound S hp) signsRootpmmpmmmpm_checked

def seedsRootpmmpmmmpm : List (Seed × ℚ) := [
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 2,(444837/1000000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨69,true,(18589/100000)⟩ 3,(18589/100000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 4,(428087/1000000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 5,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 6,(60101/500000)),
   (.ancestor ⟨249,true,(53303/500000)⟩ 7,(53303/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 8,(123477/1000000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 9,(18341/125000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 10,(119389/1000000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 11,(59437/500000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨589,true,(78019/500000)⟩ 12,(78019/500000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,6) true .box,(68850399871/100000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,5,9) true .box,(60583227321/100000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.ancestor ⟨157,false,(74379/250000)⟩ 13,(74379/250000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.cap (1,6,9) true .box,(559115865671/1000000000000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,5,9) false .box,(785266397867/1000000000000)),
   (.ancestor ⟨478,false,(16433/25000)⟩ 14,(16433/25000))]

def ancestorsRootpmmpmmmpm : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 143,
   recordAt recordsRootpmmpmmmp 27,
   recordAt recordsGlobalFinal 121,
   recordAt recordsGlobalFinal 130,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootpmmpmmmp 26,
   recordAt recordsGlobalFinal 132,
   recordAt recordsGlobalFinal 127,
   recordAt recordsGlobalFinal 139,
   recordAt recordsGlobalFinal 140,
   recordAt recordsGlobalFinal 125,
   recordAt recordsRootpmmpmmmp 25,
   recordAt recordsRootpmmpmmmp 24]

theorem seedsRootpmmpmmmpm_checked :
    (seedsRootpmmpmmmpm.all (fun (b,v) => b.check inputRootpmmpmmmpm tableRootpmmpmmmpm ancestorsRootpmmpmmmpm v)) = true := by decide +kernel

theorem ancestorsRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : RecordsHold A ancestorsRootpmmpmmmpm := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 143
  · exact S.area_record (recordsRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 27
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 26
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 127
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 139
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 140
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 125
  · exact S.area_record (recordsRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 25
  · exact S.area_record (recordsRootpmmpmmmp_sound S (scope_sound (earlier := pathRootpmmpmmmp) (later := pathRootpmmpmmmpm) (by decide +kernel) hp)) 24

def stepsRootpmmpmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [28,5,9],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [8,9,5,10,54],⟨59,true,(98529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 6 9)) [6,22,37,0,12,15,57],⟨156,true,(30197/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 8 9)) [2,37,27,6,3,36,60],⟨126,true,(125467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [18,47,23,44,19,46,68],⟨467,true,(47257/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 7 8)) [19,48,25,44,20,47,68],⟨478,true,(106639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [40,64,76],⟨136,false,(560223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [78,19,23],⟨146,true,(140257/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [79,19,25],⟨148,true,(292639/1000000)⟩⟩,
   ⟨.support (.pentagon (0,4,3,8,2) false) [4,56],⟨48,true,(123331/500000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [22,69],⟨156,true,(126513/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [24,68],⟨569,true,(36783/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [24,80],⟨139,true,(126211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [74],⟨12,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,82,31],⟨458,true,(15613/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [50,15,5,0,13,27,39],⟨589,true,(196447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [55,33,11,5,1,16,23],⟨157,true,(94237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [57,35,75,5,51,61,86],⟨135,false,(38669/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,2,true⟩) [62,38,26,16,50,57],⟨27,false,(46229/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,9,false⟩) [91,40,84,17,65,68],⟨169,false,(21973/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [68,47,26,90,77,33,37],⟨267,true,(24811/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,90,82,88,45],⟨478,true,(79731/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [93,49,26,23,15,33,35],⟨257,true,(99449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [70,42,94,29,54,92],⟨26,false,(333763/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,96,41,47],⟨567,true,(113891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,3,false⟩) [72,85,43,40,91,86],⟨136,false,(32621/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,1,4,false⟩) [72,85,43,40,63,66,21],⟨146,false,(612379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [72,85,43,40,30,34,39],⟨268,true,(99363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,3,9,true⟩) [72,85,43,40,72],⟨369,false,(109027/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [95,19,25],⟨148,true,(172731/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [26,90,47],⟨159,true,(280237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,98],⟨357,true,(299891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [40,43,85],⟨359,true,(83283/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [30,87,14,7,54],⟨128,true,(46917/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [81,47,23,44,19,85,68],⟨467,true,(105217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [108,19,23],⟨146,true,(291217/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [104,93],⟨156,true,(39963/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [24,99],⟨139,true,(136653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,103,31],⟨458,true,(162479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [97,33,11,5,1,16,23],⟨157,true,(3771/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [57,35,75,5,51,61,111],⟨135,false,(193069/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [114,40,110,17,114],⟨136,false,(8116/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,9,false⟩) [114,40,110,17,65,68],⟨169,false,(439371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,0,1,false⟩) [68,47,26,113,52,53],⟨17,false,(25669/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,103,112,45],⟨478,true,(170843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [116,49,26,23,15,33,35],⟨257,true,(1989/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,119,105,47],⟨567,true,(116159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [118,19,25],⟨148,true,(356843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [26,113,47],⟨159,true,(11211/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,120],⟨357,true,(302159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [109,47,23,44,19,85,68],⟨467,true,(26819/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [124,19,23],⟨146,true,(73319/250000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [122,116],⟨156,true,(79949/500000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [24,115],⟨139,true,(68669/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,121,31],⟨458,true,(163847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [57,35,75,5,51,61,127],⟨135,false,(772203/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [129,40,126,17,129],⟨136,false,(103861/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,9,false⟩) [129,40,126,17,65,68],⟨169,false,(87873/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,121,128,45],⟨478,true,(34659/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [131,49,26,23,87,6,8],⟨27,true,(306039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [131,49,26,23,15,33,35],⟨257,true,(99451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,134,123,47],⟨567,true,(58203/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [132,19,25],⟨148,true,(71859/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,135],⟨357,true,(151203/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [125,47,23,44,19,85,68],⟨467,true,(13459/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [138,19,23],⟨146,true,(36709/125000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [122,131],⟨156,true,(1599/10000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [24,130],⟨139,true,(137371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,136,31],⟨458,true,(82071/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [57,35,75,5,51,61,141],⟨135,false,(3861/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,0,9,false⟩) [143,40,140,17,3,58,59],⟨69,false,(783839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [143,40,140,17,143],⟨136,false,(5193/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,136,142,45],⟨478,true,(173823/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,134,137,47],⟨567,true,(116433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [40,17,140],⟨135,true,(3459/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [146,19,25],⟨148,true,(359823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,147],⟨357,true,(302433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [139,47,23,44,19,85,68],⟨467,true,(26937/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [151,19,23],⟨146,true,(73437/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [24,145],⟨139,true,(34343/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,149,31],⟨458,true,(32841/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,149,154,45],⟨478,true,(173937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,134,150,47],⟨567,true,(23287/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [155,19,25],⟨148,true,(359937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,156],⟨357,true,(60487/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [152,47,23,44,19,85,68],⟨467,true,(53881/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [159,19,23],⟨146,true,(146881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,157,31],⟨458,true,(164219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,157,161,45],⟨478,true,(86981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [71,43,37,29,134,158,47],⟨567,true,(29109/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [162,19,25],⟨148,true,(179981/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [40,42,163],⟨357,true,(75609/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [160,47,23,44,19,85,68],⟨467,true,(21553/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [166,19,23],⟨146,true,(58753/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,164,31],⟨458,true,(82111/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,164,168,45],⟨478,true,(173967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [169,19,25],⟨148,true,(359967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [167,47,23,44,19,85,68],⟨467,true,(53883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [171,19,23],⟨146,true,(146883/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [50,15,5,0,83,170,31],⟨458,true,(164223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [68,47,26,113,170,173,45],⟨478,true,(10873/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [174,19,25],⟨148,true,(11249/31250)⟩⟩]

def recordsRootpmmpmmmpm : Array Endpoint := recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 102

theorem recordsRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : RecordsHold A recordsRootpmmpmmmpm := by
  have hsigns := signsRootpmmpmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpm_sound S hp) (ancestorsRootpmmpmmmpm_sound S hp) seedsRootpmmpmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmmmpm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpm stepsRootpmmpmmmpm 102) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmmmpm.drop 96).take 6) (by decide +kernel)
  exact h4

def factorsRootpmmpmmmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,6,4),7,0,2,false⟩,100,171,19,23,87,6,4⟩,[((-88893027/1000000000),[]),((-53883/500000),[0,1]),((-93/1000),[1]),((-93/1000),[1,7]),((612379/1000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,131,49,26,23,87,6,8⟩,[((-8948367/200000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((87873/200000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (1,4,7) false 19,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,2,7) true 133,[((-306039/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 6,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (5,7,9) false 47,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,5,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),(1,[2,4]),((-1),[2,12]),((-1),[5]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),24,62⟩,[((-182882568390651/1000000000000000),[]),((-279/1000),[0,1]),((-116093076669/1000000000000),[0,6]),((395093076669/1000000000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((655493076669/1000000000000),[6,13]),((-655493076669/1000000000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),63,172⟩,[((431249125325337/3125000000000000),[]),((122817/500000),[0]),((1778783161/6250000000),[0,3]),((-3313995661/6250000000),[0,6]),((-146883/500000),[2,3]),((2697/5000),[2,6]),((57254339/6250000000),[3,7]),((-57254339/6250000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,1) true,(0,1,2),(0,1,7),(0,2,7),false,false,true,(1023/1000),87,117⟩,[((-7979953051/62500000000),[]),((-76537/125000),[0,1]),((310879/1000000),[0,8]),((1023/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,5,6,7,1) true,(0,1,5),(0,1,7),(0,5,7),false,false,true,(1023/1000),0,117⟩,[((-3063028489857791/62500000000000000),[]),((-76537/125000),[0,4]),((119327924339/1000000000000),[0,8]),((1023/1000),[4,9]),((-1023/1000),[5,8])]⟩]

def polynomialsRootpmmpmmmpm : List Polynomial := factorsRootpmmpmmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : ∀ p ∈ polynomialsRootpmmpmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpm_sound S hp) (signsRootpmmpmmmpm_sound S hp) (recordsRootpmmpmmmpm_sound S hp)
  decide +kernel

def midRootpmmpmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(111729/250000)),((94327/200000),(52751/62500)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpm : List Cut := [
   ⟨4,7,true,(317247/1000000)⟩,
   ⟨3,9,true,(347993/1000000)⟩,
   ⟨5,8,false,(33913/62500)⟩,
   ⟨9,6,true,(169251/500000)⟩,
   ⟨6,7,false,(777119/1000000)⟩,
   ⟨10,7,false,(720663/1000000)⟩,
   ⟨7,5,false,(435751/1000000)⟩,
   ⟨8,6,true,(178851/500000)⟩,
   ⟨11,9,true,(179513/500000)⟩,
   ⟨12,9,true,(407623/1000000)⟩,
   ⟨0,9,true,(229029/500000)⟩,
   ⟨1,9,true,(94327/200000)⟩,
   ⟨5,8,false,(111729/250000)⟩,
   ⟨9,6,true,(9203/25000)⟩,
   ⟨2,9,false,(52751/62500)⟩]

theorem midRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : midRootpmmpmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpm) : boxRootpmmpmmmpm.Holds x := by
  have hb := midRootpmmpmmmpm_sound S hp
  have hf := factorsRootpmmpmmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(111729/250000)),((94327/200000),(52751/62500)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpm.drop 0).take 15) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
