module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppm

/-! Exact signed and affine deductions for rootpmmppmmppmm. -/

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

def pathRootpmmppmmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) false]

def inputRootpmmppmmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : inputRootpmmppmmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))) (boxRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppmm : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-6672814933/1000000000000),
   .box (2,3,5) true (19213664649/250000000000),
   .box (3,5,9) false (-33243117/1562500000),
   .box (3,6,9) false (2431984913/40000000000),
   .box (4,5,8) true (39129257679/500000000000),
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (521189637357/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppmm : List SFact := conclusions (initial ++ pathRootpmmppmmppmm) traceRootpmmppmmppmm

theorem signsRootpmmppmmppmm_checked :
    replaySigns inputRootpmmppmmppmm (initial ++ pathRootpmmppmmppmm) traceRootpmmppmmppmm = some tableRootpmmppmmppmm := by decide +kernel

theorem signsRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : AllHold (SFact.Holds V) tableRootpmmppmmppmm :=
  S.stage_signs hp (inputRootpmmppmmppmm_sound S hp) signsRootpmmppmmppmm_checked

def seedsRootpmmppmmppmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 1,(76103/250000)),
   (.ancestor ⟨78,true,(81/250)⟩ 2,(81/250)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 3,(428087/1000000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 4,(148193/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 5,(37697/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 6,(218287/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(15487/125000)⟩ 7,(15487/125000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(64447/200000)⟩ 8,(64447/200000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(72207/200000)⟩ 9,(72207/200000)),
   (.ancestor ⟨245,true,(152023/1000000)⟩ 10,(152023/1000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 11,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(100721/1000000)⟩ 12,(100721/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(133027/1000000)⟩ 13,(133027/1000000)),
   (.ancestor ⟨347,true,(50387/500000)⟩ 14,(50387/500000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 15,(189701/1000000)),
   (.ancestor ⟨369,true,(35007/200000)⟩ 16,(35007/200000)),
   (.ancestor ⟨378,true,(21411/200000)⟩ 17,(21411/200000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 18,(119711/1000000)),
   (.ancestor ⟨458,true,(18399/125000)⟩ 19,(18399/125000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨478,true,(66583/500000)⟩ 20,(66583/500000)),
   (.ancestor ⟨567,true,(29603/250000)⟩ 21,(29603/250000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.ancestor ⟨589,true,(11221/62500)⟩ 22,(11221/62500)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 23,(12089/15625)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.ancestor ⟨27,false,(46229/62500)⟩ 24,(46229/62500)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.ancestor ⟨136,false,(675701/1000000)⟩ 25,(675701/1000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,5,9) true .box,(228029060453/500000000000)),
   (.ancestor ⟨168,false,(568713/1000000)⟩ 26,(568713/1000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(333939/500000)⟩ 27,(333939/500000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.ancestor ⟨369,false,(167671/250000)⟩ 28,(167671/250000))]

def ancestorsRootpmmppmmppmm : Array Endpoint := #[
   recordAt recordsGlobalFinal 123,
   recordAt recordsRootpmmppmmppm 10,
   recordAt recordsRootpmmppmmppm 11,
   recordAt recordsGlobalFinal 121,
   recordAt recordsGlobalFinal 128,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 129,
   recordAt recordsRootpmmppmmppm 19,
   recordAt recordsRootpmmppmmppm 75,
   recordAt recordsRootpmmppmmppm 78,
   recordAt recordsRootpmmppmmppm 24,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootpmmppmmppm 26,
   recordAt recordsRootpmmppmmppm 30,
   recordAt recordsRootpmmppmmppm 31,
   recordAt recordsGlobalFinal 122,
   recordAt recordsRootpmmppmmppm 77,
   recordAt recordsRootpmmppmmppm 34,
   recordAt recordsGlobalFinal 138,
   recordAt recordsRootpmmppmmppm 36,
   recordAt recordsRootpmmppmmppm 38,
   recordAt recordsRootpmmppmmppm 39,
   recordAt recordsRootpmmppmmppm 72,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootpmmppmmppm 45,
   recordAt recordsRootpmmppmmppm 47,
   recordAt recordsRootpmmppmmppm 49,
   recordAt recordsRootpmmppmmppm 50,
   recordAt recordsRootpmmppmmppm 52]

theorem seedsRootpmmppmmppmm_checked :
    (seedsRootpmmppmmppmm.all (fun (b,v) => b.check inputRootpmmppmmppmm tableRootpmmppmmppmm ancestorsRootpmmppmmppmm v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : RecordsHold A ancestorsRootpmmppmmppmm := by
  intro i hi
  have h : i < 29 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 10
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 11
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 128
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 129
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 19
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 75
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 78
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 24
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 26
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 30
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 31
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 122
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 77
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 34
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 36
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 38
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 39
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 72
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 45
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 47
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 49
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 50
  · exact S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmm) (by decide +kernel) hp)) 52

def stepsRootpmmppmmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [44,7,10],⟨34,true,(319027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [50,10,14],⟨48,true,(41649/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 5)) [80,20,10,18,7,19,56],⟨345,true,(5613/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,22,13,18,9,20,56],⟨357,true,(101181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [82,7,10],⟨34,true,(13053/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [83,7,13],⟨37,true,(287181/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [29,72],⟨569,true,(7731/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [56,20,6,2,84,23,32],⟨345,true,(2901/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [56,20,6,2,81,27,38],⟨458,true,(157593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,1,9,false⟩) [57,24,7,2,59,70],⟨159,false,(107979/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,2,8,true⟩) [60,37,10,6,63,78],⟨258,false,(256081/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,4,false⟩) [65,87,10,7,58,68],⟨145,false,(41213/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,2,4,true⟩) [65,87,10,7,60,32],⟨245,false,(668263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [71,51,28,26,57,65,8],⟨37,false,(186421/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [77,47,43,33,60,65,11],⟨46,false,(758433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [90,54,42,39,61,63],⟨26,false,(206149/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [90,54,42,39,18,24,25],⟨136,true,(41411/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,34,83,48],⟨367,true,(142387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [90,54,42,39,36,46,49],⟨369,true,(2203/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [87,7,10],⟨34,true,(6621/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [88,10,14],⟨48,true,(343593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,97],⟨237,true,(328387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,43,98],⟨239,true,(1132/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,22,13,18,85,20,56],⟨357,true,(20433/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,102,55,33,86,35,75],⟨689,true,(96971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [103,7,13],⟨37,true,(57633/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,104],⟨289,true,(282971/1000000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [29,89],⟨569,true,(40301/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [56,20,6,2,99,23,32],⟨345,true,(72809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [56,20,6,2,100,27,38],⟨458,true,(39711/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [56,20,6,2,17,31,106],⟨589,true,(179581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [67,33,96,21,3,64,66],⟨69,false,(823921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [76,97,41,33,62,93],⟨67,false,(646459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,101,103,48],⟨367,true,(144131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [90,54,42,39,102,46,49],⟨369,true,(176459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [108,7,10],⟨34,true,(165809/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [109,10,14],⟨48,true,(86211/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,113],⟨237,true,(330131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,43,114],⟨239,true,(362459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,22,13,18,105,20,56],⟨357,true,(102283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,118,110,33,107,35,75],⟨689,true,(24481/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [119,7,13],⟨37,true,(288283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,120],⟨289,true,(70981/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [56,20,6,2,115,23,32],⟨345,true,(72843/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [56,20,6,2,116,27,38],⟨458,true,(79497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [56,20,6,2,17,31,122],⟨589,true,(11231/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [112,53,13,12,3,29,30],⟨159,true,(59879/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,117,119,48],⟨367,true,(72261/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [90,54,42,39,118,46,49],⟨369,true,(88249/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [123,7,10],⟨34,true,(165843/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [124,10,14],⟨48,true,(172497/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,127],⟨237,true,(165261/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,43,128],⟨239,true,(181249/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,22,13,18,121,20,56],⟨357,true,(102297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,132,125,33,107,35,75],⟨689,true,(48973/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [133,7,13],⟨37,true,(288297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,134],⟨289,true,(141973/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [56,20,6,2,129,23,32],⟨345,true,(29139/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [56,20,6,2,130,27,38],⟨458,true,(39753/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [56,20,6,2,17,31,136],⟨589,true,(89849/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,131,133,48],⟨367,true,(72301/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [90,54,42,39,132,46,49],⟨369,true,(88253/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [137,7,10],⟨34,true,(66339/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [138,10,14],⟨48,true,(86253/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,140],⟨237,true,(165301/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,43,141],⟨239,true,(181253/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [7,22,13,18,135,20,56],⟨357,true,(102299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,145,139,33,107,35,75],⟨689,true,(97947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [146,7,13],⟨37,true,(288299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,147],⟨289,true,(283947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [56,20,6,2,142,23,32],⟨345,true,(4553/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [56,20,6,2,143,27,38],⟨458,true,(79507/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,144,146,48],⟨367,true,(72309/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [90,54,42,39,145,46,49],⟨369,true,(176507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [150,7,10],⟨34,true,(20731/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [151,10,14],⟨48,true,(172507/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,152],⟨237,true,(165309/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [33,43,153],⟨239,true,(362507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,156,146,48],⟨367,true,(144621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,158],⟨237,true,(330621/1000000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [159,74],⟨247,true,(129799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [90,54,42,39,159,146,48],⟨367,true,(72311/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [33,41,161],⟨237,true,(165311/500000)⟩⟩]

def recordsRootpmmppmmppmm : Array Endpoint := recordsThrough seedsRootpmmppmmppmm stepsRootpmmppmmppmm 83

theorem recordsRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : RecordsHold A recordsRootpmmppmmppmm := by
  have hsigns := signsRootpmmppmmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmm_sound S hp) (ancestorsRootpmmppmmppmm_sound S hp) seedsRootpmmppmmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmm stepsRootpmmppmmppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmm stepsRootpmmppmmppmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmppmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmm stepsRootpmmppmmppmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmmppmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppmm stepsRootpmmppmmppmm 83) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppmmppmm.drop 72).take 11) (by decide +kernel)
  exact h3

def factorsRootpmmppmmppmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,4),5,0,1,true⟩,65,150,10,7,0,0,1⟩,[((-93/1000),[0]),((-93/1000),[0,3]),((103460794397/125000000000),[0,4])]⟩,
   ⟨.barycentric ⟨⟨(0,3,4),5,0,2,false⟩,65,150,10,7,0,4,5⟩,[((-93/1000),[1]),((-93/1000),[1,2]),((103460794397/125000000000),[1,5])]⟩,
   ⟨.endpoint (1,2,5) false 20,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,4,5) false 10,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩]

def polynomialsRootpmmppmmppmm : List Polynomial := factorsRootpmmppmmppmm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : ∀ p ∈ polynomialsRootpmmppmmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmm_sound S hp) (signsRootpmmppmmppmm_sound S hp) (recordsRootpmmppmmppmm_sound S hp)
  decide +kernel

def midRootpmmppmmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmppmm : List Cut := [
   ⟨3,4,true,(76601/500000)⟩,
   ⟨0,4,true,(154291/1000000)⟩,
   ⟨1,5,true,(41061/250000)⟩,
   ⟨2,4,false,(121909/200000)⟩]

theorem midRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : midRootpmmppmmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmm) : boxRootpmmppmmppmm.Holds x := by
  have hb := midRootpmmppmmppmm_sound S hp
  have hf := factorsRootpmmppmmppmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmm.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
