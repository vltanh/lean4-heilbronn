module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmm

/-! Exact signed and affine deductions for rootpmmppmmppmmp. -/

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

def pathRootpmmppmmppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,7) true]

def inputRootpmmppmmppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : inputRootpmmppmmppmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))) (boxRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppmmp : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-9655515567/1000000000000),
   .box (2,3,5) true (14517713727/200000000000),
   .box (3,5,9) false (-4473416391/200000000000),
   .box (3,6,9) false (2431984913/40000000000),
   .box (4,5,8) true (75648196689/1000000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (5,7,4) false⟩,
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (6,7,4) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 2 8 true ⟨(4,6,7),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (517310255853/1000000000000) .box,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppmmp : List SFact := conclusions (initial ++ pathRootpmmppmmppmmp) traceRootpmmppmmppmmp

theorem signsRootpmmppmmppmmp_checked :
    replaySigns inputRootpmmppmmppmmp (initial ++ pathRootpmmppmmppmmp) traceRootpmmppmmppmmp = some tableRootpmmppmmppmmp := by decide +kernel

theorem signsRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : AllHold (SFact.Holds V) tableRootpmmppmmppmmp :=
  S.stage_signs hp (inputRootpmmppmmppmmp_sound S hp) signsRootpmmppmmppmmp_checked

def seedsRootpmmppmmppmmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨34,true,(20731/62500)⟩ 0,(20731/62500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.ancestor ⟨48,true,(172507/500000)⟩ 2,(172507/500000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 3,(76103/250000)),
   (.ancestor ⟨78,true,(81/250)⟩ 4,(81/250)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 5,(428087/1000000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 6,(37697/250000)),
   (.cost (1,4,5) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨159,true,(59879/500000)⟩ 7,(59879/500000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.ancestor ⟨189,true,(15487/125000)⟩ 8,(15487/125000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(165311/500000)⟩ 9,(165311/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(362507/1000000)⟩ 10,(362507/1000000)),
   (.ancestor ⟨247,true,(129799/1000000)⟩ 11,(129799/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(100721/1000000)⟩ 12,(100721/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(4553/31250)⟩ 13,(4553/31250)),
   (.ancestor ⟨347,true,(50387/500000)⟩ 14,(50387/500000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 15,(189701/1000000)),
   (.ancestor ⟨369,true,(176507/1000000)⟩ 16,(176507/1000000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 17,(119711/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.ancestor ⟨478,true,(66583/500000)⟩ 18,(66583/500000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.ancestor ⟨569,true,(40301/250000)⟩ 19,(40301/250000)),
   (.ancestor ⟨589,true,(89849/500000)⟩ 20,(89849/500000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 21,(12089/15625)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.ancestor ⟨27,false,(46229/62500)⟩ 22,(46229/62500)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.ancestor ⟨136,false,(675701/1000000)⟩ 23,(675701/1000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.ancestor ⟨145,false,(41213/62500)⟩ 24,(41213/62500)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.ancestor ⟨168,false,(568713/1000000)⟩ 25,(568713/1000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(333939/500000)⟩ 26,(333939/500000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨245,false,(668263/1000000)⟩ 27,(668263/1000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,8,9) true .box,(3021290301/3906250000))]

def ancestorsRootpmmppmmppmmp : Array Endpoint := #[
   recordAt recordsRootpmmppmmppmm 154,
   recordAt recordsGlobalFinal 124,
   recordAt recordsRootpmmppmmppmm 155,
   recordAt recordsRootpmmppmmppmm 15,
   recordAt recordsRootpmmppmmppmm 16,
   recordAt recordsGlobalFinal 121,
   recordAt recordsGlobalFinal 126,
   recordAt recordsRootpmmppmmppmm 126,
   recordAt recordsRootpmmppmmppmm 31,
   recordAt recordsRootpmmppmmppmm 162,
   recordAt recordsRootpmmppmmppmm 157,
   recordAt recordsRootpmmppmmppmm 160,
   recordAt recordsRootpmmppmmppmm 40,
   recordAt recordsRootpmmppmmppmm 150,
   recordAt recordsRootpmmppmmppmm 45,
   recordAt recordsGlobalFinal 122,
   recordAt recordsRootpmmppmmppmm 153,
   recordAt recordsGlobalFinal 138,
   recordAt recordsRootpmmppmmppmm 52,
   recordAt recordsRootpmmppmmppmm 107,
   recordAt recordsRootpmmppmmppmm 139,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootpmmppmmppmm 62,
   recordAt recordsRootpmmppmmppmm 69,
   recordAt recordsRootpmmppmmppmm 91,
   recordAt recordsRootpmmppmmppmm 73,
   recordAt recordsRootpmmppmmppmm 75,
   recordAt recordsRootpmmppmmppmm 92]

theorem seedsRootpmmppmmppmmp_checked :
    (seedsRootpmmppmmppmmp.all (fun (b,v) => b.check inputRootpmmppmmppmmp tableRootpmmppmmppmmp ancestorsRootpmmppmmppmmp v)) = true := by decide +kernel

theorem ancestorsRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : RecordsHold A ancestorsRootpmmppmmppmmp := by
  intro i hi
  have h : i < 28 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 154
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 155
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 15
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 16
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 121
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 31
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 162
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 157
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 160
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 150
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 45
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 122
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 153
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 138
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 107
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 139
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 62
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 69
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 91
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 73
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 75
  · exact S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp)) 92

def stepsRootpmmppmmppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [23,11,2],⟨14,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [19,7,22,3,20,6,53],⟨245,true,(163567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [18,10,29,72,20,6,57],⟨135,true,(17617/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,36,6,31,10,57],⟨357,true,(20491/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [19,49,22,38,20,47,69],⟨168,true,(104461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [72],⟨12,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,1,9,false⟩) [53,74,7,1,55,62],⟨159,false,(428693/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,3,8,true⟩) [54,23,11,2,9,21,42],⟨378,true,(107623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,7,false⟩) [56,30,8,5,11,34,41],⟨467,true,(98357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,2,8,true⟩) [57,73,10,4,59,70],⟨258,false,(509677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,6,8,false⟩) [63,46,24,23,76,47,49],⟨678,true,(11827/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [64,80,26,23,20,73,35],⟨257,true,(12779/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [68,44,39,30,20,74,25],⟨156,true,(104933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,31,75,79],⟨367,true,(145031/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [81,49,38,35,33,43,45],⟨369,true,(11049/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [84,1,13],⟨16,true,(290933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,85],⟨237,true,(331031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [30,39,86],⟨239,true,(11337/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [37,38,82],⟨278,true,(35077/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,83,6,88,10,57],⟨357,true,(25767/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [49,89,51,30,50,32,67],⟨689,true,(48993/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [38,39,92],⟨289,true,(141993/500000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [27,78],⟨569,true,(162083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [52,20,4,1,17,28,93],⟨589,true,(179703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,88,91,79],⟨367,true,(29099/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [81,49,38,35,89,43,45],⟨369,true,(35367/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,96],⟨237,true,(66299/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [30,39,97],⟨239,true,(72567/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,83,6,98,10,57],⟨357,true,(103117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [49,99,95,30,94,32,67],⟨689,true,(24529/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [38,39,101],⟨289,true,(71029/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [52,20,4,1,17,28,102],⟨589,true,(179719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,98,100,79],⟨367,true,(14561/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [81,49,38,35,99,43,45],⟨369,true,(44211/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,104],⟨237,true,(33161/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [30,39,105],⟨239,true,(90711/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,83,6,106,10,57],⟨357,true,(10313/100000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [106,66],⟨247,true,(130187/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,106,108,79],⟨367,true,(3641/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [81,49,38,35,107,43,45],⟨369,true,(88423/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,4,7,false⟩) [81,49,38,35,109,46,48],⟨467,true,(53557/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [112,23,26],⟨146,true,(146557/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,110],⟨237,true,(8291/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [30,39,111],⟨239,true,(181423/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 5 6)) [22,8,84,6,113,7,53],⟨456,true,(100041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,83,6,114,10,57],⟨357,true,(103133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [49,115,103,30,94,32,67],⟨689,true,(2453/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,6))) [116,10,13],⟨46,true,(286041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [38,39,118],⟨289,true,(7103/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,114,117,79],⟨367,true,(145647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,121],⟨237,true,(331647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [29,11,83,6,122,10,57],⟨357,true,(51567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [123,7,14],⟨37,true,(144567/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [81,49,38,35,122,123,79],⟨367,true,(145649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,37,125],⟨237,true,(331649/1000000)⟩⟩]

def recordsRootpmmppmmppmmp : Array Endpoint := recordsThrough seedsRootpmmppmmppmmp stepsRootpmmppmmppmmp 55

theorem recordsRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : RecordsHold A recordsRootpmmppmmppmmp := by
  have hsigns := signsRootpmmppmmppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmmp_sound S hp) (ancestorsRootpmmppmmppmmp_sound S hp) seedsRootpmmppmmppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmp stepsRootpmmppmmppmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmmppmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmp stepsRootpmmppmmppmmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmmppmmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmp stepsRootpmmppmmppmmp 55) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmmppmmp.drop 48).take 7) (by decide +kernel)
  exact h2

def factorsRootpmmppmmppmmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,52,20,1,4,77,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,4),5,0,1,true⟩,60,40,10,7,0,0,72⟩,[((-93/1000),[0]),((-93/1000),[0,3]),((103460794397/125000000000),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (0,3,5) true 7,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,5) false 10,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (5,6,8) true 49,[((-93/1000),[]),(1,[4,7]),((-1),[4,11]),((-1),[5,6]),(1,[5,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,9,7) [6] true (.standard 0),(2,7,8),(2,8,9),(2,7,9),false,true,false,(2697/5000),90,71⟩,[((-105977799888177/488281250000000),[]),((-3021290301/3906250000),[1,9]),((2010415301/3906250000),[1,11]),((8087/31250),[1,13]),((-914259051/3906250000),[8,11]),((-2697/5000),[8,13]),((914259051/3906250000),[9,10]),((2697/5000),[9,12]),((35077/125000),[10,13]),((-35077/125000),[11,12])]⟩]

def polynomialsRootpmmppmmppmmp : List Polynomial := factorsRootpmmppmmppmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : ∀ p ∈ polynomialsRootpmmppmmppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmmp_sound S hp) (signsRootpmmppmmppmmp_sound S hp) (recordsRootpmmppmmppmmp_sound S hp)
  decide +kernel

def midRootpmmppmmppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmppmmp : List Cut := [
   ⟨6,3,true,(46171/100000)⟩,
   ⟨7,8,false,(18793/31250)⟩,
   ⟨2,1,true,(46171/100000)⟩,
   ⟨1,4,true,(164239/1000000)⟩,
   ⟨3,5,true,(168837/1000000)⟩,
   ⟨4,4,true,(170953/1000000)⟩,
   ⟨0,4,false,(604953/1000000)⟩,
   ⟨3,5,true,(171937/1000000)⟩,
   ⟨5,7,false,(584429/1000000)⟩,
   ⟨4,4,true,(34477/200000)⟩,
   ⟨0,4,false,(120371/200000)⟩,
   ⟨3,5,true,(86299/500000)⟩,
   ⟨5,7,false,(18147/31250)⟩,
   ⟨4,4,true,(17269/100000)⟩,
   ⟨0,4,false,(300597/500000)⟩,
   ⟨3,5,true,(172739/1000000)⟩,
   ⟨5,7,false,(579917/1000000)⟩,
   ⟨4,4,true,(34551/200000)⟩,
   ⟨0,4,false,(601053/1000000)⟩,
   ⟨3,5,true,(172769/1000000)⟩,
   ⟨5,7,false,(2319/4000)⟩,
   ⟨4,4,true,(172769/1000000)⟩,
   ⟨0,4,false,(601023/1000000)⟩,
   ⟨5,7,false,(289857/500000)⟩]

theorem midRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : midRootpmmppmmppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmp) : boxRootpmmppmmppmmp.Holds x := by
  have hb := midRootpmmppmmppmmp_sound S hp
  have hf := factorsRootpmmppmmppmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmmp.drop 0).take 24) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
