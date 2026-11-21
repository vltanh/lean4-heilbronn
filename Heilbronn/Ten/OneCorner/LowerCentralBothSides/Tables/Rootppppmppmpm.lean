module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmp

/-! Exact signed and affine deductions for rootppppmppmpm. -/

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

def pathRootppppmppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) false]

def inputRootppppmppmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpm) : inputRootppppmppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmpm) (by decide +kernel) hp))) (boxRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmpm : List SignStep := [
   .box (0,6,9) true (-8780217649/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmpm : List SFact := conclusions (initial ++ pathRootppppmppmpm) traceRootppppmppmpm

theorem signsRootppppmppmpm_checked :
    replaySigns inputRootppppmppmpm (initial ++ pathRootppppmppmpm) traceRootppppmppmpm = some tableRootppppmppmpm := by decide +kernel

theorem signsRootppppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpm) : AllHold (SFact.Holds V) tableRootppppmppmpm :=
  S.stage_signs hp (inputRootppppmppmpm_sound S hp) signsRootppppmppmpm_checked

def seedsRootppppmppmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨17,true,(83653/500000)⟩ 0,(83653/500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨37,true,(112373/500000)⟩ 2,(112373/500000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(49869/500000)⟩ 5,(49869/500000)),
   (.ancestor ⟨179,true,(12059/125000)⟩ 6,(12059/125000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.ancestor ⟨245,true,(162063/1000000)⟩ 7,(162063/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(131939/1000000)⟩ 8,(131939/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 9,(721/1000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨237,false,(144683/250000)⟩ 10,(144683/250000))]

def ancestorsRootppppmppmpm : Array Endpoint := #[
   recordAt recordsRootppppmppmp 52,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmppmp 6,
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootppppmppmp 65,
   recordAt recordsRootppppmppmp 53,
   recordAt recordsRootppppmppmp 21,
   recordAt recordsRootppppmppmp 23,
   recordAt recordsRootppppmppmp 40,
   recordAt recordsRootppppmppmp 54]

theorem seedsRootppppmppmpm_checked :
    (seedsRootppppmppmpm.all (fun (b,v) => b.check inputRootppppmppmpm tableRootppppmppmpm ancestorsRootppppmppmpm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpm) : RecordsHold A ancestorsRootppppmppmpm := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 6
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 65
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 53
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 21
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 23
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpm) (by decide +kernel) hp)) 54

def stepsRootppppmppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [39,6,8],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [29,6,12],⟨27,true,(317939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [31,9,10],⟨34,true,(205373/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [42,31,10],⟨37,false,(675179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,1,8,0,39],⟨15,true,(97027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [24,48,30,5,46],⟨26,true,(81307/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [25,1,17,5,44],⟨37,true,(36739/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [24,8,32,5,47],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 9)) [5,22,26,3,7,17,43],⟨127,true,(15457/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [1,30,17,52,3,24,50],⟨126,true,(59099/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,33,5,21,1,30,44],⟨67,true,(100061/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [44,5,38],⟨13,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [5,38,1],⟨123,true,(448507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [45,5,40],⟨34,false,(403409/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [45,5,49],⟨24,true,(483367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,40,49],⟨234,true,(225307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [24,39,54],⟨26,false,(139039/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [31,53,10],⟨34,true,(59989/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [58],⟨24,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [5],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [59],⟨134,false,(551493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [38,14,6,51,53,17,25],⟨357,true,(5619/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [39,23,8,6,66,1],⟨15,true,(146911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,4,true⟩) [39,23,8,6,61,64],⟨45,true,(28947/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [39,23,8,6,4,15,18],⟨159,true,(96269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,0,4,false⟩) [39,24,54,52,65,60],⟨46,false,(177213/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [39,24,54,52,1,59],⟨136,true,(27137/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [39,24,54,52,3,55,17],⟨167,true,(55921/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [65,27,70,6,58,44,16],⟨135,false,(331883/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,3,4,true⟩) [65,27,70,6,60,45],⟨345,false,(686291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,2,true⟩) [72,35,57,10,65,63],⟨27,false,(165891/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [44,24,73,56,66,5],⟨26,true,(203289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [44,24,73,56,4,41,43],⟨69,false,(809477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,2,false⟩) [67,31,19,17,66,5,61],⟨27,true,(277203/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,5,false⟩) [67,31,19,17,69,8,70],⟨57,true,(105933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [47,32,28,24,80,53,81],⟨67,true,(25831/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [76,34,68,31,18,20,71],⟨179,true,(97129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [35,10,82],⟨46,true,(49081/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [35,19,74],⟨146,true,(148921/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,2,64,66,65],⟨13,true,(73351/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [65,58,64,66,5],⟨14,false,(110971/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,86,8,66,39],⟨15,true,(38489/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,9⟩)) [41,58,5,4,66],⟨39,false,(184329/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,6⟩)) [78,2,84,66,65],⟨16,true,(390371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,7⟩)) [80,2,10,66,65],⟨17,true,(217089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [59,91,17,66,58],⟨127,true,(6319/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [13,4,20,66,87],⟨129,true,(224729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [20,90,85,4,87],⟨169,true,(14419/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [62,66,13,5,65],⟨123,true,(130863/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [44,65,13,5,66],⟨234,false,(226613/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [44,77,92,5,66],⟨237,false,(121793/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [30,66,92,78,77],⟨126,true,(159213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [24,80,30,5,97],⟨26,true,(238317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [25,86,17,5,44],⟨37,true,(31659/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 7 9)) [37,86,83,54,94,100,89],⟨167,true,(121867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 9)) [84,93,36,66,11,98,79],⟨124,true,(384293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 5)) [86,34,8,19,88,31,75],⟨47,true,(58409/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [66,33,5,101,86,30,44],⟨67,true,(282511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [102,65,66],⟨14,true,(277597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [96,5,65],⟨34,false,(279961/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [96,5,64],⟨24,true,(360343/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,65,64],⟨234,true,(11663/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [31,100,103],⟨34,true,(65801/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,103,104],⟨46,true,(492329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [95],⟨134,false,(119137/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,0,4,false⟩) [39,24,54,99,65,106],⟨46,false,(315143/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [39,24,54,99,109,108],⟨346,true,(2467/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,6,false⟩) [106,31,103,100,54,110],⟨67,true,(152177/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,1,4,true⟩) [106,31,103,100,105,16],⟨147,true,(20863/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,2,true⟩) [112,35,114,103,65,63],⟨27,false,(637229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,3,4,false⟩) [112,35,114,103,109,113],⟨347,true,(50267/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,2,false⟩) [111,117,115,17,66,5,107],⟨27,true,(699207/1000000)⟩⟩]

def recordsRootppppmppmpm : Array Endpoint := recordsThrough seedsRootppppmppmpm stepsRootppppmppmpm 72

theorem recordsRootppppmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpm) : RecordsHold A recordsRootppppmppmpm := by
  have hsigns := signsRootppppmppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmpm_sound S hp) (ancestorsRootppppmppmpm_sound S hp) seedsRootppppmppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmpm stepsRootppppmppmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmpm stepsRootppppmppmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmpm stepsRootppppmppmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmpm.drop 48).take 24) (by decide +kernel)
  exact h2

def endRootppppmppmpm : ScalarEnd := .interval 118 116

theorem terminalRootppppmppmpm_checked : endRootppppmppmpm.check tableRootppppmppmpm recordsRootppppmppmpm = true := by decide +kernel

theorem caseRootppppmppmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmpm) : False :=
  S.scalar_end (signsRootppppmppmpm_sound S hp) (recordsRootppppmppmpm_sound S hp) terminalRootppppmppmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
