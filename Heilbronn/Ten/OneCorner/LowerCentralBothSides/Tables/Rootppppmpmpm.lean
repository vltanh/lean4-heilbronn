module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpmp

/-! Exact signed and affine deductions for rootppppmpmpm. -/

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

def pathRootppppmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (0,3,5) false]

def inputRootppppmpmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(547193/1000000)),((105749/1000000),(599997/1000000)),((68043/250000),(171459/200000)),((37733/200000),(722957/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpm) : inputRootppppmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmpm) (by decide +kernel) hp))) (boxRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmpm : List SignStep := [
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (51750549807/1000000000000),
   .box (3,5,9) false (-1514848947/250000000000),
   .box (4,5,8) true (10464586279/500000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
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
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,4⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,4,5,6⟩ (Bracket.fact (7,4,5) true)]

def tableRootppppmpmpm : List SFact := conclusions (initial ++ pathRootppppmpmpm) traceRootppppmpmpm

theorem signsRootppppmpmpm_checked :
    replaySigns inputRootppppmpmpm (initial ++ pathRootppppmpmpm) traceRootppppmpmpm = some tableRootppppmpmpm := by decide +kernel

theorem signsRootppppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpm) : AllHold (SFact.Holds V) tableRootppppmpmpm :=
  S.stage_signs hp (inputRootppppmpmpm_sound S hp) signsRootppppmpmpm_checked

def seedsRootppppmpmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨16,true,(178669/1000000)⟩ 0,(178669/1000000)),
   (.ancestor ⟨17,true,(242083/1000000)⟩ 1,(242083/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5,6],(347/500)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨37,true,(3217/25000)⟩ 3,(3217/25000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 4,(7339/40000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨127,true,(155847/500000)⟩ 5,(155847/500000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 6,(721/1000)),
   (.ancestor ⟨127,false,(72099/100000)⟩ 7,(72099/100000)),
   (.ancestor ⟨136,false,(500791/1000000)⟩ 8,(500791/1000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨279,false,(349517/500000)⟩ 9,(349517/500000))]

def ancestorsRootppppmpmpm : Array Endpoint := #[
   recordAt recordsRootppppmpmp 66,
   recordAt recordsRootppppmpmp 70,
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootppppmpmp 84,
   recordAt recordsGlobalFinal 123,
   recordAt recordsRootppppmpmp 99,
   recordAt recordsRootppppmpmp 42,
   recordAt recordsRootppppmpmp 64,
   recordAt recordsRootppppmpmp 69,
   recordAt recordsRootppppmpmp 65]

theorem seedsRootppppmpmpm_checked :
    (seedsRootppppmpmpm.all (fun (b,v) => b.check inputRootppppmpmpm tableRootppppmpmpm ancestorsRootppppmpmpm v)) = true := by decide +kernel

theorem ancestorsRootppppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpm) : RecordsHold A ancestorsRootppppmpmpm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 66
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 70
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 84
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 99
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 64
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 69
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpm) (by decide +kernel) hp)) 65

def stepsRootppppmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [31,7,10],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [8,10,7,12,31],⟨57,true,(12361/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [23,0,15,8,37],⟨26,true,(62753/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [21,43,23,6,33],⟨236,true,(20093/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [23,9,24,8,40],⟨26,true,(71101/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,4⟩)) [20,1,17,6,36],⟨34,true,(178437/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [21,1,18,6,36],⟨37,true,(9853/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [25,1,17,11,35],⟨136,true,(100627/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [44,10,27,6,41],⟨36,true,(3143/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [15,47,23,1,16,49,31],⟨167,true,(133089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 2 3 5 6)) [27,8,22,47,44,42,41],⟨67,true,(151673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 6)) [1,29,49,19,3,26,38],⟨47,true,(154617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [36,6,30],⟨13,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [6,30,1],⟨123,true,(448507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [39,6,32],⟨34,false,(403409/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [6,32,46],⟨234,true,(34287/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [26,47,52],⟨34,true,(81053/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,15,50],⟨127,true,(319089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [44,22,27],⟨235,true,(57293/200000)⟩⟩,
   ⟨.support (.quad (2,0,7,3) [5,6] false (.standard 2)) [6,33],⟨237,true,(26767/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [53],⟨24,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [6],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [54],⟨134,false,(551493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [56],⟨124,false,(165713/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [31,59,10,7,62,1],⟨15,true,(146911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,4,true⟩) [31,59,10,7,2,14,17],⟨145,true,(228773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [31,44,49,45,4,58,18],⟨167,true,(18637/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,2,3,false⟩) [33,23,51,45,6,60],⟨236,true,(26287/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,2,true⟩) [55,26,52,47,31,61],⟨27,false,(175807/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,1,2,true⟩) [55,26,52,47,62,36,64],⟨127,false,(632449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,false⟩) [55,26,52,47,6,56],⟨237,true,(113493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,4,true⟩) [36,68,48,15,63,39],⟨346,false,(531037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,1,3,false⟩) [70,23,67,15,36,18],⟨136,false,(495283/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,1,true⟩) [41,27,22,68,62,1,65],⟨16,true,(146911/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [41,27,22,68,14,17,66],⟨146,true,(130217/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,1,4,true⟩) [72,29,28,26,17,75],⟨147,true,(9447/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [26,18,76],⟨134,true,(28047/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [6,2,57,62,53],⟨24,true,(130527/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [61,53,6,2,62],⟨34,false,(726683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,9⟩)) [78,5,13,62,34],⟨14,true,(199999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [36,61,14,6,62],⟨234,false,(226613/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [36,61,56,62,6],⟨124,false,(165103/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [36,69,71,62,6],⟨127,false,(123419/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [23,62,15,8,83],⟨26,true,(10459/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [71,84,23,6,69],⟨236,true,(62769/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [71,1,18,6,36],⟨37,true,(86331/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,7⟩)) [56,86,26,6,79],⟨237,true,(2591/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [85,10,27,6,41],⟨36,true,(16211/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,6,7⟩)) [26,75,29,77,72],⟨147,true,(94727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [62,25,14,88,80,85,73],⟨24,true,(270387/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 0 1 2 4)) [62,26,90,18,80,87,82],⟨37,true,(42623/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 6)) [1,29,88,89,74,26,73],⟨47,true,(44789/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [81,6,61],⟨34,false,(279961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,2,true⟩) [93,26,92,91,31,61],⟨27,false,(329533/500000)⟩⟩]

def recordsRootppppmpmpm : Array Endpoint := recordsThrough seedsRootppppmpmpm stepsRootppppmpmpm 54

theorem recordsRootppppmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpm) : RecordsHold A recordsRootppppmpmpm := by
  have hsigns := signsRootppppmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmpm_sound S hp) (ancestorsRootppppmpmpm_sound S hp) seedsRootppppmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmpm stepsRootppppmpmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmpmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmpmpm stepsRootppppmpmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmpmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmpmpm stepsRootppppmpmpm 54) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmpmpm.drop 48).take 6) (by decide +kernel)
  exact h2

def endRootppppmpmpm : ScalarEnd := .interval 8 94

theorem terminalRootppppmpmpm_checked : endRootppppmpmpm.check tableRootppppmpmpm recordsRootppppmpmpm = true := by decide +kernel

theorem caseRootppppmpmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmpmpm) : False :=
  S.scalar_end (signsRootppppmpmpm_sound S hp) (recordsRootppppmpmpm_sound S hp) terminalRootppppmpmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
