module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmm

/-! Exact signed and affine deductions for rootppppmppmmm. -/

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

def pathRootppppmppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) false]

def inputRootppppmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((364051/1000000),(171459/200000)),((37733/200000),(159809/250000)),((114911/500000),(183781/250000)),((253187/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmm) : inputRootppppmppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmm) (by decide +kernel) hp))) (boxRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmm : List SignStep := [
   .box (0,6,9) true (-6540124171/500000000000),
   .box (0,7,8) false (22577806151/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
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
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmm : List SFact := conclusions (initial ++ pathRootppppmppmmm) traceRootppppmppmmm

theorem signsRootppppmppmmm_checked :
    replaySigns inputRootppppmppmmm (initial ++ pathRootppppmppmmm) traceRootppppmppmmm = some tableRootppppmppmmm := by decide +kernel

theorem signsRootppppmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmm) : AllHold (SFact.Holds V) tableRootppppmppmmm :=
  S.stage_signs hp (inputRootppppmppmmm_sound S hp) signsRootppppmppmmm_checked

def seedsRootppppmppmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(16047/125000)⟩ 0,(16047/125000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(279181/1000000)⟩ 1,(279181/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨245,true,(162063/1000000)⟩ 2,(162063/1000000)),
   (.ancestor ⟨247,true,(93973/1000000)⟩ 3,(93973/1000000)),
   (.ancestor ⟨257,true,(131939/1000000)⟩ 4,(131939/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 5,(12089/15625)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 6,(721/1000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨237,false,(297859/500000)⟩ 7,(297859/500000)),
   (.cap (2,4,9) true .box,(77373/100000))]

def ancestorsRootppppmppmmm : Array Endpoint := #[
   recordAt recordsRootppppmppmm 90,
   recordAt recordsRootppppmppmm 86,
   recordAt recordsRootppppmppmm 18,
   recordAt recordsRootppppmppmm 51,
   recordAt recordsRootppppmppmm 21,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootppppmppmm 37,
   recordAt recordsRootppppmppmm 43]

theorem seedsRootppppmppmmm_checked :
    (seedsRootppppmppmmm.all (fun (b,v) => b.check inputRootppppmppmmm tableRootppppmppmmm ancestorsRootppppmppmmm v)) = true := by decide +kernel

theorem ancestorsRootppppmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmm) : RecordsHold A ancestorsRootppppmppmmm := by
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 90
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 86
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 18
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 51
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 21
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 37
  · exact S.area_record (recordsRootppppmppmm_sound S (scope_sound (earlier := pathRootppppmppmm) (later := pathRootppppmppmmm) (by decide +kernel) hp)) 43

def stepsRootppppmppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [36,5,6],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [24,5,7],⟨27,true,(317939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,1,6,0,36],⟨15,true,(97027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,7⟩)) [19,46,25,4,43],⟨26,true,(157977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,4⟩)) [17,1,11,4,41],⟨34,true,(178437/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [20,1,12,4,41],⟨37,true,(73511/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [21,49,29,4,39],⟨234,true,(63133/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [19,6,30,4,45],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [26,1,16,4,10,50,40],⟨127,true,(146783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [51,47,11,5,8,6,41],⟨45,true,(12727/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [41,4,34],⟨13,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [4,34,1],⟨123,true,(448507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [42,4,37],⟨34,false,(403409/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [42,4,49],⟨24,true,(85899/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [4,37,49],⟨234,true,(34287/200000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [55],⟨24,false,(100087/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [4],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [56],⟨134,false,(551493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [59],⟨124,false,(165713/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [36,19,52,48,1,56],⟨136,true,(27137/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [60,22,54,5,55,41,11],⟨135,false,(665157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,4,false⟩) [60,22,54,5,35,63],⟨145,false,(721223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,2,true⟩) [63,23,13,53,34,60],⟨27,false,(353881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [63,23,13,53,55,4,57],⟨37,false,(637669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,2,false⟩) [62,28,13,12,61,4,58],⟨27,true,(518703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [62,28,13,12,41,42],⟨237,false,(72827/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [66,31,15,13,64,27,30],⟨367,true,(12313/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,false⟩) [70,71,25,19,4,69],⟨26,true,(193577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [70,71,25,19,67,68],⟨67,false,(291799/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,0,1,true⟩) [44,32,26,23,61,2,3],⟨17,true,(22219/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [19,25,71],⟨237,true,(35563/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [60,55,49,61,4],⟨14,false,(283461/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [60,55,4,2,61],⟨34,false,(726683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [56,74,12,61,55],⟨127,true,(90087/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [59,61,8,4,60],⟨123,true,(476759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [59,61,8,4,41],⟨24,true,(264729/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [41,60,8,4,61],⟨234,false,(226613/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [41,60,59,61,4],⟨124,false,(165103/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [41,67,75,61,4],⟨127,false,(225397/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [25,61,78,72,67],⟨126,true,(14047/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [59,9,18,8,41],⟨245,true,(1349/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,4⟩)) [59,1,11,4,41],⟨34,true,(12317/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,9⟩)) [26,74,16,69,83],⟨79,true,(449/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [25,87,69,33,73],⟨279,true,(52777/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 4)) [4,13,59,74,80,12,77],⟨127,true,(19851/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [61,27,8,52,2,19,60],⟨136,true,(20299/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [79,31,18,13,9,28,65],⟨247,true,(11867/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [61,32,80,16,2,88,82],⟨79,true,(203793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [8,60,61],⟨14,true,(10877/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [81,4,60],⟨34,false,(279961/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [81,4,86],⟨24,true,(317459/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [4,60,86],⟨234,true,(35931/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [91,89,13],⟨124,true,(20509/50000)⟩⟩,
   ⟨.support (.pentagon (0,1,9,7,2) false) [61,67],⟨17,true,(6683/31250)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [79],⟨134,false,(523241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,4,true⟩) [36,18,6,5,95,86],⟨45,true,(24739/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,7,true⟩) [36,18,6,5,98,89,12],⟨157,true,(9329/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,4,false⟩) [60,85,100,5,76,82],⟨145,false,(282009/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,4,false⟩) [41,19,90,84,11,96],⟨346,true,(100729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,2,true⟩) [82,91,13,89,34,60],⟨27,false,(68309/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [82,91,13,89,55,4,94],⟨37,false,(517839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,3,true⟩) [82,91,13,89,41,81],⟨237,false,(26949/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,2,false⟩) [99,28,13,12,61,4,95],⟨27,true,(8199/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [102,31,101,13,79,96,18],⟨237,true,(313843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [102,31,101,13,90,103,30],⟨367,true,(106487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [106,109,25,19,104,105],⟨67,false,(536711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [60,55,86,61,4],⟨14,false,(132413/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,7,9⟩)) [107,3,61,92,38],⟨17,true,(28773/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [97,3,14,61,111],⟨129,true,(193879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [96,61,97,4,41],⟨24,true,(671503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,4⟩)) [41,60,96,61,4],⟨124,false,(544399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [41,104,108,61,4],⟨127,false,(395823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,9⟩)) [115,38,113,114,61],⟨249,false,(502271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,9⟩)) [88,112,16,107,116],⟨79,true,(215493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [25,118,107,33,110],⟨279,true,(37749/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 1 2 4 7 9)) [91,3,32,61,119,93,117],⟨17,true,(232221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 4)) [94,116,4,13,114,12,96],⟨17,false,(82309/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 4)) [4,13,96,120,114,12,94],⟨127,true,(173009/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [122,104,121],⟨12,false,(166577/250000)⟩⟩]

def recordsRootppppmppmmm : Array Endpoint := recordsThrough seedsRootppppmppmmm stepsRootppppmppmmm 79

theorem recordsRootppppmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmm) : RecordsHold A recordsRootppppmppmmm := by
  have hsigns := signsRootppppmppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmm_sound S hp) (ancestorsRootppppmppmmm_sound S hp) seedsRootppppmppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmm stepsRootppppmppmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmm stepsRootppppmppmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmm stepsRootppppmppmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmm stepsRootppppmppmmm 79) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmppmmm.drop 72).take 7) (by decide +kernel)
  exact h3

def endRootppppmppmmm : ScalarEnd := .interval 61 123

theorem terminalRootppppmppmmm_checked : endRootppppmppmmm.check tableRootppppmppmmm recordsRootppppmppmmm = true := by decide +kernel

theorem caseRootppppmppmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmmm) : False :=
  S.scalar_end (signsRootppppmppmmm_sound S hp) (recordsRootppppmppmmm_sound S hp) terminalRootppppmppmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
