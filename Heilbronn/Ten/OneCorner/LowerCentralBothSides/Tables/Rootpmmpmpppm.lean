module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppp

/-! Exact signed and affine deductions for rootpmmpmpppm. -/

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

def pathRootpmmpmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) true,Bracket.fact (3,6,7) false]

def inputRootpmmpmpppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((7549/20000),(19669/25000)),((124261/500000),(325967/500000)),((317247/1000000),(177809/250000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : inputRootpmmpmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppm) (by decide +kernel) hp))) (boxRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpppm : List SignStep := [
   .box (0,5,9) true (-4356026607/500000000000),
   .box (0,6,9) true (-752963343/50000000000),
   .box (1,3,5) false (-31586837347/125000000000),
   .box (1,3,7) false (17658326551/250000000000),
   .box (1,4,5) false (-25169907947/100000000000),
   .box (1,5,6) true (15765315787/250000000000),
   .box (1,5,8) true (3869551061/50000000000),
   .box (2,3,5) true (-14633819403/125000000000),
   .box (2,4,5) true (-10603357653/100000000000),
   .box (2,4,7) true (804410577/50000000000),
   .box (2,5,6) false (6147238313/125000000000),
   .box (3,5,9) false (-1699373843/7812500000),
   .box (3,7,9) false (2635789601/250000000000),
   .box (4,5,8) true (-24738158371/250000000000),
   .box (4,7,8) true (-29256477899/1000000000000),
   .box (5,6,9) true (18564118297/250000000000),
   .box (5,8,9) true (669497479/100000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (156372169151/250000000000) .box,
   .capacity ⟨(1,2,8),[7],6,Bracket.fact (8,1,6) false⟩ true (167209533/250000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (216212017/312500000) .box]

def tableRootpmmpmpppm : List SFact := conclusions (initial ++ pathRootpmmpmpppm) traceRootpmmpmpppm

theorem signsRootpmmpmpppm_checked :
    replaySigns inputRootpmmpmpppm (initial ++ pathRootpmmpmpppm) traceRootpmmpmpppm = some tableRootpmmpmpppm := by decide +kernel

theorem signsRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : AllHold (SFact.Holds V) tableRootpmmpmpppm :=
  S.stage_signs hp (inputRootpmmpmpppm_sound S hp) signsRootpmmpmpppm_checked

def seedsRootpmmpmpppm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(42489109/100000000)),
   (.floor (0,1,7) false,(43118567/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(106198309/250000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 0,(444837/1000000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(287249/1000000)⟩ 1,(287249/1000000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(24048122447/200000000000)),
   (.ancestor ⟨137,true,(33823/250000)⟩ 2,(33823/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨147,true,(17233/125000)⟩ 4,(17233/125000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨236,true,(111637/1000000)⟩ 5,(111637/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(5630729237/15625000000)),
   (.ancestor ⟨245,true,(249673/1000000)⟩ 6,(249673/1000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (2,4,9) true [6],(279/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,8) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(167209533/250000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 8,(153/500)),
   (.cap (1,4,8) false .box,(10291643243/12500000000)),
   (.cap (1,8,9) true .box,(286962988481/500000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 9,(153/500)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 10,(117539/200000)),
   (.cap (2,3,7) true .box,(640802232399/1000000000000)),
   (.cap (2,4,7) true .box,(157729427809/250000000000)),
   (.cap (2,4,8) false .box,(35308339407/100000000000)),
   (.cap (4,5,8) true .box,(692228073837/1000000000000)),
   (.cap (4,8,9) false .box,(71161676943/100000000000)),
   (.cap (5,8,9) true .box,(46795886369/62500000000))]

def ancestorsRootpmmpmpppm : Array Endpoint := #[
   recordAt recordsGlobalFinal 143,
   recordAt recordsRootpmmpmppp 67,
   recordAt recordsRootpmmpmppp 37,
   recordAt recordsGlobalFinal 137,
   recordAt recordsRootpmmpmppp 47,
   recordAt recordsRootpmmpmppp 39,
   recordAt recordsRootpmmpmppp 38,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootpmmpmppp 45,
   recordAt recordsRootpmmpmppp 46,
   recordAt recordsRootpmmpmppp 34]

theorem seedsRootpmmpmpppm_checked :
    (seedsRootpmmpmpppm.all (fun (b,v) => b.check inputRootpmmpmpppm tableRootpmmpmpppm ancestorsRootpmmpmpppm v)) = true := by decide +kernel

theorem ancestorsRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : RecordsHold A ancestorsRootpmmpmpppm := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 143
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 67
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 37
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 137
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 47
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 39
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 38
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 45
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 46
  · exact S.area_record (recordsRootpmmpmppp_sound S (scope_sound (earlier := pathRootpmmpmppp) (later := pathRootpmmpmpppm) (by decide +kernel) hp)) 34

def stepsRootpmmpmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [31,41,48],⟨237,true,(297637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [33,7,40,5,62],⟨235,true,(172873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,8⟩)) [77,18,32,17,63],⟨278,true,(26753/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [48,15,26,30,21,35,72],⟨136,true,(35003/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [15,48,35,21,16,45,71],⟨146,true,(160847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [30,26,20,41,15,48,63],⟨467,true,(49409/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [33,28,22,79,19,50,63],⟨789,true,(28239/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [35,64,81],⟨126,false,(625593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [79,17,28],⟨128,true,(73253/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [49,80,27],⟨138,true,(81503/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [51,81,27],⟨148,true,(346847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [35,41,82],⟨247,true,(142409/500000)⟩⟩,
   ⟨.support (.pentagon (0,7,6,8,2) false) [8,61],⟨78,true,(82227/500000)⟩⟩,
   ⟨.support (.pentagon (8,3,4,9,1) true) [86,68],⟨389,true,(143111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,8,false⟩) [58,26,13,3,9,85,42],⟨278,true,(29971/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,90],⟨379,true,(15901/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,6,false⟩) [60,78,10,7,58,84,80],⟨156,false,(145979/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,31,80,16,24,37,47],⟨469,true,(122601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,4,true⟩) [64,88,23,17,66,69],⟨347,false,(273641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [84,41,26,17,24,37,94],⟨479,true,(125051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,0,2,true⟩) [65,91,28,17,57,61],⟨27,false,(123387/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,1,4,true⟩) [65,91,28,17,15,87],⟨147,true,(72363/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,2,3,true⟩) [65,91,28,17,63,32],⟨237,false,(155543/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,2,4,true⟩) [65,91,28,17,64,36],⟨247,false,(7727/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,4,8,false⟩) [65,91,28,17,67,73],⟨478,false,(643463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [93,52,26,25,85,39,42],⟨278,true,(24971/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [99,48,41,31,60,97],⟨26,false,(314959/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,4,true⟩) [99,48,41,31,15,20,98],⟨146,true,(210397/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,41,31,37,47,96],⟨469,true,(126553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,82,41,35,32,46,50],⟨368,true,(120983/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [101,56,51,82,34,38,39],⟨256,true,(28911/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),7,4,8,false⟩) [76,83,55,54,74,75],⟨478,false,(619571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [107,7,12],⟨26,true,(75411/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [64,35,104],⟨126,false,(576043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [102,17,28],⟨128,true,(62171/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [106,80,27],⟨138,true,(70799/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [51,104,27],⟨148,true,(396397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,105],⟨249,true,(312553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,106,56],⟨378,true,(306983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [14,28,17,112,65],⟨137,true,(3643/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [15,28,17,113,65],⟨147,true,(2369/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [114,7,40,6,62],⟨245,true,(126611/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,7,8,9⟩)) [46,92,47,115,95],⟨389,true,(158373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [109,28,13,111,8,27,59],⟨267,true,(589/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [48,15,26,30,116,35,100],⟨136,true,(14447/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [30,26,20,120,15,48,63],⟨467,true,(98987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [33,28,22,102,19,115,63],⟨789,true,(152507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [120,17,26],⟨126,true,(3503/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,119],⟨379,true,(81001/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [103,107,12,7,58,110],⟨156,false,(572629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,31,121,124,24,114,47],⟨469,true,(129053/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [64,35,104,124,14,30],⟨236,true,(111807/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [110,120,26,17,24,114,127],⟨479,true,(67133/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [126,52,26,25,111,39,42],⟨278,true,(128381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [99,48,120,128,60,97],⟨26,false,(157469/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,4,true⟩) [99,48,120,128,15,20,117],⟨146,true,(105821/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,120,128,114,47,129],⟨469,true,(133233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,122,120,35,32,46,115],⟨368,true,(15649/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [108,56,51,122,118,38,39],⟨256,true,(117049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),7,4,8,false⟩) [76,123,55,54,74,75],⟨478,false,(309639/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [135,7,12],⟨26,true,(303049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [64,35,132],⟨126,false,(287399/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [130,17,28],⟨128,true,(314381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [134,121,27],⟨138,true,(181331/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,133],⟨249,true,(319233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,134,56],⟨378,true,(38899/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [14,28,17,140,65],⟨137,true,(5877/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [141,7,40,6,62],⟨245,true,(31741/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,7,8,9⟩)) [46,125,47,142,95],⟨389,true,(8041/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [137,28,13,139,8,27,59],⟨267,true,(47381/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [48,15,26,30,143,35,100],⟨136,true,(36163/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [32,132,140,35,139,44,63],⟨468,true,(93943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [30,26,20,146,15,48,63],⟨467,true,(99059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [33,28,22,130,19,142,63],⟨789,true,(38581/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [146,17,26],⟨126,true,(140381/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [148,132,27],⟨148,true,(79717/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,145],⟨379,true,(81241/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [131,135,12,7,58,138],⟨156,false,(286219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [64,35,132,151,14,30],⟨236,true,(55939/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [138,146,26,17,24,141,133],⟨479,true,(136113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,1,4,true⟩) [65,130,28,17,15,152],⟨147,true,(1899/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [154,52,26,25,139,39,42],⟨278,true,(64483/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [99,48,146,155,60,97],⟨26,false,(314929/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,4,true⟩) [99,48,146,155,15,20,157],⟨146,true,(2117/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [99,48,146,155,19,22,29],⟨169,true,(24989/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,146,155,141,47,156],⟨469,true,(16821/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,149,146,35,32,46,142],⟨368,true,(62913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [136,56,148,149,144,38,39],⟨256,true,(117167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),7,4,8,false⟩) [76,150,55,54,74,75],⟨478,false,(619231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [164,7,12],⟨26,true,(303167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [64,35,160],⟨126,false,(28737/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [158,17,28],⟨128,true,(157483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [163,147,27],⟨138,true,(181739/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,162],⟨249,true,(40071/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,163,56],⟨378,true,(155913/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [14,28,17,169,65],⟨137,true,(147039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [170,7,40,6,62],⟨245,true,(254069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,7,8,9⟩)) [46,153,47,171,95],⟨389,true,(80599/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [166,28,13,168,8,27,59],⟨267,true,(23709/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [48,15,26,30,172,35,100],⟨136,true,(144669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [32,160,169,35,168,44,63],⟨468,true,(94097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [30,26,20,175,15,48,63],⟨467,true,(99069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [33,28,22,158,19,171,63],⟨789,true,(30921/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [175,17,26],⟨126,true,(70209/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [177,160,27],⟨148,true,(398797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,174],⟨379,true,(40639/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [159,164,12,7,58,167],⟨156,false,(286213/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [159,164,12,7,4,19,161],⟨159,true,(6259/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [64,35,160,180,14,30],⟨236,true,(6993/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [167,175,26,17,24,170,162],⟨479,true,(136549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,1,4,true⟩) [65,158,28,17,15,181],⟨147,true,(3039/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [183,52,26,25,168,39,42],⟨278,true,(64531/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [99,48,175,185,60,97],⟨26,false,(125971/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,4,true⟩) [99,48,175,185,15,20,187],⟨146,true,(105853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,175,185,170,47,186],⟨469,true,(134847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,178,175,35,32,46,171],⟨368,true,(125921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [165,56,177,178,173,38,39],⟨256,true,(11719/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),7,4,8,false⟩) [76,179,55,54,74,75],⟨478,false,(77403/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [193,7,12],⟨26,true,(30319/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [64,35,190],⟨126,false,(287367/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [188,17,28],⟨128,true,(157531/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [192,176,27],⟨138,true,(36359/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,191],⟨249,true,(320847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,192,56],⟨378,true,(311921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [14,28,17,198,65],⟨137,true,(73527/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [199,7,40,6,62],⟨245,true,(254099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,7,8,9⟩)) [46,182,47,200,95],⟨389,true,(20157/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [195,28,13,197,8,27,59],⟨267,true,(94849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [48,15,26,30,201,35,100],⟨136,true,(144671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [32,190,198,35,197,44,63],⟨468,true,(2353/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [30,26,20,204,15,48,63],⟨467,true,(99071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [33,28,22,188,19,200,63],⟨789,true,(19331/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [204,17,26],⟨126,true,(280849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [206,190,27],⟨148,true,(199413/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,203],⟨379,true,(162567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [189,193,12,7,58,196],⟨156,false,(71553/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [64,35,190,209,14,30],⟨236,true,(11189/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [196,204,26,17,24,199,191],⟨479,true,(427/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,1,4,true⟩) [65,188,28,17,15,210],⟨147,true,(75977/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [212,52,26,25,197,39,42],⟨278,true,(129077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,4,true⟩) [99,48,204,213,15,20,215],⟨146,true,(211707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,9,true⟩) [99,48,204,213,19,22,29],⟨169,true,(124949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,204,213,199,47,214],⟨469,true,(26981/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,207,204,35,32,46,200],⟨368,true,(25187/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [194,56,206,207,202,38,39],⟨256,true,(23439/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,9),7,4,8,false⟩) [76,208,55,54,74,75],⟨478,false,(619223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [221,7,12],⟨26,true,(60639/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [64,35,217],⟨126,false,(574733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [216,17,28],⟨128,true,(315077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [220,205,27],⟨138,true,(181803/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,219],⟨249,true,(64181/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,220,56],⟨378,true,(62387/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [227,7,40,6,62],⟨245,true,(50821/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,4,7,8,9⟩)) [46,211,47,228,95],⟨389,true,(10079/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [223,28,13,225,8,27,59],⟨267,true,(94851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [32,217,226,35,225,44,63],⟨468,true,(94123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [231,17,26],⟨126,true,(280851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [35,231,207],⟨247,true,(143461/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),7,3,9,false⟩) [59,28,89,3,11,22,230],⟨379,true,(162569/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [64,35,217,233,14,30],⟨236,true,(111891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [224,231,26,17,24,227,219],⟨479,true,(136659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,8,false⟩) [212,52,26,25,225,39,42],⟨278,true,(3227/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,231,236,227,47,237],⟨469,true,(67459/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,7),6,3,8,true⟩) [100,207,231,35,32,46,228],⟨368,true,(62969/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,2,5,true⟩) [222,56,232,207,229,38,39],⟨256,true,(29299/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [241,7,12],⟨26,true,(75799/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 7)) [238,17,28],⟨128,true,(7877/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 6)) [240,205,27],⟨138,true,(363609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,239],⟨249,true,(160459/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [48,240,56],⟨378,true,(155969/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [32,217,244,35,243,44,63],⟨468,true,(23531/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,240,5,27,1,42,63],⟨68,true,(93607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [247,217,27],⟨148,true,(398831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [224,231,26,17,24,245,239],⟨479,true,(136663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [99,48,231,236,245,47,250],⟨469,true,(3373/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,43,251],⟨249,true,(8023/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [252,2,24,6,64],⟨49,true,(114219/500000)⟩⟩]

def recordsRootpmmpmpppm : Array Endpoint := recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 177

theorem recordsRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : RecordsHold A recordsRootpmmpmpppm := by
  have hsigns := signsRootpmmpmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpppm_sound S hp) (ancestorsRootpmmpmpppm_sound S hp) seedsRootpmmpmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpppm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmpppm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmpppm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmpppm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmpmpppm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 168) :=
    S.run_area hsigns h5 (ss := (stepsRootpmmpmpppm.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmpppm stepsRootpmmpmpppm 177) :=
    S.run_area hsigns h6 (ss := (stepsRootpmmpmpppm.drop 168).take 9) (by decide +kernel)
  exact h7

def factorsRootpmmpmpppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,6,1),7,2,4,false⟩,58,26,3,13,6,35,15⟩,[((-38758236669/1250000000000),[]),((93/1000),[0,1]),((-93/1000),[0,3]),((416755233/1250000000),[1]),((43118567/250000000),[1,7]),((-216212017/312500000),[1,9]),((-43118567/250000000),[3,7]),((216212017/312500000),[3,9]),((43118567/250000000),[6]),((-216212017/312500000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,64,35,217,233,0,0,6⟩,[((-93/1000),[0,1]),((-280851/1000000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,0,2,false⟩,64,234,215,17,0,0,6⟩,[((-143461/500000),[0,1]),((-93/1000),[1]),((10992998497/12500000000),[1,9])]⟩,
   ⟨.endpoint (2,4,7) true 234,[((-143461/500000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (3,7,8) true 246,[((-155969/500000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,7) false 48,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 244,[((-363609/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 205,[((-144671/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,6) false 217,[((-211707/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,8) true 28,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (5,7,9) true 55,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 53,[((-279/1000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,8,6) [7] true (.standard 0),(1,2,6),(1,2,8),(1,6,8),true,true,false,(2697/5000),224,243⟩,[((-4527171841/25000000000),[]),((-350413/1000000),[0,1]),((7877/25000),[0,6]),((35333/1000000),[0,10]),((-701/3125),[1,7]),((574733/1000000),[1,11]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩]

def polynomialsRootpmmpmpppm : List Polynomial := factorsRootpmmpmpppm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : ∀ p ∈ polynomialsRootpmmpmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpppm_sound S hp) (signsRootpmmpmpppm_sound S hp) (recordsRootpmmpmpppm_sound S hp)
  decide +kernel

def midRootpmmpmpppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((7549/20000),(19669/25000)),((124261/500000),(325967/500000)),((317247/1000000),(177809/250000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmpppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((229101/500000),(19661/25000)),((196371/500000),(87333/125000)),((31567/125000),(576561/1000000)),((33217/100000),(21293/31250)),((209123/250000),1),((105749/1000000),(462437/1000000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootpmmpmpppm : List Cut := [
   ⟨6,11,false,(516151/1000000)⟩,
   ⟨8,7,false,(186639/250000)⟩,
   ⟨4,8,false,(119397/200000)⟩,
   ⟨4,11,false,(23233/50000)⟩,
   ⟨7,7,false,(735089/1000000)⟩,
   ⟨9,9,false,(683599/1000000)⟩,
   ⟨5,7,false,(700257/1000000)⟩,
   ⟨3,8,false,(296259/500000)⟩,
   ⟨11,6,true,(457993/1000000)⟩,
   ⟨12,7,true,(19367/50000)⟩,
   ⟨0,8,false,(577221/1000000)⟩,
   ⟨1,7,true,(196371/500000)⟩,
   ⟨2,9,true,(33217/100000)⟩,
   ⟨10,8,true,(252237/1000000)⟩,
   ⟨9,9,false,(682057/1000000)⟩,
   ⟨5,7,false,(27957/40000)⟩,
   ⟨11,6,true,(114543/250000)⟩,
   ⟨0,8,false,(115337/200000)⟩,
   ⟨4,11,false,(231299/500000)⟩,
   ⟨10,8,true,(63111/250000)⟩,
   ⟨9,9,false,(13629/20000)⟩,
   ⟨5,7,false,(349351/500000)⟩,
   ⟨11,6,true,(229101/500000)⟩,
   ⟨0,8,false,(576573/1000000)⟩,
   ⟨4,11,false,(231241/500000)⟩,
   ⟨10,8,true,(126263/500000)⟩,
   ⟨9,9,false,(681387/1000000)⟩,
   ⟨5,7,false,(87333/125000)⟩,
   ⟨0,8,false,(576561/1000000)⟩,
   ⟨4,11,false,(462437/1000000)⟩,
   ⟨9,9,false,(21293/31250)⟩,
   ⟨10,8,true,(31567/125000)⟩]

theorem midRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : midRootpmmpmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppm) : boxRootpmmpmpppm.Holds x := by
  have hb := midRootpmmpmpppm_sound S hp
  have hf := factorsRootpmmpmpppm_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((229101/500000),(19661/25000)),((196371/500000),(87333/125000)),((31567/125000),(576561/1000000)),((33217/100000),(21293/31250)),((209123/250000),1),((105749/1000000),(462437/1000000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpppm.drop 0).take 32) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
