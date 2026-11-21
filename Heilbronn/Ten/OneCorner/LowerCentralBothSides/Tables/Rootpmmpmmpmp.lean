module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmpm

/-! Exact signed and affine deductions for rootpmmpmmpmp. -/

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

def pathRootpmmpmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true]

def inputRootpmmpmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((327541/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(571181/1000000)),((317247/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmp) : inputRootpmmpmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmp) (by decide +kernel) hp))) (boxRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpmp : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (42310892743/500000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (3,7,9) false (3371117681/40000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (17449415969/200000000000),
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (646641822871/1000000000000) .box,
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,3,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,3,5) false),
   .plucker ⟨6,2,3,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨7,0,1,3,8⟩ (Bracket.fact (7,0,8) true),
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩]

def tableRootpmmpmmpmp : List SFact := conclusions (initial ++ pathRootpmmpmmpmp) traceRootpmmpmmpmp

theorem signsRootpmmpmmpmp_checked :
    replaySigns inputRootpmmpmmpmp (initial ++ pathRootpmmpmmpmp) traceRootpmmpmmpmp = some tableRootpmmpmmpmp := by decide +kernel

theorem signsRootpmmpmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmp) : AllHold (SFact.Holds V) tableRootpmmpmmpmp :=
  S.stage_signs hp (inputRootpmmpmmpmp_sound S hp) signsRootpmmpmmpmp_checked

def seedsRootpmmpmmpmp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [6,7],(347/500)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨129,true,(295989/1000000)⟩ 1,(295989/1000000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) false [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨237,true,(106821/500000)⟩ 2,(106821/500000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 3,(123477/1000000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨357,true,(78343/500000)⟩ 4,(78343/500000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,9) false [6],(279/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.ancestor ⟨137,false,(20973/40000)⟩ 5,(20973/40000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨179,false,(74379/250000)⟩ 6,(74379/250000)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 7,(117539/200000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (3,5,9) false .box,(785266397867/1000000000000))]

def ancestorsRootpmmpmmpmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsRootpmmpmmpm 90,
   recordAt recordsRootpmmpmmpm 85,
   recordAt recordsGlobalFinal 132,
   recordAt recordsRootpmmpmmpm 77,
   recordAt recordsRootpmmpmmpm 83,
   recordAt recordsRootpmmpmmpm 41,
   recordAt recordsRootpmmpmmpm 39]

theorem seedsRootpmmpmmpmp_checked :
    (seedsRootpmmpmmpmp.all (fun (b,v) => b.check inputRootpmmpmmpmp tableRootpmmpmmpmp ancestorsRootpmmpmmpmp v)) = true := by decide +kernel

theorem ancestorsRootpmmpmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmp) : RecordsHold A ancestorsRootpmmpmmpmp := by
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 90
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 85
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 132
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 77
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 83
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 41
  · exact S.area_record (recordsRootpmmpmmpm_sound S (scope_sound (earlier := pathRootpmmpmmpm) (later := pathRootpmmpmmpmp) (by decide +kernel) hp)) 39

def stepsRootpmmpmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [35,16,7],⟨16,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [39,12,17],⟨237,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [40,27,16],⟨156,false,(588011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [40,17,19],⟨357,false,(402011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [7,1,0,9,49],⟨37,true,(53363/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,7⟩)) [12,15,11,17,39],⟨157,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [14,20,15,18,43],⟨139,true,(64969/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [29,0,16,53,41],⟨36,true,(5681/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [28,16,29,15,41],⟨356,true,(75443/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,3⟩)) [11,6,15,2,36],⟨235,true,(67417/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,3⟩)) [11,6,15,2,46],⟨15,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,53,17,4,50],⟨17,true,(3457/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [31,54,17,32,52],⟨179,true,(67963/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [22,32,24,31,52],⟨279,true,(56983/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [31,2,62,6,23,8,50],⟨59,true,(31571/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [3,55,26,0,5,16,39],⟨69,true,(154197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [24,55,32,10,25,17,40],⟨279,true,(143507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 3 6 7)) [56,54,29,59,9,15,51],⟨37,true,(154303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 7 9)) [12,30,65,16,13,29,45],⟨236,true,(166451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 5)) [15,9,6,21,59,29,35],⟨567,true,(96359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [16,56,35],⟨16,false,(128947/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [58,2,6],⟨23,true,(160417/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [54,21,68],⟨156,true,(58443/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [61,54,32],⟨159,true,(165891/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [67,26,30],⟨239,true,(352451/1000000)⟩⟩,
   ⟨.support (.pentagon (5,3,4,9,1) true) [15,44],⟨359,true,(11437/31250)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [70],⟨12,true,(160417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,2,true⟩) [35,17,66,60,34,37],⟨27,false,(132083/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [69,21,9,60,70,10,67],⟨237,true,(16551/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [69,21,9,60,6,15,57],⟨357,true,(19521/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,6,9,false⟩) [76,24,8,2,64,26,33],⟨569,true,(25943/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [38,25,63,2,35,39,55],⟨135,false,(386493/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [39,77,17,12,35,70],⟨37,false,(203007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,2,true⟩) [80,57,71,16,39,11],⟨126,false,(590997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,3,false⟩) [80,78,54,17,80],⟨137,false,(11873/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,9,true⟩) [80,78,54,17,55,72],⟨179,true,(68521/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,5,false⟩) [80,78,54,17,80],⟨357,false,(39113/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,3,false⟩) [83,29,21,16,10,77],⟨236,true,(187757/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,3,false⟩) [44,32,84,54,80,55],⟨137,false,(86447/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,3,false⟩) [44,32,84,54,10,58,73],⟨237,true,(288677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,3,5,true⟩) [44,32,84,54,15,74],⟨357,true,(105669/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,3,9,true⟩) [44,32,84,54,42,48],⟨379,false,(563749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [47,30,26,86,24,89,32],⟨567,true,(52923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,7),6,0,2,false⟩) [90,33,30,29,70,4,5],⟨26,true,(60343/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [84,54,32],⟨159,true,(166449/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [86,26,30],⟨239,true,(373757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [14,93,15,18,43],⟨139,true,(34631/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [29,0,16,66,87],⟨36,true,(182521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [88,16,29,10,87],⟨236,true,(211433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [89,16,29,15,87],⟨356,true,(194793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,66,17,4,50],⟨17,true,(45391/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [29,99,17,9,81],⟨167,true,(21099/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [31,54,17,32,85],⟨179,true,(139707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [31,2,65,6,94,8,50],⟨59,true,(145841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [96,12,29,75,9,10,82],⟨37,true,(188417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [92,95,26,0,5,16,39],⟨69,true,(160497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [24,95,32,10,25,17,80],⟨279,true,(14473/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [16,96,35],⟨16,false,(604239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [29,16,100],⟨137,true,(58299/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [54,100,91],⟨156,true,(314197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [101,54,32],⟨159,true,(335563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [98,30,79],⟨359,true,(78313/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [35,107,103,99,35],⟨17,false,(49981/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,2,true⟩) [35,107,103,99,34,37],⟨27,false,(16167/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [106,100,9,99,70,10,97],⟨237,true,(152403/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [106,100,9,99,6,15,98],⟨357,true,(27011/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,6,9,false⟩) [112,24,8,2,104,26,33],⟨569,true,(105133/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [38,25,102,2,35,39,95],⟨135,false,(386039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [39,113,107,12,35,70],⟨37,false,(194481/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,5,false⟩) [39,113,107,12,11,15],⟨157,true,(104177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [39,113,107,12,39],⟨237,false,(99053/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,2,true⟩) [116,98,108,16,39,11],⟨126,false,(270313/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,9,true⟩) [116,114,118,107,95,109],⟨179,true,(145381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,5,false⟩) [116,114,118,107,116],⟨357,false,(188203/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,1,false⟩) [87,29,100,16,35,111],⟨16,false,(146803/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,3,false⟩) [87,29,100,16,10,113],⟨236,true,(214903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,3,5,true⟩) [87,29,100,16,15,114],⟨356,true,(39163/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,3,false⟩) [44,32,121,118,116,95],⟨137,false,(21369/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,3,5,true⟩) [44,32,121,118,15,110],⟨357,true,(4357/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,3,9,true⟩) [44,32,121,118,42,48],⟨379,false,(140401/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,7),6,0,2,false⟩) [128,33,30,29,70,4,5],⟨26,true,(150901/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [121,118,32],⟨159,true,(171279/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [124,26,30],⟨239,true,(400903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [125,30,115],⟨359,true,(98487/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [14,130,15,18,43],⟨139,true,(70031/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [29,0,16,103,126],⟨36,true,(96009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [113,16,29,10,126],⟨236,true,(43469/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [127,16,29,15,126],⟨356,true,(198423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,2,3,7,9⟩)) [58,32,24,132,122],⟨259,true,(16331/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,103,107,4,119],⟨17,true,(199589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [29,138,107,9,117],⟨167,true,(117417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [31,118,107,32,122],⟨179,true,(74619/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [31,2,105,6,131,8,119],⟨59,true,(4839/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [134,12,29,75,9,10,120],⟨37,true,(103803/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [129,133,26,0,5,16,39],⟨69,true,(80519/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [29,16,139],⟨137,true,(303417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [140,118,32],⟨159,true,(69283/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [35,144,142,138,35],⟨17,false,(368737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,2,true⟩) [35,144,142,138,34,37],⟨27,false,(506859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [123,139,9,138,70,10,135],⟨237,true,(39191/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [123,139,9,138,6,15,136],⟨357,true,(14001/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,6,9,false⟩) [147,24,8,2,143,26,33],⟨569,true,(105483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [38,137,141,2,35,39,133],⟨135,false,(154383/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,3,true⟩) [39,148,144,12,35,70],⟨37,false,(93173/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,5,false⟩) [39,148,144,12,11,15],⟨157,true,(105437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [39,148,144,12,39],⟨237,false,(483343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,9,true⟩) [151,149,153,144,133,145],⟨179,true,(4853/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,5,false⟩) [151,149,153,144,151],⟨357,false,(363061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,1,false⟩) [126,29,139,16,35,146],⟨16,false,(577119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,3,false⟩) [126,29,139,16,10,148],⟨236,true,(219243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,7,false⟩) [126,29,139,16,12,154],⟨267,false,(252751/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,3,5,true⟩) [126,29,139,16,15,149],⟨356,true,(49941/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,3,false⟩) [44,32,155,153,151,133],⟨137,false,(6634/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,5,true⟩) [44,32,155,153,44],⟨157,false,(11761/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [148,12,144],⟨123,true,(141989/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [155,153,32],⟨159,true,(353733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [158,26,30],⟨239,true,(405243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [160,30,150],⟨359,true,(398247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [14,164,15,18,43],⟨139,true,(70921/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [148,16,29,163,161],⟨236,true,(224183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [149,16,29,15,161],⟨356,true,(50271/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,2,3,7,9⟩)) [58,32,24,166,156],⟨259,true,(136551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,142,144,4,154],⟨17,true,(107543/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [29,171,144,9,152],⟨167,true,(25877/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [148,9,29,4,159],⟨37,true,(218021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,5⟩)) [154,162,149,12,144],⟨257,false,(306043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [31,153,144,32,156],⟨179,true,(79373/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,5,9⟩)) [148,32,24,31,156],⟨279,true,(151779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [31,2,176,6,165,8,154],⟨59,true,(80429/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [29,16,172],⟨137,true,(63077/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [175,153,32],⟨159,true,(357183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,7))) [154,174,149],⟨235,false,(56537/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [35,178,173,171,35],⟨17,false,(173177/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,3,true⟩) [35,178,173,171,35],⟨37,false,(349289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [157,172,9,171,70,163,168],⟨237,true,(324129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [157,172,9,171,6,15,169],⟨357,true,(23013/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [38,170,177,2,35,39,167],⟨135,false,(771727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,5,false⟩) [39,183,178,12,11,15],⟨157,true,(53351/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [39,183,178,12,39],⟨237,false,(3771/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,9,true⟩) [185,184,186,178,167,179],⟨179,true,(165583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,3,5,false⟩) [185,184,186,178,185],⟨357,false,(8741/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,0,1,false⟩) [161,29,172,16,35,181],⟨16,false,(285109/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,7,false⟩) [161,29,172,16,12,187],⟨267,false,(244503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,3,false⟩) [44,32,188,186,185,167],⟨137,false,(421687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [183,12,178],⟨123,true,(366257/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [188,186,32],⟨159,true,(73057/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,3,4,5,9⟩)) [14,194,15,18,43],⟨139,true,(71841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [183,16,29,193,192],⟨236,true,(116517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [184,16,29,15,192],⟨356,true,(20381/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,3⟩)) [11,6,15,2,180],⟨15,true,(8091/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,173,178,4,187],⟨17,true,(114843/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [187,181,12,173,178],⟨27,false,(113343/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [29,199,178,9,182],⟨167,true,(145127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [183,9,29,4,191],⟨37,true,(7169/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,5⟩)) [24,178,184,12,187],⟨157,true,(107627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,5,9⟩)) [31,203,178,32,189],⟨179,true,(169771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [12,200,181],⟨12,false,(353363/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [201,199,9],⟨16,true,(467813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,7))) [187,200,202],⟨23,false,(695339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [29,16,201],⟨137,true,(331127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [204,203,32],⟨159,true,(185199/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,false⟩) [205,11,2,198,70,193],⟨235,true,(34653/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,1,false⟩) [35,208,202,199,35],⟨17,false,(12769/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,3,true⟩) [35,208,202,199,35],⟨37,false,(318947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [190,201,9,199,70,193,196],⟨237,true,(336843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,5,true⟩) [190,201,9,199,6,15,197],⟨357,true,(47131/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,3,false⟩) [207,210,6,2,35,39],⟨135,false,(152419/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,5,false⟩) [39,213,208,12,11,15],⟨157,true,(54183/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [39,213,208,12,39],⟨237,false,(455633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,3,false⟩) [215,214,216,208,215],⟨137,false,(209037/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,1,9,true⟩) [215,214,216,208,195,209],⟨179,true,(181367/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,7,3),6,2,7,false⟩) [218,29,201,16,12,217],⟨267,false,(58059/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,3,false⟩) [44,32,219,216,215,195],⟨137,false,(41251/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,7) 6)) [221,29,16],⟨167,false,(22651/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,7⟩)) [29,206,16,9,222],⟨36,true,(230257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,202,208,4,211],⟨237,true,(71247/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,3⟩)) [12,202,208,4,217],⟨17,true,(49917/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,6⟩)) [29,225,208,9,212],⟨167,true,(84663/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [224,9,29,4,220],⟨37,true,(127191/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [227,35,225],⟨137,false,(375793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [226,225,9],⟨16,true,(511911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,7,false⟩) [35,16,223,229,227,228],⟨367,false,(5657/62500)⟩⟩]

def recordsRootpmmpmmpmp : Array Endpoint := recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 182

theorem recordsRootpmmpmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmp) : RecordsHold A recordsRootpmmpmmpmp := by
  have hsigns := signsRootpmmpmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpmp_sound S hp) (ancestorsRootpmmpmmpmp_sound S hp) seedsRootpmmpmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmpmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmmpmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmmpmp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmpmmpmp.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 168) :=
    S.run_area hsigns h5 (ss := (stepsRootpmmpmmpmp.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmpmp stepsRootpmmpmmpmp 182) :=
    S.run_area hsigns h6 (ss := (stepsRootpmmpmmpmp.drop 168).take 14) (by decide +kernel)
  exact h7

def endRootpmmpmmpmp : ScalarEnd := .interval 29 230

theorem terminalRootpmmpmmpmp_checked : endRootpmmpmmpmp.check tableRootpmmpmmpmp recordsRootpmmpmmpmp = true := by decide +kernel

theorem caseRootpmmpmmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmp) : False :=
  S.scalar_end (signsRootpmmpmmpmp_sound S hp) (recordsRootpmmpmmpmp_sound S hp) terminalRootpmmpmmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
