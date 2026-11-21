module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmp

/-! Exact signed and affine deductions for rootpppmmpp. -/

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

def pathRootpppmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) true,Bracket.fact (5,6,7) true]

def inputRootpppmmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(88557/200000)),((4519/20000),(599997/1000000)),((543111/1000000),(171459/200000)),((37733/200000),(735119/1000000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(28389/50000)),((10571/100000),(284719/1000000)),((417837/500000),1)]

theorem inputRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : inputRootpppmmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmpp) (by decide +kernel) hp))) (boxRootpppmmp_sound S (scope_sound (earlier := pathRootpppmmp) (later := pathRootpppmmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmpp : List SignStep := [
   .box (0,5,8) false (226045639/2500000000),
   .box (0,5,9) true (82491447303/1000000000000),
   .box (0,6,9) true (-244561395253/1000000000000),
   .box (0,7,9) true (41987709799/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (-5196166979/40000000000),
   .box (2,4,5) true (-757/40000),
   .box (3,5,9) false (-15302198761/200000000000),
   .box (4,5,8) true (-148750701/2500000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (5,3,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(5,6,9),[7],3,Bracket.fact (6,9,3) false⟩ true (117687743963/200000000000) .box,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,6,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,3,4,7,9⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,2,3,6,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (6921894029/10000000000) .box,
   .plucker ⟨3,0,2,5,7⟩ (Bracket.fact (3,0,7) false)]

def tableRootpppmmpp : List SFact := conclusions (initial ++ pathRootpppmmpp) traceRootpppmmpp

theorem signsRootpppmmpp_checked :
    replaySigns inputRootpppmmpp (initial ++ pathRootpppmmpp) traceRootpppmmpp = some tableRootpppmmpp := by decide +kernel

theorem signsRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : AllHold (SFact.Holds V) tableRootpppmmpp :=
  S.stage_signs hp (inputRootpppmmpp_sound S hp) signsRootpppmmpp_checked

def seedsRootpppmmpp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(20194595177/100000000000)),
   (.floor (0,2,5) true,(208646749/2000000000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.floor (0,8,9) true,(3388658373/7812500000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,5,9) false [7],(279/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95376382023/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (2,3,5) true .box,(188257822407/250000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,6,9) true .box,(164321841/250000000)),
   (.cap (3,5,9) false .box,(1384450349/2000000000))]

def ancestorsRootpppmmpp : Array Endpoint := #[
   ]

theorem seedsRootpppmmpp_checked :
    (seedsRootpppmmpp.all (fun (b,v) => b.check inputRootpppmmpp tableRootpppmmpp ancestorsRootpppmmpp v)) = true := by decide +kernel

def stepsRootpppmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,4,9) 5)) [35,7,8],⟨459,false,(58773/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,17,21],⟨369,false,(95897/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,7,9⟩)) [18,5,22,3,38],⟨27,true,(148481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [20,11,16,12,36],⟨259,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,26,37],⟨369,true,(60083/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,5,9⟩)) [17,28,21,24,43],⟨256,true,(27057/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [20,2,13,5,34],⟨129,true,(105293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,48,39],⟨139,true,(12009/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [20,15,45,49,41],⟨129,true,(107513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,46,40],⟨379,true,(28799/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [3,15,20,1,6,11,33],⟨135,true,(33627/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [31,3,10,17,9,19,38],⟨68,true,(14523/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [49,4,6,11,2,16,32],⟨259,true,(14281/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,47,24],⟨235,true,(73557/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,46],⟨269,false,(638319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [51,25,29],⟨359,true,(75299/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [55,21,17,54,38],⟨256,true,(21777/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,57,37],⟨369,true,(122907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,50,39],⟨139,true,(96339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [20,15,54,60,41],⟨129,true,(54569/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,59,56],⟨379,true,(119019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [60,4,6,11,2,55,32],⟨259,true,(11589/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,58,24],⟨235,true,(58977/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,59],⟨269,false,(317789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [62,25,29],⟨359,true,(305019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [64,21,17,63,38],⟨256,true,(683/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,66,37],⟨369,true,(123379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,61,39],⟨139,true,(48267/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [20,15,63,69,41],⟨129,true,(109399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,68,65],⟨379,true,(119601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [69,4,6,11,2,64,32],⟨259,true,(57991/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,67,24],⟨235,true,(3691/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,68],⟨269,false,(317553/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [71,25,29],⟨359,true,(305601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [73,21,17,72,38],⟨256,true,(5471/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,75,37],⟨369,true,(123451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,70,39],⟨139,true,(48283/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [20,15,72,78,41],⟨129,true,(54709/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,77,74],⟨379,true,(119701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [78,4,6,11,2,73,32],⟨259,true,(29007/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,22,78,44,2,18,34],⟨127,true,(46871/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,76,24],⟨235,true,(14771/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,77],⟨269,false,(317517/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [80,25,29],⟨359,true,(305701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [83,21,17,81,38],⟨256,true,(10947/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,85,37],⟨369,true,(123463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,79,39],⟨139,true,(12071/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [20,15,81,88,41],⟨129,true,(6839/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,87,84],⟨379,true,(29929/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [88,4,6,11,2,83,32],⟨259,true,(116043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,86,24],⟨235,true,(29547/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,87],⟨269,false,(317511/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [90,25,29],⟨359,true,(76429/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [92,21,17,91,38],⟨256,true,(6843/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,94,37],⟨369,true,(24693/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [20,14,23,89,39],⟨139,true,(96569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [20,30,22,96,93],⟨379,true,(119719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [97,4,6,11,2,92,32],⟨259,true,(7253/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,95,24],⟨235,true,(4617/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [98,25,29],⟨359,true,(305719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [100,21,17,99,38],⟨256,true,(21899/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [20,24,17,101,37],⟨369,true,(61733/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [97,4,6,11,2,100,32],⟨259,true,(2321/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,102,24],⟨235,true,(59099/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,17,103],⟨269,false,(635019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [105,21,17,104,38],⟨256,true,(109497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 9)) [97,4,6,11,2,105,32],⟨259,true,(116051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,107,24],⟨235,true,(295497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [109,21,17,108,38],⟨256,true,(54749/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,110,24],⟨235,true,(147749/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [111,21,17,108,38],⟨256,true,(109499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [17,112,24],⟨235,true,(295499/1000000)⟩⟩]

def recordsRootpppmmpp : Array Endpoint := recordsThrough seedsRootpppmmpp stepsRootpppmmpp 72

theorem recordsRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : RecordsHold A recordsRootpppmmpp := by
  have hsigns := signsRootpppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmpp_sound S hp) records_empty seedsRootpppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmpp stepsRootpppmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmpp stepsRootpppmmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmpp stepsRootpppmmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmpp.drop 48).take 24) (by decide +kernel)
  exact h2

def factorsRootpppmmpp : List PhysicalFactor := [
   ⟨.endpoint (3,7,8) true 27,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 24,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,4,5) true 7,[((-93/1000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,5,9) true 8,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,8) false 53,[((-14523/100000),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,6,9) true 9,[((-347/500),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,7,9) true 29,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpppmmpp : List Polynomial := factorsRootpppmmpp.map PhysicalFactor.polynomial

theorem factorsRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : ∀ p ∈ polynomialsRootpppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmpp_sound S hp) (signsRootpppmmpp_sound S hp) (recordsRootpppmmpp_sound S hp)
  decide +kernel

def midRootpppmmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(88557/200000)),((4519/20000),(599997/1000000)),((543111/1000000),(171459/200000)),((37733/200000),(735119/1000000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(28389/50000)),((10571/100000),(284719/1000000)),((417837/500000),1)]

def boxRootpppmmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)]

def cutsRootpppmmpp : List Cut := [
   ⟨0,8,false,(31977/50000)⟩,
   ⟨0,11,false,(26693/50000)⟩,
   ⟨1,7,false,(182781/250000)⟩,
   ⟨2,4,false,(217331/500000)⟩,
   ⟨3,4,true,(23377/200000)⟩,
   ⟨5,6,true,(713943/1000000)⟩,
   ⟨4,7,true,(27591/125000)⟩,
   ⟨6,8,true,(13213/62500)⟩,
   ⟨0,11,false,(131491/250000)⟩,
   ⟨1,7,false,(729243/1000000)⟩,
   ⟨2,5,true,(238657/1000000)⟩,
   ⟨3,4,true,(29557/250000)⟩,
   ⟨5,6,true,(717333/1000000)⟩,
   ⟨5,13,true,(41837/50000)⟩,
   ⟨4,7,true,(221087/1000000)⟩,
   ⟨6,8,true,(42771/200000)⟩,
   ⟨0,11,false,(524863/1000000)⟩,
   ⟨1,7,false,(364507/500000)⟩,
   ⟨2,5,true,(30023/125000)⟩,
   ⟨3,4,true,(118389/1000000)⟩,
   ⟨5,6,true,(717371/1000000)⟩,
   ⟨5,13,true,(52299/62500)⟩,
   ⟨6,8,true,(214149/1000000)⟩,
   ⟨0,11,false,(52473/100000)⟩,
   ⟨1,7,false,(364493/500000)⟩,
   ⟨2,5,true,(240367/1000000)⟩,
   ⟨3,4,true,(118409/1000000)⟩,
   ⟨6,8,true,(42837/200000)⟩,
   ⟨0,11,false,(262357/500000)⟩,
   ⟨2,5,true,(24039/100000)⟩]

theorem midRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : midRootpppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpp) : boxRootpppmmpp.Holds x := by
  have hb := midRootpppmmpp_sound S hp
  have hf := factorsRootpppmmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((118409/1000000),(217331/500000)),((24039/100000),(599997/1000000)),((717371/1000000),(171459/200000)),((221087/1000000),(364493/500000)),((42837/200000),(31977/50000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(262357/500000)),((10571/100000),(284719/1000000)),((52299/62500),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmpp.drop 0).take 30) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
