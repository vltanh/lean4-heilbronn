module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.RootmppmpppmMetric0

/-! Exact signed and affine deductions for rootmppmpppm. -/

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

def pathRootmppmpppmMetric1 : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) true,Bracket.fact (1,3,7) false]

def inputRootmppmpppmMetric1 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(138901/250000)),((105749/1000000),(599997/1000000)),((134643/500000),(43523/62500)),((53111/250000),(680781/1000000)),((94307/250000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : inputRootmppmpppmMetric1.Holds x := by
  apply containsBox_sound (inner := meetBox (boundsList) boxRootmppmpppmMetric0) (by decide +kernel)
  have b₀ := joinBox_sound (S.base_box) (boxRootmppmpppmMetric0_sound S (scope_sound (earlier := pathRootmppmpppmMetric0) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  exact b₀

def traceRootmppmpppmMetric1 : List SignStep := [
   .box (0,6,9) true (42402029121/500000000000),
   .box (0,7,9) true (1069418607/25000000000),
   .box (1,3,5) false (-6061962347/125000000000),
   .box (1,3,6) false (1369303669/31250000000),
   .box (1,4,5) false (-70853802893/1000000000000),
   .box (2,3,5) true (-14633819403/125000000000),
   .box (2,4,5) true (32224546893/1000000000000),
   .box (3,5,9) false (-53162868421/500000000000),
   .box (3,6,9) false (-3359927161/500000000000),
   .box (4,5,8) true (-251307371/6250000000),
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(1,2,8),[6],7,Bracket.fact (8,1,7) false⟩ true (167209533/250000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (292599481/500000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨5,0,1,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,0,4,5,9⟩ (Bracket.fact (7,4,5) true),
   .extreme 0 2 true ⟨(5,7,8),[],0,Bracket.fact (8,5,0) true⟩]

def tableRootmppmpppmMetric1 : List SFact := conclusions (initial ++ pathRootmppmpppmMetric1) traceRootmppmpppmMetric1

theorem signsRootmppmpppmMetric1_checked :
    replaySigns inputRootmppmpppmMetric1 (initial ++ pathRootmppmpppmMetric1) traceRootmppmpppmMetric1 = some tableRootmppmpppmMetric1 := by decide +kernel

theorem signsRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : AllHold (SFact.Holds V) tableRootmppmpppmMetric1 :=
  S.stage_signs hp (inputRootmppmpppmMetric1_sound S hp) signsRootmppmpppmMetric1_checked

def seedsRootmppmpppmMetric1 : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(142141957/500000000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.floor (0,3,9) true,(217916603171/500000000000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,9) true [5],(279/1000)),
   (.cost (0,7,9) true [5],(279/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(5547794107/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.floor (1,3,4) true,(120240409631/1000000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.floor (2,3,9) true,(5630729237/15625000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,7) false .box,(9426397463/12500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(374633661343/500000000000)),
   (.cap (0,3,9) true .box,(46764777163/50000000000)),
   (.cap (0,4,7) false .box,(341759607299/500000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (0,7,9) true .box,(40618204559/50000000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,7) true .box,(8619622463/12500000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (1,3,6) false .box,(333657865357/500000000000)),
   (.cap (1,3,7) false .box,(113954405693/250000000000)),
   (.cap (1,3,9) true .box,(85826267643/250000000000)),
   (.cap (1,4,6) false .box,(2095611473/3125000000)),
   (.cap (1,4,7) false .box,(6299147311/12500000000)),
   (.cap (1,4,9) true .box,(11838069/50000000)),
   (.cap (2,3,4) true .box,(556176187071/1000000000000)),
   (.cap (2,3,5) true .box,(188257822407/250000000000)),
   (.cap (2,3,9) true .box,(82355342211/100000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,9) true .box,(1565055101/2500000000)),
   (.cap (3,4,7) true .box,(2204100647/6250000000)),
   (.cap (3,4,9) true .box,(15992122629/50000000000)),
   (.cap (3,6,9) false .box,(42789682089/62500000000)),
   (.cap (3,7,9) false .box,(241257656491/500000000000)),
   (.cap (4,6,7) true .box,(216657986349/500000000000)),
   (.cap (4,6,9) false .box,(15233892597/25000000000)),
   (.cap (4,7,9) false .box,(22285667817/50000000000)),
   (.cap (6,7,9) true .box,(139235743381/250000000000))]

def ancestorsRootmppmpppmMetric1 : Array Endpoint := #[
   ]

theorem seedsRootmppmpppmMetric1_checked :
    (seedsRootmppmpppmMetric1.all (fun (b,v) => b.check inputRootmppmpppmMetric1 tableRootmppmpppmMetric1 ancestorsRootmppmpppmMetric1 v)) = true := by decide +kernel

def stepsRootmppmpppmMetric1 : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [46,31,14],⟨26,false,(126477/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [47,30,13],⟨25,false,(507439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [55,31,20],⟨167,false,(50357/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [56,32,20],⟨169,false,(399199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [64,28,36],⟨236,false,(70879/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [32,0,20,7,56],⟨26,true,(11677/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [56,76,32,0,7],⟨126,false,(362053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [27,20,32,17,56],⟨236,true,(4189/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,7,9⟩)) [29,13,30,12,77],⟨579,true,(51133/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,6⟩)) [27,15,32,9,47],⟨369,true,(80207/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,16,32,4,21,14,46],⟨169,true,(56251/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [38,0,14,18,10,20,55],⟨46,true,(34339/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [87,23,38,1,14,22,57],⟨47,true,(66309/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 4)) [0,38,18,14,2,31,45],⟨167,true,(127929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [31,46,81],⟨67,false,(103019/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [31,81,14],⟨27,true,(11651/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [46,81,14],⟨267,false,(103019/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,9))) [32,47,81],⟨69,false,(599607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,84],⟨79,true,(144133/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [83,53,20],⟨136,false,(387/625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [31,20,89],⟨127,true,(313929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,86],⟨129,true,(149251/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [41],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [17],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [53,96,23],⟨237,false,(472831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,9⟩)) [7,11,81,13,93],⟨25,true,(68309/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [96,1,23,0,53],⟨17,true,(298557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [35,2,24,8,99],⟨49,true,(77589/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,94,32,102,97,14,46],⟨169,true,(118997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [38,0,14,18,88,20,55],⟨46,true,(142699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,97,94,19,13,96,41],⟨579,true,(21653/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [105,23,38,1,14,22,95],⟨47,true,(71863/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,106],⟨79,true,(58853/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,104],⟨129,true,(304997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,108,32,102,109,14,46],⟨169,true,(30169/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [38,0,14,18,107,20,55],⟨46,true,(144197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,109,108,19,13,96,41],⟨579,true,(109767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [111,23,38,1,14,22,95],⟨47,true,(143951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,112],⟨79,true,(295767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,110],⟨129,true,(76669/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,114,32,102,115,14,46],⟨169,true,(7569/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [38,0,14,18,113,20,55],⟨46,true,(144227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,115,114,19,13,96,41],⟨579,true,(2203/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [117,23,38,1,14,22,95],⟨47,true,(28791/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,118],⟨79,true,(5923/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,116],⟨129,true,(9597/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,120,32,102,121,14,46],⟨169,true,(121213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [38,0,14,18,119,20,55],⟨46,true,(36057/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,121,120,19,13,96,41],⟨579,true,(110247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [123,23,38,1,14,22,95],⟨47,true,(35989/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [45,81,123],⟨246,false,(548379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,124],⟨79,true,(296247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,122],⟨129,true,(307213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [17,24,128,22,54],⟨139,true,(115393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,127,32,102,128,14,46],⟨169,true,(121241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,128,127,19,13,96,41],⟨579,true,(1723/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [1,40,129,125,5,34,49],⟨147,true,(19203/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,131],⟨79,true,(18517/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,130],⟨129,true,(307241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,133,32,102,134,14,46],⟨169,true,(3789/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,134,133,19,13,96,41],⟨579,true,(55139/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,136],⟨79,true,(148139/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,135],⟨129,true,(19203/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [17,24,138,22,54],⟨139,true,(57699/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [27,24,35,138,59],⟨249,true,(90427/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,137,32,102,138,14,46],⟨169,true,(121249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,138,137,19,13,96,41],⟨579,true,(2757/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 4 9)) [140,14,103,31,7,38,45],⟨679,true,(4357/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,142],⟨79,true,(7407/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,141],⟨129,true,(307249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [140,81,32,6,47],⟨246,true,(111811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,144,32,102,145,14,46],⟨169,true,(97/800)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 4 6)) [2,32,123,145,3,140,47],⟨146,true,(137827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [146,45,81],⟨46,false,(145199/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,147],⟨129,true,(1229/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [56,20,147],⟨269,false,(370949/1000000)⟩⟩,
   ⟨.affine ⟨[⟨6093760,.bound 32⟩,
      ⟨6130334,.bound 34⟩,
      ⟨6773844,.bound 35⟩,
      ⟨12453498,.bound 38⟩,
      ⟨14453329,.bound 20⟩,
      ⟨4559207,.bound 23⟩,
      ⟨5143884,.bound 14⟩,
      ⟨1108872,.relation (.fan (0,2,4) 6) false⟩,
      ⟨9139132,.relation (.fan (1,2,3) 7) true⟩,
      ⟨4736240,.relation (.fan (1,2,7) 6) true⟩,
      ⟨6447192,.relation (.fan (1,2,9) 6) true⟩,
      ⟨255408,.relation (.fan (1,3,8) 7) false⟩,
      ⟨605460,.relation (.fan (2,3,9) 7) true⟩,
      ⟨698309,.relation (.affine (0,1,2,3)) false⟩,
      ⟨353669,.relation (.affine (0,1,2,4)) true⟩,
      ⟨866574,.relation (.affine (0,1,2,7)) true⟩,
      ⟨1431614,.relation (.affine (0,1,3,4)) false⟩,
      ⟨762390,.relation (.affine (0,1,4,9)) true⟩,
      ⟨1664816,.relation (.affine (0,2,3,9)) true⟩,
      ⟨1996381,.relation (.affine (0,2,7,9)) false⟩,
      ⟨1664816,.relation (.affine (0,3,4,9)) true⟩,
      ⟨3606114,.relation (.affine (0,4,6,7)) true⟩,
      ⟨743159,.relation (.affine (0,4,6,9)) false⟩,
      ⟨3606114,.relation (.affine (0,4,7,9)) true⟩,
      ⟨743159,.relation (.affine (0,6,7,9)) false⟩,
      ⟨255408,.relation (.affine (1,2,3,8)) true⟩,
      ⟨1802516,.relation (.affine (1,2,3,9)) false⟩,
      ⟨255408,.relation (.affine (1,2,4,8)) false⟩,
      ⟨2113668,.relation (.affine (1,2,4,9)) true⟩,
      ⟨5269465,.relation (.affine (1,2,7,9)) true⟩,
      ⟨4835333,.relation (.affine (1,3,4,7)) true⟩,
      ⟨255408,.relation (.affine (1,4,6,7)) true⟩,
      ⟨255408,.relation (.affine (1,4,6,8)) false⟩,
      ⟨5269465,.relation (.affine (1,4,7,9)) false⟩,
      ⟨255408,.relation (.affine (1,6,7,8)) false⟩,
      ⟨743159,.relation (.affine (2,3,4,6)) true⟩,
      ⟨743159,.relation (.affine (2,3,6,9)) true⟩,
      ⟨255408,.relation (.affine (2,3,7,8)) false⟩,
      ⟨255408,.relation (.affine (2,4,6,8)) true⟩,
      ⟨255408,.relation (.affine (2,6,7,8)) true⟩,
      ⟨3878544,.relation (.affine (2,6,7,9)) true⟩,
      ⟨743159,.relation (.affine (3,4,6,9)) true⟩,
      ⟨605460,.relation (.affine (3,4,7,9)) false⟩,
      ⟨253871,.relation (.contact 0) true⟩,
      ⟨966507,.relation (.contact 1) true⟩,
      ⟨8418829,.relation (.anchorQuad false) true⟩,
      ⟨9317998,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,144⟩,⟨(-1),32,102⟩,⟨1,147,46⟩,⟨(-1),150,14⟩]⟩,
      ⟨2507559,.envelope (.plucker ⟨4,0,1,3,9⟩) false [⟨1,99,103⟩,⟨(-1),35,2⟩,⟨(-1),24,8⟩]⟩,
      ⟨7990958,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,140,99⟩,⟨(-1),25,24⟩,⟨(-1),35,18⟩]⟩,
      ⟨7414416,.envelope (.plucker ⟨4,1,3,7,9⟩) false [⟨1,40,99⟩,⟨(-1),34,24⟩,⟨(-1),35,132⟩]⟩,
      ⟨18861103,.envelope (.plucker ⟨6,0,2,4,7⟩) true [⟨1,31,149⟩,⟨(-1),146,14⟩,⟨(-1),38,81⟩]⟩,
      ⟨5385524,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,38⟩,⟨(-1),18,14⟩,⟨1,45,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨3565210,.envelope (.six 6 7 0 2 4 9) true [⟨1,45,143⟩,⟨(-1),140,14⟩,⟨(-1),103,31⟩,⟨(-1),7,38⟩]⟩,
      ⟨6340547,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,5⟩,⟨(-1),24,1⟩]⟩,
      ⟨733660,.envelope (.plucker ⟨2,0,1,4,6⟩) true [⟨1,54,81⟩,⟨(-1),146,0⟩,⟨(-1),20,6⟩]⟩,
      ⟨451998,.envelope (.plucker ⟨1,0,2,3,4⟩) true [⟨(-1),54,42⟩,⟨1,53,2⟩,⟨1,99,0⟩]⟩],[((330824978533308229645005003/125000000000000000000),[]),((-264443/500000),[269]),((39/125),[347]),((-193508581/12500000000),[349]),((2669/6250),[467]),((6407/12500),[126]),((223750951/390625000),[67]),((409523/500000),[24]),((-16169/25000),[246]),((-448009549/625000000),[26]),((-421/1000),[46]),((-59859957/250000000),[123]),((-10000000),[237]),((-1),[127]),((147368383/125000000),[267]),((-39741/250000),[167]),((593/500),[129]),((336683309/12500000000),[169]),(1,[239]),((-30113/50000),[12]),((388926497/6250000000),[13]),((-84226632279/250000000000),[14]),((-5267/12500),[124]),((103/400),[27]),((93/500),[17]),((-987/1000),[34]),((517181/500000),[134]),((-119/250),[49]),((31435391843/1000000000000),[19]),((-331744269119/500000000000),[149]),((47/100),[29]),((93/500),[79]),((37/125),[479]),((-28281/100000),[679]),((-240969521/500000000),[139]),((309/500),[249]),((-86/125),[147]),((-47/500),[234])],[32,151,34,68,35,69,38,72,20,82,14,90,6,45,146,126,81,76,123,149,17,53,96,55,31,92,89,78,150,56,147,79,27,65,0,41,1,42,2,98,18,54,91,46,102,43,8,48,22,99,103,51,5,44,24,62,7,47,144,52,40,74,143,75,139,59,140,66,132,61,25,63]⟩,⟨237,false,(264661/1000000)⟩⟩,
   ⟨.affine ⟨[⟨14023393,.bound 32⟩,
      ⟨12873117,.bound 35⟩,
      ⟨2562814,.bound 38⟩,
      ⟨18308577,.bound 20⟩,
      ⟨2870318,.bound 23⟩,
      ⟨5511563,.bound 14⟩,
      ⟨1353012,.relation (.fan (1,2,3) 6) false⟩,
      ⟨5735407,.relation (.fan (1,2,3) 7) true⟩,
      ⟨1353012,.relation (.fan (1,2,4) 6) true⟩,
      ⟨7500290,.relation (.fan (1,2,7) 6) true⟩,
      ⟨6209871,.relation (.fan (1,2,9) 6) true⟩,
      ⟨3910040,.relation (.fan (2,3,9) 7) false⟩,
      ⟨1947042,.relation (.fan (2,4,5) 6) true⟩,
      ⟨1947042,.relation (.fan (2,5,7) 6) true⟩,
      ⟨47066,.relation (.affine (0,1,2,4)) false⟩,
      ⟨87758,.relation (.affine (0,1,2,6)) true⟩,
      ⟨2534006,.relation (.affine (0,1,2,7)) false⟩,
      ⟨1653804,.relation (.affine (0,1,2,9)) true⟩,
      ⟨671696,.relation (.affine (0,1,3,4)) true⟩,
      ⟨1000600,.relation (.affine (0,1,3,9)) false⟩,
      ⟨1947042,.relation (.affine (0,1,4,7)) true⟩,
      ⟨87758,.relation (.affine (0,1,6,9)) true⟩,
      ⟨223395,.relation (.affine (0,2,3,8)) true⟩,
      ⟨1430408,.relation (.affine (0,2,7,9)) true⟩,
      ⟨223395,.relation (.affine (0,2,8,9)) true⟩,
      ⟨671696,.relation (.affine (0,3,4,9)) false⟩,
      ⟨223395,.relation (.affine (0,3,8,9)) false⟩,
      ⟨1353012,.relation (.affine (0,4,6,9)) true⟩,
      ⟨2024708,.relation (.affine (0,4,7,9)) false⟩,
      ⟨1440771,.relation (.affine (0,6,7,9)) true⟩,
      ⟨5143226,.relation (.affine (1,2,3,4)) false⟩,
      ⟨1947042,.relation (.affine (1,2,4,5)) true⟩,
      ⟨4739524,.relation (.affine (1,2,4,9)) true⟩,
      ⟨1947042,.relation (.affine (1,2,5,7)) true⟩,
      ⟨1353012,.relation (.affine (1,3,4,6)) false⟩,
      ⟨3809817,.relation (.affine (1,3,4,9)) true⟩,
      ⟨1947042,.relation (.affine (1,4,5,7)) false⟩,
      ⟨3055496,.relation (.affine (2,3,4,9)) false⟩,
      ⟨698128,.relation (.affine (2,3,6,9)) false⟩,
      ⟨223395,.relation (.affine (2,3,8,9)) true⟩,
      ⟨1440771,.relation (.affine (2,6,7,9)) false⟩,
      ⟨1353012,.relation (.affine (3,4,6,9)) false⟩,
      ⟨2024708,.relation (.affine (3,4,7,9)) true⟩,
      ⟨1947042,.relation (.affine (4,5,6,7)) true⟩,
      ⟨892603,.relation (.contact 0) true⟩,
      ⟨223395,.relation (.contact 1) true⟩,
      ⟨272795,.relation (.anchorQuad false) true⟩,
      ⟨2716616,.envelope (.plucker ⟨3,1,2,7,9⟩) true [⟨(-1),37,17⟩,⟨1,26,59⟩,⟨1,65,23⟩]⟩,
      ⟨9101837,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,144⟩,⟨(-1),32,102⟩,⟨1,147,46⟩,⟨(-1),150,14⟩]⟩,
      ⟨835124,.envelope (.six 1 2 0 4 6 7) false [⟨1,123,55⟩,⟨(-1),38,0⟩,⟨(-1),14,18⟩,⟨(-1),125,20⟩]⟩,
      ⟨943637,.envelope (.six 3 9 0 2 4 6) false [⟨(-1),6,85⟩,⟨1,146,49⟩,⟨1,123,65⟩,⟨(-1),81,35⟩]⟩,
      ⟨2065469,.envelope (.plucker ⟨1,0,2,3,7⟩) true [⟨1,17,43⟩,⟨(-1),96,1⟩,⟨(-1),23,0⟩]⟩,
      ⟨11170544,.envelope (.plucker ⟨2,1,6,7,9⟩) true [⟨1,31,56⟩,⟨(-1),33,20⟩,⟨(-1),32,96⟩]⟩,
      ⟨2917447,.envelope (.plucker ⟨3,1,2,4,7⟩) false [⟨(-1),34,17⟩,⟨1,63,23⟩,⟨1,26,99⟩]⟩,
      ⟨25366158,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,140,99⟩,⟨(-1),25,24⟩,⟨(-1),35,18⟩]⟩,
      ⟨96051,.envelope (.plucker ⟨9,1,2,3,4⟩) false [⟨1,140,59⟩,⟨(-1),27,24⟩,⟨(-1),35,150⟩]⟩,
      ⟨7041767,.envelope (.six 2 6 1 3 4 9) true [⟨(-1),22,32⟩,⟨(-1),35,20⟩,⟨(-1),24,83⟩,⟨1,59,146⟩]⟩,
      ⟨8528494,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,38⟩,⟨(-1),18,14⟩,⟨1,45,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨6162336,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,5⟩,⟨(-1),24,1⟩]⟩],[((-48088151631577996097811621/7812500000000000000),[]),((-805191057977/1000000000000),[269]),((4135597047/6250000000),[349]),((60119/125000),[467]),((-4686/15625),[126]),((-275483492503/1000000000000),[137]),((3755637937/6250000000),[67]),((8504005147/12500000000),[123]),((-331/1000),[236]),((-5325092989/31250000000),[237]),((-25429/31250),[127]),((1250000104/125),[124]),((-791242901/3906250000),[246]),((24732453/250000000),[267]),((117433/500000),[167]),((1/125),[129]),((-9363285633/25000000000),[169]),((105559/250000),[239]),((51/125),[279]),((62/125),[379]),((-91/1000),[12]),((15401/125000),[24]),((-5833059561/7812500000),[14]),((-241/1000),[26]),((-211/800),[27]),((129/200),[17]),(1,[29]),((6096129437/31250000000),[19]),((-865701/1000000),[13]),((32733/250000),[134]),((-3393/1000000),[39]),((-62118237/125000000),[139]),((-133/250),[47]),((-1),[69]),((159/1000),[79]),((-23223715297/100000000000),[46]),((-123/1000),[234]),((349907719177/500000000000),[149]),((-214166622207/250000000000),[249]),((-39/500),[369]),((-109/500),[347])],[32,151,35,69,38,72,20,82,23,58,14,90,17,53,83,80,26,100,96,55,146,126,31,92,89,78,150,56,147,79,27,65,33,67,37,71,0,41,6,45,2,98,81,76,91,46,102,43,7,47,5,44,1,42,22,99,9,49,139,59,125,50,15,93,144,52,123,149,25,63,24,62,140,66,85,70,34,68]⟩,⟨124,true,(76941/125000)⟩⟩,
   ⟨.affine ⟨[⟨14023393,.bound 32⟩,
      ⟨12873117,.bound 35⟩,
      ⟨2562814,.bound 38⟩,
      ⟨18486468,.bound 20⟩,
      ⟨2870318,.bound 23⟩,
      ⟨5511563,.bound 14⟩,
      ⟨1649037,.relation (.fan (0,2,9) 6) false⟩,
      ⟨10158350,.relation (.fan (1,2,4) 6) true⟩,
      ⟨2034756,.relation (.fan (1,2,7) 6) true⟩,
      ⟨3166091,.relation (.fan (1,2,9) 6) true⟩,
      ⟨1825367,.relation (.fan (2,3,9) 7) true⟩,
      ⟨1561279,.relation (.affine (0,1,2,6)) false⟩,
      ⟨721769,.relation (.affine (0,1,2,7)) true⟩,
      ⟨328904,.relation (.affine (0,1,3,4)) false⟩,
      ⟨993507,.relation (.affine (0,1,4,6)) true⟩,
      ⟨1308734,.relation (.affine (0,1,6,7)) false⟩,
      ⟨740962,.relation (.affine (0,1,6,9)) true⟩,
      ⟨328904,.relation (.affine (0,2,3,4)) true⟩,
      ⟨105509,.relation (.affine (0,2,3,9)) false⟩,
      ⟨281839,.relation (.affine (0,2,4,9)) true⟩,
      ⟨1825367,.relation (.affine (0,2,7,9)) false⟩,
      ⟨359505,.relation (.affine (0,4,6,9)) true⟩,
      ⟨77667,.relation (.affine (0,4,7,9)) false⟩,
      ⟨2749504,.relation (.affine (0,6,7,9)) true⟩,
      ⟨2310687,.relation (.affine (1,2,3,9)) true⟩,
      ⟨654884,.relation (.affine (1,3,4,6)) true⟩,
      ⟨1947042,.relation (.affine (1,3,4,7)) false⟩,
      ⟨676655,.relation (.affine (1,3,4,9)) true⟩,
      ⟨654884,.relation (.affine (1,3,6,9)) true⟩,
      ⟨3788365,.relation (.affine (1,3,7,9)) true⟩,
      ⟨1947042,.relation (.affine (1,4,6,7)) false⟩,
      ⟨7872686,.relation (.affine (1,4,6,9)) false⟩,
      ⟨3788365,.relation (.affine (1,6,7,9)) false⟩,
      ⟨654884,.relation (.affine (2,3,4,6)) false⟩,
      ⟨7513180,.relation (.affine (2,4,6,9)) true⟩,
      ⟨77667,.relation (.affine (3,4,7,9)) true⟩,
      ⟨892603,.relation (.contact 0) true⟩,
      ⟨223395,.relation (.contact 1) true⟩,
      ⟨3344314,.relation (.anchorQuad false) true⟩,
      ⟨6928481,.relation (.anchorQuad true) true⟩,
      ⟨2716616,.envelope (.plucker ⟨3,1,2,7,9⟩) true [⟨(-1),37,17⟩,⟨1,26,59⟩,⟨1,65,23⟩]⟩,
      ⟨9101838,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,144⟩,⟨(-1),32,102⟩,⟨1,147,46⟩,⟨(-1),150,14⟩]⟩,
      ⟨835125,.envelope (.six 1 2 0 4 6 7) false [⟨1,123,55⟩,⟨(-1),38,0⟩,⟨(-1),14,18⟩,⟨(-1),125,20⟩]⟩,
      ⟨943637,.envelope (.six 3 9 0 2 4 6) false [⟨(-1),6,85⟩,⟨1,146,49⟩,⟨1,123,65⟩,⟨(-1),81,35⟩]⟩,
      ⟨2065469,.envelope (.plucker ⟨1,0,2,3,7⟩) true [⟨1,17,43⟩,⟨(-1),96,1⟩,⟨(-1),23,0⟩]⟩,
      ⟨2917447,.envelope (.plucker ⟨3,1,2,4,7⟩) false [⟨(-1),34,17⟩,⟨1,63,23⟩,⟨1,26,99⟩]⟩,
      ⟨25366158,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,140,99⟩,⟨(-1),25,24⟩,⟨(-1),35,18⟩]⟩,
      ⟨11170543,.envelope (.plucker ⟨6,1,2,7,9⟩) false [⟨1,31,79⟩,⟨(-1),32,89⟩,⟨(-1),20,143⟩]⟩,
      ⟨96051,.envelope (.plucker ⟨9,1,2,3,4⟩) false [⟨1,140,59⟩,⟨(-1),27,24⟩,⟨(-1),35,150⟩]⟩,
      ⟨7041767,.envelope (.six 2 6 1 3 4 9) true [⟨(-1),22,32⟩,⟨(-1),35,20⟩,⟨(-1),24,83⟩,⟨1,59,146⟩]⟩,
      ⟨8528493,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,38⟩,⟨(-1),18,14⟩,⟨1,45,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨6162336,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,5⟩,⟨(-1),24,1⟩]⟩],[((3754606014362595257465813/976562500000000000),[]),((208180942023/1000000000000),[269]),((-2114402953/6250000000),[349]),((60119/125000),[467]),((91117/200000),[126]),((-275483492503/1000000000000),[137]),((-4414674563/6250000000),[67]),((-241/1000),[26]),((-21/125),[124]),((-791242901/3906250000),[246]),(1,[146]),((-31/400),[127]),((112247699/500000000),[267]),((-143573/1000000),[167]),((323/1000),[129]),((-2295299971/12500000000),[169]),((105559/250000),[239]),((-5325092989/31250000000),[237]),((-63/125),[379]),((-91/1000),[12]),((-57/400),[27]),((-56/125),[17]),((-865701/1000000),[13]),((2706002939/7812500000),[14]),((-217267/250000),[134]),((45733264407/100000000000),[46]),((6096129437/31250000000),[19]),((995279/1000000),[24]),((-9999999123/1000),[234]),((-3393/1000000),[39]),(1,[49]),((35833377793/250000000000),[249]),((-467/500),[79]),((-1),[469]),((3/8),[47]),((501/1000),[679]),((-3995994853/12500000000),[123]),((-62118237/125000000),[139]),((391/500),[347]),((349907719177/500000000000),[149]),((-39/500),[369]),((-331/1000),[236])],[32,151,35,69,38,72,20,82,23,58,14,90,81,76,18,54,146,126,148,60,96,55,31,92,89,78,150,56,147,79,27,65,26,100,37,71,0,41,91,46,102,43,1,42,2,98,22,99,123,149,5,44,6,45,9,49,103,51,140,66,144,52,39,73,125,50,143,75,17,53,139,59,34,68,24,62,85,70,83,80]⟩,⟨234,false,(48059/125000)⟩⟩,
   ⟨.affine ⟨[⟨65720168,.bound 32⟩,
      ⟨75276114,.bound 35⟩,
      ⟨28453886,.bound 38⟩,
      ⟨66610251,.bound 20⟩,
      ⟨32622260,.bound 23⟩,
      ⟨55813337,.bound 14⟩,
      ⟨2024735,.relation (.fan (0,2,4) 6) true⟩,
      ⟨8994315,.relation (.fan (0,6,9) 5) true⟩,
      ⟨8994315,.relation (.fan (0,7,9) 5) false⟩,
      ⟨21724294,.relation (.fan (1,2,3) 7) false⟩,
      ⟨49704855,.relation (.fan (1,2,4) 6) true⟩,
      ⟨21920901,.relation (.fan (1,2,7) 6) false⟩,
      ⟨31739772,.relation (.fan (2,3,9) 7) true⟩,
      ⟨8994315,.relation (.fan (2,5,9) 6) true⟩,
      ⟨4232926,.relation (.affine (0,1,2,6)) false⟩,
      ⟨549810,.relation (.affine (0,1,3,4)) false⟩,
      ⟨19422022,.relation (.affine (0,1,4,9)) true⟩,
      ⟨4232926,.relation (.affine (0,1,6,7)) false⟩,
      ⟨9565889,.relation (.affine (0,1,7,9)) false⟩,
      ⟨4714401,.relation (.affine (0,2,3,4)) true⟩,
      ⟨8994315,.relation (.affine (0,2,5,6)) false⟩,
      ⟨8994315,.relation (.affine (0,2,5,7)) true⟩,
      ⟨6021029,.relation (.affine (0,2,7,9)) false⟩,
      ⟨31218110,.relation (.affine (0,4,6,9)) true⟩,
      ⟨4114269,.relation (.affine (0,4,7,9)) false⟩,
      ⟨40212425,.relation (.affine (0,6,7,9)) true⟩,
      ⟨26907272,.relation (.affine (1,2,3,4)) false⟩,
      ⟨44955892,.relation (.affine (1,2,3,9)) true⟩,
      ⟨56472815,.relation (.affine (1,2,4,9)) false⟩,
      ⟨68258709,.relation (.affine (1,3,7,9)) true⟩,
      ⟨64020502,.relation (.affine (1,4,6,7)) false⟩,
      ⟨85684353,.relation (.affine (1,4,6,9)) false⟩,
      ⟨77824598,.relation (.affine (1,4,7,9)) false⟩,
      ⟨13216120,.relation (.affine (2,3,4,6)) false⟩,
      ⟨13216120,.relation (.affine (2,3,6,9)) false⟩,
      ⟨67682364,.relation (.affine (2,4,6,9)) true⟩,
      ⟨8994315,.relation (.affine (2,5,7,9)) true⟩,
      ⟨16724428,.relation (.affine (2,6,7,9)) true⟩,
      ⟨13216120,.relation (.affine (3,4,6,9)) false⟩,
      ⟨36518937,.relation (.affine (3,4,7,9)) true⟩,
      ⟨9870719,.relation (.contact 0) true⟩,
      ⟨4714401,.relation (.contact 1) true⟩,
      ⟨6783926,.relation (.anchorQuad true) true⟩,
      ⟨123837886,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,144⟩,⟨(-1),32,102⟩,⟨1,147,46⟩,⟨(-1),150,14⟩]⟩,
      ⟨44239453,.envelope (.six 1 2 0 4 6 7) false [⟨1,123,55⟩,⟨(-1),38,0⟩,⟨(-1),14,18⟩,⟨(-1),125,20⟩]⟩,
      ⟨8910607,.envelope (.plucker ⟨1,0,2,3,7⟩) true [⟨1,17,43⟩,⟨(-1),96,1⟩,⟨(-1),23,0⟩]⟩,
      ⟨32730319,.envelope (.plucker ⟨3,1,2,4,7⟩) false [⟨(-1),34,17⟩,⟨1,63,23⟩,⟨1,26,99⟩]⟩,
      ⟨44780545,.envelope (.plucker ⟨4,0,1,3,9⟩) false [⟨1,99,103⟩,⟨(-1),35,2⟩,⟨(-1),24,8⟩]⟩,
      ⟨56309075,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,140,99⟩,⟨(-1),25,24⟩,⟨(-1),35,18⟩]⟩,
      ⟨148431142,.envelope (.plucker ⟨4,1,3,7,9⟩) false [⟨1,40,99⟩,⟨(-1),34,24⟩,⟨(-1),35,132⟩]⟩,
      ⟨29426387,.envelope (.plucker ⟨6,0,2,4,7⟩) true [⟨1,31,149⟩,⟨(-1),146,14⟩,⟨(-1),38,81⟩]⟩,
      ⟨43057761,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,38⟩,⟨(-1),18,14⟩,⟨1,45,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨64742243,.envelope (.six 6 7 0 2 4 9) true [⟨1,45,143⟩,⟨(-1),140,14⟩,⟨(-1),103,31⟩,⟨(-1),7,38⟩]⟩,
      ⟨81970229,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,5⟩,⟨(-1),24,1⟩]⟩],[((-3821190286437695614807358379/125000000000000000000),[]),((-365251/500000),[269]),((-14808203/250000000),[349]),((-42511/125000),[467]),((-140037/250000),[126]),((-90014494351/1000000000000),[137]),((3769897301/6250000000),[67]),((7859/62500),[24]),((9/1000),[246]),((9/1000),[26]),((-4782867261/12500000000),[46]),((-199/500),[79]),((2381090041/12500000000),[123]),((-193/500),[237]),((-107679/250000),[127]),((1123/1000),[124]),(100000000,[146]),((127320723/500000000),[267]),((-723921/1000000),[167]),((-353/1000),[12]),((-241903/1000000),[13]),((63/200),[34]),((198412000247/250000000000),[14]),((-28097/50000),[134]),((-829/1000),[49]),((-912506875499/1000000000000),[19]),((1570906129/8000000000),[149]),((43/50),[17]),((173/250),[234]),((-129/400),[27]),((401/1000),[29]),(1,[469]),((-129/1000),[47]),((-137/250),[479]),((441677/1000000),[679]),((265798153/500000000),[139]),((-199/500),[129]),((-649/1000),[249]),((-103/500),[147]),((1832944613/12500000000),[169]),((-74/125),[347])],[32,151,35,69,38,72,20,82,23,58,14,90,6,45,146,126,81,76,123,149,144,52,17,53,26,100,96,55,18,54,31,92,89,78,0,41,1,42,8,48,2,98,22,99,103,51,5,44,24,62,102,43,25,63,91,46,7,47,39,73,125,50,40,74,143,75,139,59,150,56,140,66,132,61,147,79,34,68]⟩,⟨146,true,(61139/200000)⟩⟩]

def recordsRootmppmpppmMetric1 : Array Endpoint := recordsThrough seedsRootmppmpppmMetric1 stepsRootmppmpppmMetric1 80

theorem recordsRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : RecordsHold A recordsRootmppmpppmMetric1 := by
  have hsigns := signsRootmppmpppmMetric1_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpppmMetric1_sound S hp) records_empty seedsRootmppmpppmMetric1_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric1 stepsRootmppmpppmMetric1 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpppmMetric1.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric1 stepsRootmppmpppmMetric1 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmpppmMetric1.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric1 stepsRootmppmpppmMetric1 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmpppmMetric1.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric1 stepsRootmppmpppmMetric1 80) :=
    S.run_area hsigns h2 (ss := (stepsRootmppmpppmMetric1.drop 72).take 8) (by decide +kernel)
  exact h3

def factorsRootmppmpppmMetric1 : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 154,[((-76941/125000),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,7) true 152,[((264661/1000000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,5,7) false 29,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,9) false 30,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,2,4) true 153,[((-76941/125000),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,4,6) false 155,[((-61139/200000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,5) true 101,[((-68309/500000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 12,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 13,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,5,6) false 11,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩]

def polynomialsRootmppmpppmMetric1 : List Polynomial := factorsRootmppmpppmMetric1.map PhysicalFactor.polynomial

theorem factorsRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : ∀ p ∈ polynomialsRootmppmpppmMetric1, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpppmMetric1_sound S hp) (signsRootmppmpppmMetric1_sound S hp) (recordsRootmppmpppmMetric1_sound S hp)
  decide +kernel

def midRootmppmpppmMetric1 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(138901/250000)),((105749/1000000),(599997/1000000)),((134643/500000),(43523/62500)),((53111/250000),(680781/1000000)),((94307/250000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootmppmpppmMetric1 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(78421/125000)),((29597/62500),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootmppmpppmMetric1 : List Cut := [
   ⟨0,3,true,(224139/500000)⟩,
   ⟨4,3,true,(499163/1000000)⟩,
   ⟨6,5,true,(77673/500000)⟩,
   ⟨7,6,true,(317131/1000000)⟩,
   ⟨5,7,false,(78421/125000)⟩,
   ⟨1,8,true,(29597/62500)⟩,
   ⟨9,4,true,(109421/1000000)⟩,
   ⟨3,4,false,(33411/62500)⟩,
   ⟨2,4,false,(20817/40000)⟩,
   ⟨8,5,true,(40653/250000)⟩,
   ⟨10,5,true,(166931/1000000)⟩,
   ⟨9,4,true,(55323/500000)⟩,
   ⟨2,4,false,(260049/500000)⟩,
   ⟨10,5,true,(33461/200000)⟩,
   ⟨9,4,true,(22137/200000)⟩,
   ⟨2,4,false,(520087/1000000)⟩,
   ⟨10,5,true,(167317/1000000)⟩]

theorem midRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : midRootmppmpppmMetric1.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpppmMetric1))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpppmMetric1_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric1) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpppmMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric1) : boxRootmppmpppmMetric1.Holds x := by
  have hb := midRootmppmpppmMetric1_sound S hp
  have hf := factorsRootmppmpppmMetric1_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(78421/125000)),((29597/62500),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpppmMetric1.drop 0).take 17) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
