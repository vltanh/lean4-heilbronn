module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.RootmppmpppmMetric1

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

def pathRootmppmpppmMetric2 : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) true,Bracket.fact (1,3,7) false]

def inputRootmppmpppmMetric2 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(78421/125000)),((29597/62500),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : inputRootmppmpppmMetric2.Holds x := by
  apply containsBox_sound (inner := meetBox (boundsList) boxRootmppmpppmMetric1) (by decide +kernel)
  have b₀ := joinBox_sound (S.base_box) (boxRootmppmpppmMetric1_sound S (scope_sound (earlier := pathRootmppmpppmMetric1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  exact b₀

def traceRootmppmpppmMetric2 : List SignStep := [
   .box (0,6,9) true (10226344293/500000000000),
   .box (0,7,9) true (-472514643/12500000000),
   .box (1,3,5) false (-25702377089/500000000000),
   .box (1,3,6) false (-299852581/31250000000),
   .box (1,4,5) false (-80792429489/1000000000000),
   .box (2,3,5) true (-78825052911/500000000000),
   .box (2,4,5) true (-57011384511/1000000000000),
   .box (2,5,7) false (18237315351/200000000000),
   .box (3,5,9) false (-113896841821/1000000000000),
   .box (3,6,9) false (-13621641523/250000000000),
   .box (4,5,8) true (-116221304063/1000000000000),
   .box (4,6,8) true (50651188527/1000000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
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

def tableRootmppmpppmMetric2 : List SFact := conclusions (initial ++ pathRootmppmpppmMetric2) traceRootmppmpppmMetric2

theorem signsRootmppmpppmMetric2_checked :
    replaySigns inputRootmppmpppmMetric2 (initial ++ pathRootmppmpppmMetric2) traceRootmppmpppmMetric2 = some tableRootmppmpppmMetric2 := by decide +kernel

theorem signsRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : AllHold (SFact.Holds V) tableRootmppmpppmMetric2 :=
  S.stage_signs hp (inputRootmppmpppmMetric2_sound S hp) signsRootmppmpppmMetric2_checked

def seedsRootmppmpppmMetric2 : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(173209561/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.floor (0,1,7) false,(10270159/31250000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,9) true [5],(279/1000)),
   (.cost (0,7,9) true [5],(279/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(6532377511/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.floor (1,3,4) true,(120240499163/1000000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.floor (2,3,9) true,(5630729237/15625000000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,7) false .box,(9426397463/12500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(347232661339/500000000000)),
   (.cap (0,4,7) false .box,(322781419727/500000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (0,7,9) true .box,(40618204559/50000000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,7) true .box,(8619622463/12500000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (1,3,6) false .box,(667315682869/1000000000000)),
   (.cap (1,3,7) false .box,(28488595403/62500000000)),
   (.cap (1,3,9) true .box,(85826267643/250000000000)),
   (.cap (1,4,5) false .box,(430678833/625000000)),
   (.cap (1,4,6) false .box,(2095611473/3125000000)),
   (.cap (1,4,7) false .box,(6299147311/12500000000)),
   (.cap (1,4,9) true .box,(11838069/50000000)),
   (.cap (1,5,9) true .box,(199515357273/500000000000)),
   (.cap (2,3,4) true .box,(477409604283/1000000000000)),
   (.cap (2,3,7) true .box,(451935313593/1000000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,7) true .box,(37305727639/125000000000)),
   (.cap (3,4,9) true .box,(15992122629/50000000000)),
   (.cap (3,7,9) false .box,(235466609449/500000000000)),
   (.cap (4,5,6) true .box,(133052065891/250000000000)),
   (.cap (4,6,7) true .box,(12088082461/31250000000)),
   (.cap (4,6,9) false .box,(15233892597/25000000000)),
   (.cap (4,7,9) false .box,(22285667817/50000000000)),
   (.cap (6,7,9) true .box,(136685126431/250000000000))]

def ancestorsRootmppmpppmMetric2 : Array Endpoint := #[
   ]

theorem seedsRootmppmpppmMetric2_checked :
    (seedsRootmppmpppmMetric2.all (fun (b,v) => b.check inputRootmppmpppmMetric2 tableRootmppmpppmMetric2 ancestorsRootmppmpppmMetric2 v)) = true := by decide +kernel

def stepsRootmppmpppmMetric2 : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [47,31,14],⟨26,false,(126477/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [48,30,13],⟨25,false,(507439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [55,31,20],⟨167,false,(50357/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [56,32,20],⟨169,false,(399199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [32,0,20,8,56],⟨26,true,(11677/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [56,76,32,0,8],⟨126,false,(362053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [28,20,32,17,56],⟨236,true,(4189/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,7,9⟩)) [29,13,30,12,77],⟨579,true,(51133/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,16,32,5,21,14,47],⟨169,true,(59587/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [37,0,14,18,10,20,55],⟨46,true,(147979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 4 5 6 7)) [40,18,37,19,36,20,55],⟨456,true,(19113/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [80,23,31,1,14,17,47],⟨136,true,(105837/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [85,23,37,1,14,22,57],⟨47,true,(134099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 4)) [0,37,18,14,2,31,46],⟨167,true,(142829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [31,47,80],⟨67,false,(103019/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [31,80,14],⟨27,true,(11651/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [47,80,14],⟨267,false,(103019/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,9))) [32,48,80],⟨69,false,(599607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [13,11,93],⟨569,false,(413607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,83],⟨79,true,(144133/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [82,53,20],⟨136,false,(387/625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [31,20,89],⟨127,true,(328829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,84],⟨129,true,(152587/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [42],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [17],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [18,23,97,22,53],⟨147,true,(20037/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [34,2,24,9,100],⟨49,true,(174063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [26,24,34,18,100],⟨249,true,(195467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,95,32,5,98,14,47],⟨169,true,(61969/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [37,0,14,18,88,20,55],⟨46,true,(76761/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,98,95,19,13,97,42],⟨579,true,(55429/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [105,23,37,1,14,22,96],⟨47,true,(145351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 4 9)) [7,25,103,3,102,19,48],⟨145,true,(112467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 2 4 9)) [103,14,102,31,8,37,46],⟨679,true,(112467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,106],⟨79,true,(148429/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,104],⟨129,true,(154969/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [103,80,32,7,48],⟨246,true,(22983/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,110,32,5,111,14,47],⟨169,true,(125733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [37,0,14,18,107,20,55],⟨46,true,(155039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,111,110,19,13,97,42],⟨579,true,(7029/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [114,23,37,1,14,22,96],⟨47,true,(145579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [112,46,80],⟨46,false,(144423/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,115],⟨79,true,(9327/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,113],⟨129,true,(311733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,118,32,5,119,14,47],⟨169,true,(12619/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [37,0,14,18,116,20,55],⟨46,true,(15507/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,119,118,19,13,97,42],⟨579,true,(112873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [121,23,37,1,14,22,96],⟨47,true,(9099/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,122],⟨79,true,(298873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,120],⟨129,true,(31219/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,124,32,5,125,14,47],⟨169,true,(126307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [37,0,14,18,123,20,55],⟨46,true,(155071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,125,124,19,13,97,42],⟨579,true,(112977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [46,80,127],⟨246,false,(8399/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,128],⟨79,true,(298977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,126],⟨129,true,(312307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,130,32,5,131,14,47],⟨169,true,(1974/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,131,130,19,13,97,42],⟨579,true,(113003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,133],⟨79,true,(299003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,132],⟨129,true,(19521/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,134,32,5,135,14,47],⟨169,true,(15793/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,135,134,19,13,97,42],⟨579,true,(11301/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,137],⟨79,true,(29901/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,136],⟨129,true,(39043/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 6 9)) [20,138,32,5,139,14,47],⟨169,true,(63173/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 5 7 9)) [12,139,138,19,13,97,42],⟨579,true,(28253/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 4 6)) [2,32,127,139,4,103,48],⟨146,true,(3843/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [12,13,141],⟨79,true,(74753/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [32,20,140],⟨129,true,(156173/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [56,20,140],⟨269,false,(365853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [17,24,144,22,54],⟨139,true,(23219/200000)⟩⟩,
   ⟨.affine ⟨[⟨5796861,.bound 32⟩,
      ⟨3615521,.bound 33⟩,
      ⟨8196278,.bound 34⟩,
      ⟨11099086,.bound 37⟩,
      ⟨13401928,.bound 20⟩,
      ⟨600265,.bound 23⟩,
      ⟨5095941,.bound 14⟩,
      ⟨1161371,.relation (.fan (0,1,6) 5) true⟩,
      ⟨1161371,.relation (.fan (0,1,8) 5) false⟩,
      ⟨1543152,.relation (.fan (0,2,4) 6) false⟩,
      ⟨1161371,.relation (.fan (0,6,9) 5) true⟩,
      ⟨1161371,.relation (.fan (0,7,9) 5) false⟩,
      ⟨5161625,.relation (.fan (1,2,3) 7) true⟩,
      ⟨164152,.relation (.fan (1,2,4) 6) false⟩,
      ⟨5251473,.relation (.fan (1,2,7) 6) true⟩,
      ⟨5867972,.relation (.fan (1,2,9) 6) true⟩,
      ⟨1161371,.relation (.fan (1,3,8) 7) false⟩,
      ⟨3370553,.relation (.fan (2,3,9) 7) true⟩,
      ⟨385999,.relation (.affine (0,1,2,3)) true⟩,
      ⟨89244,.relation (.affine (0,1,2,6)) false⟩,
      ⟨89848,.relation (.affine (0,1,2,7)) true⟩,
      ⟨124785,.relation (.affine (0,1,3,4)) true⟩,
      ⟨1161371,.relation (.affine (0,1,3,8)) false⟩,
      ⟨749661,.relation (.affine (0,1,3,9)) true⟩,
      ⟨1250615,.relation (.affine (0,1,4,6)) true⟩,
      ⟨698873,.relation (.affine (0,1,4,7)) true⟩,
      ⟨411710,.relation (.affine (0,2,3,9)) true⟩,
      ⟨898142,.relation (.affine (0,2,4,9)) true⟩,
      ⟨1161371,.relation (.affine (0,2,7,8)) false⟩,
      ⟨1161371,.relation (.affine (0,2,8,9)) false⟩,
      ⟨1161371,.relation (.affine (0,3,8,9)) true⟩,
      ⟨2648964,.relation (.affine (0,4,6,7)) true⟩,
      ⟨649123,.relation (.affine (0,4,6,9)) false⟩,
      ⟨1950091,.relation (.affine (0,4,7,9)) true⟩,
      ⟨1161371,.relation (.affine (0,5,7,8)) true⟩,
      ⟨3553420,.relation (.affine (1,2,3,4)) true⟩,
      ⟨4772801,.relation (.affine (1,2,4,8)) true⟩,
      ⟨4772801,.relation (.affine (1,2,8,9)) true⟩,
      ⟨2113640,.relation (.affine (1,3,4,7)) true⟩,
      ⟨898932,.relation (.affine (1,3,4,9)) true⟩,
      ⟨1414768,.relation (.affine (1,4,6,7)) true⟩,
      ⟨4772801,.relation (.affine (1,4,8,9)) false⟩,
      ⟨1161371,.relation (.affine (1,5,6,7)) false⟩,
      ⟨1161371,.relation (.affine (1,5,7,8)) false⟩,
      ⟨4120214,.relation (.affine (2,3,4,9)) true⟩,
      ⟨1161371,.relation (.affine (2,3,7,8)) false⟩,
      ⟨1161371,.relation (.affine (2,3,8,9)) false⟩,
      ⟨4772801,.relation (.affine (2,4,5,8)) false⟩,
      ⟨4772801,.relation (.affine (2,4,5,9)) true⟩,
      ⟨4772801,.relation (.affine (2,5,8,9)) true⟩,
      ⟨3370553,.relation (.affine (2,6,7,9)) true⟩,
      ⟨472646,.relation (.affine (3,4,7,9)) false⟩,
      ⟨4772801,.relation (.affine (4,5,8,9)) false⟩,
      ⟨1161371,.relation (.affine (5,6,7,9)) false⟩,
      ⟨176105,.relation (.contact 0) true⟩,
      ⟨797709,.relation (.contact 1) true⟩,
      ⟨8256061,.relation (.anchorQuad false) true⟩,
      ⟨6234681,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,6⟩,⟨(-1),24,1⟩]⟩,
      ⟨18358111,.envelope (.plucker ⟨6,0,2,4,7⟩) true [⟨1,31,117⟩,⟨(-1),112,14⟩,⟨(-1),37,80⟩]⟩,
      ⟨738110,.envelope (.six 1 3 0 2 6 9) true [⟨1,80,59⟩,⟨(-1),32,1⟩,⟨(-1),15,17⟩,⟨1,48,87⟩]⟩,
      ⟨3295173,.envelope (.six 3 7 1 2 4 9) false [⟨1,54,35⟩,⟨(-1),103,23⟩,⟨(-1),24,27⟩,⟨(-1),144,33⟩]⟩,
      ⟨383779,.envelope (.plucker ⟨1,0,2,3,4⟩) true [⟨(-1),18,1⟩,⟨1,53,2⟩,⟨1,100,0⟩]⟩,
      ⟨1341778,.envelope (.plucker ⟨4,0,1,3,9⟩) false [⟨1,100,102⟩,⟨(-1),34,2⟩,⟨(-1),24,9⟩]⟩,
      ⟨6094566,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,103,100⟩,⟨(-1),26,24⟩,⟨(-1),34,18⟩]⟩,
      ⟨6979812,.envelope (.six 1 3 4 6 7 9) false [⟨(-1),37,146⟩,⟨1,109,100⟩,⟨(-1),39,87⟩,⟨1,73,23⟩]⟩,
      ⟨83417,.envelope (.six 6 7 0 2 4 9) true [⟨1,46,109⟩,⟨(-1),103,14⟩,⟨(-1),102,31⟩,⟨(-1),8,37⟩]⟩,
      ⟨5683255,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,37⟩,⟨(-1),18,14⟩,⟨1,46,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨8480863,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,143⟩,⟨(-1),32,5⟩,⟨1,140,47⟩,⟨(-1),144,14⟩]⟩],[((316592417770757399453323137/125000000000000000000),[]),((-9592217/31250000),[269]),((447071/500000),[347]),((-84047919/3125000000),[349]),((-183959/125000),[467]),((-201839/250000),[126]),((-2041130809/6250000000),[137]),((992489339/2500000000),[67]),((144067/500000),[24]),((-323/1000),[246]),((14565997473/25000000000),[26]),((323/1000),[46]),((-17/50),[69]),((-259/1000),[79]),((347111019/500000000),[123]),((-10000000089/1000),[237]),((11/100),[124]),((-1),[146]),((-16066111/100000000),[267]),((18789/200000),[167]),((-87/250),[129]),((2562431333/25000000000),[169]),((-5663645019/12500000000),[379]),((-341/1000),[12]),((3653705931/12500000000),[13]),((58299/500000),[27]),((741/1000),[17]),((-177/500),[34]),((-80400929617/250000000000),[14]),((21906/15625),[134]),((-155562072003/1000000000000),[19]),((-115254959/500000000),[139]),(1,[147]),((-4243/50000),[29]),((287/1000),[49]),((-337/500),[249]),((-121/250),[469]),((34339/125000),[479]),((-319/500),[234]),((479516504237/500000000000),[149]),((635063/1000000),[679]),((20429/100000),[136])],[32,145,33,68,34,69,37,72,20,81,23,58,14,90,7,46,112,129,80,76,127,117,15,93,143,52,17,53,18,54,142,61,31,92,89,78,144,56,140,79,35,70,0,42,1,43,91,47,5,44,9,49,2,99,22,100,6,45,146,59,101,62,8,48,102,51,103,67,38,73,39,74,26,65,24,63,109,75,87,96]⟩,⟨237,false,(10131/40000)⟩⟩,
   ⟨.affine ⟨[⟨69647341,.bound 32⟩,
      ⟨90086016,.bound 34⟩,
      ⟨28617311,.bound 37⟩,
      ⟨68171978,.bound 20⟩,
      ⟨36208336,.bound 23⟩,
      ⟨65107211,.bound 14⟩,
      ⟨14328714,.relation (.fan (0,1,6) 5) true⟩,
      ⟨71744305,.relation (.fan (0,2,4) 6) true⟩,
      ⟨75789684,.relation (.fan (0,2,9) 6) false⟩,
      ⟨14328714,.relation (.fan (0,6,9) 5) true⟩,
      ⟨15773534,.relation (.fan (1,2,3) 7) true⟩,
      ⟨76744306,.relation (.fan (1,2,9) 6) true⟩,
      ⟨19834409,.relation (.fan (2,4,5) 6) false⟩,
      ⟨27278121,.relation (.fan (2,5,9) 6) true⟩,
      ⟨72433784,.relation (.affine (0,1,2,4)) false⟩,
      ⟨66435339,.relation (.affine (0,1,2,7)) true⟩,
      ⟨493619,.relation (.affine (0,1,3,4)) true⟩,
      ⟨38069242,.relation (.affine (0,1,4,6)) false⟩,
      ⟨3996058,.relation (.affine (0,1,4,7)) false⟩,
      ⟨4134583,.relation (.affine (0,1,4,9)) false⟩,
      ⟨14328714,.relation (.affine (0,1,5,9)) true⟩,
      ⟨52397956,.relation (.affine (0,1,6,7)) false⟩,
      ⟨2066000,.relation (.affine (0,2,3,4)) true⟩,
      ⟨80077073,.relation (.affine (0,2,7,9)) false⟩,
      ⟨90118398,.relation (.affine (0,6,7,9)) true⟩,
      ⟨43005869,.relation (.affine (1,2,3,8)) true⟩,
      ⟨55955275,.relation (.affine (1,2,3,9)) false⟩,
      ⟨43005869,.relation (.affine (1,2,4,8)) false⟩,
      ⟨47112530,.relation (.affine (1,2,5,6)) false⟩,
      ⟨75545726,.relation (.affine (1,2,5,7)) false⟩,
      ⟨122658256,.relation (.affine (1,2,5,9)) true⟩,
      ⟨28623657,.relation (.affine (1,3,4,9)) false⟩,
      ⟨43005869,.relation (.affine (1,3,6,8)) true⟩,
      ⟨43005869,.relation (.affine (1,3,6,9)) false⟩,
      ⟨45044072,.relation (.affine (1,3,7,9)) true⟩,
      ⟨32783816,.relation (.affine (1,4,5,6)) true⟩,
      ⟨75545726,.relation (.affine (1,4,5,7)) true⟩,
      ⟨108329541,.relation (.affine (1,4,5,9)) false⟩,
      ⟨62279558,.relation (.affine (1,4,6,7)) false⟩,
      ⟨43005869,.relation (.affine (1,4,6,8)) false⟩,
      ⟨45044072,.relation (.affine (1,6,7,9)) false⟩,
      ⟨55955275,.relation (.affine (2,3,4,6)) true⟩,
      ⟨43005869,.relation (.affine (2,3,4,8)) false⟩,
      ⟨55955275,.relation (.affine (2,3,6,9)) true⟩,
      ⟨19834409,.relation (.affine (2,4,5,9)) true⟩,
      ⟨75545726,.relation (.affine (2,5,7,9)) false⟩,
      ⟨4531347,.relation (.affine (2,6,7,9)) false⟩,
      ⟨43005869,.relation (.affine (3,4,6,8)) true⟩,
      ⟨12949406,.relation (.affine (3,4,6,9)) true⟩,
      ⟨45044072,.relation (.affine (3,4,7,9)) true⟩,
      ⟨12949406,.relation (.affine (4,5,6,9)) true⟩,
      ⟨75545726,.relation (.affine (4,5,7,9)) true⟩,
      ⟨11349793,.relation (.contact 0) true⟩,
      ⟨2066000,.relation (.contact 1) true⟩,
      ⟨8346189,.relation (.anchorQuad true) true⟩,
      ⟨84781178,.envelope (.plucker ⟨1,0,3,4,9⟩) false [⟨1,59,2⟩,⟨(-1),22,6⟩,⟨(-1),24,1⟩]⟩,
      ⟨43498702,.envelope (.plucker ⟨6,0,2,4,7⟩) true [⟨1,31,117⟩,⟨(-1),112,14⟩,⟨(-1),37,80⟩]⟩,
      ⟨5686147,.envelope (.plucker ⟨1,0,2,3,4⟩) true [⟨(-1),18,1⟩,⟨1,53,2⟩,⟨1,100,0⟩]⟩,
      ⟨51547495,.envelope (.plucker ⟨3,1,2,4,7⟩) false [⟨(-1),33,17⟩,⟨1,65,23⟩,⟨1,27,100⟩]⟩,
      ⟨27522784,.envelope (.plucker ⟨4,0,1,3,9⟩) false [⟨1,100,102⟩,⟨(-1),34,2⟩,⟨(-1),24,9⟩]⟩,
      ⟨78829405,.envelope (.plucker ⟨4,1,2,3,9⟩) true [⟨1,103,100⟩,⟨(-1),26,24⟩,⟨(-1),34,18⟩]⟩,
      ⟨99678607,.envelope (.plucker ⟨4,1,3,7,9⟩) false [⟨1,39,100⟩,⟨(-1),33,24⟩,⟨(-1),34,101⟩]⟩,
      ⟨46100956,.envelope (.six 6 7 0 2 4 9) true [⟨1,46,109⟩,⟨(-1),103,14⟩,⟨(-1),102,31⟩,⟨(-1),8,37⟩]⟩,
      ⟨42968360,.envelope (.six 1 2 0 4 6 7) false [⟨1,127,55⟩,⟨(-1),37,0⟩,⟨(-1),14,18⟩,⟨(-1),123,20⟩]⟩,
      ⟨62455354,.envelope (.six 6 7 0 1 2 4) true [⟨(-1),0,37⟩,⟨(-1),18,14⟩,⟨1,46,89⟩,⟨(-1),2,31⟩]⟩,
      ⟨107971239,.envelope (.six 0 7 1 2 6 9) false [⟨(-1),20,143⟩,⟨(-1),32,5⟩,⟨1,140,47⟩,⟨(-1),144,14⟩]⟩],[((-1980931563868300120565069597/62500000000000000000),[]),((20542999/31250000),[269]),((1238071189/2500000000),[349]),((15979/125000),[467]),((40473/250000),[126]),((-162054015783/200000000000),[137]),((-2501572927/6250000000),[67]),((-12541/500000),[24]),((-143/500),[246]),((-143/500),[26]),((-134268233/312500000),[46]),((23/250),[29]),(1,[569]),((508151467/500000000),[123]),((-53/100),[237]),((-11161/25000),[127]),((-227/1000),[129]),((-19110158851/25000000000),[169]),((-1),[456]),((29/50),[12]),((25125159477/125000000000),[14]),((-17/200),[124]),((81347/500000),[27]),((-227/1000),[17]),((-3212040117/12500000000),[13]),((11/125),[34]),((687019/1000000),[134]),(100000001,[146]),((13/25),[47]),((-451/1000),[147]),((-1/250),[49]),((-81173577007/500000000000),[19]),((-28847495593/200000000000),[149]),(1,[159]),((33203/500000),[167]),((-63/100),[234]),((-227/1000),[79]),((-89079/250000),[679]),((61221429/250000000),[139]),((-1),[145]),((11/500),[249]),((-111330797/250000000),[267]),((19/1000),[347]),((-129/500),[479])],[32,145,34,69,37,72,20,81,23,58,14,90,7,46,112,129,80,76,127,117,8,48,41,94,17,53,27,66,97,55,144,56,140,79,86,71,0,42,2,99,18,54,91,47,5,44,1,43,9,49,22,100,123,50,101,62,102,51,6,45,24,63,25,64,89,78,26,65,143,52,109,75,146,59,108,60,103,67,31,92,33,68,39,74]⟩,⟨146,true,(316949/1000000)⟩⟩]

def recordsRootmppmpppmMetric2 : Array Endpoint := recordsThrough seedsRootmppmpppmMetric2 stepsRootmppmpppmMetric2 73

theorem recordsRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : RecordsHold A recordsRootmppmpppmMetric2 := by
  have hsigns := signsRootmppmpppmMetric2_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpppmMetric2_sound S hp) records_empty seedsRootmppmpppmMetric2_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric2 stepsRootmppmpppmMetric2 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpppmMetric2.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric2 stepsRootmppmpppmMetric2 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmpppmMetric2.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric2 stepsRootmppmpppmMetric2 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmpppmMetric2.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric2 stepsRootmppmpppmMetric2 73) :=
    S.run_area hsigns h2 (ss := (stepsRootmppmpppmMetric2.drop 72).take 1) (by decide +kernel)
  exact h3

def factorsRootmppmpppmMetric2 : List PhysicalFactor := [
   ⟨.endpoint (2,3,7) true 147,[((10131/40000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,6) false 148,[((-316949/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩]

def polynomialsRootmppmpppmMetric2 : List Polynomial := factorsRootmppmpppmMetric2.map PhysicalFactor.polynomial

theorem factorsRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : ∀ p ∈ polynomialsRootmppmpppmMetric2, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpppmMetric2_sound S hp) (signsRootmppmpppmMetric2_sound S hp) (recordsRootmppmpppmMetric2_sound S hp)
  decide +kernel

def midRootmppmpppmMetric2 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(78421/125000)),((29597/62500),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootmppmpppmMetric2 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(153643/250000)),((492153/1000000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootmppmpppmMetric2 : List Cut := [
   ⟨1,7,false,(153643/250000)⟩,
   ⟨0,8,true,(492153/1000000)⟩]

theorem midRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : midRootmppmpppmMetric2.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpppmMetric2))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpppmMetric2_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric2) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpppmMetric2_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric2) : boxRootmppmpppmMetric2.Holds x := by
  have hb := midRootmppmpppmMetric2_sound S hp
  have hf := factorsRootmppmpppmMetric2_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((499163/1000000),(10993/12500)),((22137/200000),(520087/1000000)),((167317/1000000),(599997/1000000)),((317131/1000000),(43523/62500)),((53111/250000),(153643/250000)),((492153/1000000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpppmMetric2.drop 0).take 2) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
