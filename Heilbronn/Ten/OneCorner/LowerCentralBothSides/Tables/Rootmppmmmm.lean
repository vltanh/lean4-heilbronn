module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmmmm. -/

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

def pathRootmppmmmm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) false,Bracket.fact (0,4,7) false]

def inputRootmppmmmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : inputRootmppmmmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmmmm : List SignStep := [
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,4,6,9⟩ (Bracket.fact (0,6,9) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false)]

def tableRootmppmmmm : List SFact := conclusions (initial ++ pathRootmppmmmm) traceRootmppmmmm

theorem signsRootmppmmmm_checked :
    replaySigns inputRootmppmmmm (initial ++ pathRootmppmmmm) traceRootmppmmmm = some tableRootmppmmmm := by decide +kernel

theorem signsRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : AllHold (SFact.Holds V) tableRootmppmmmm :=
  S.stage_signs hp (inputRootmppmmmm_sound S hp) signsRootmppmmmm_checked

def seedsRootmppmmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,4) false,(8649/62500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [6,7],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(195391/1000000)),
   (.cost (0,4,6) false [7],(279/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,4,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.floor (1,3,4) true,(103/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.floor (2,3,4) true,(103/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,7) false .box,(813579/1000000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,2,9) true .box,(897/1000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,3,9) true .box,(157/250))]

def ancestorsRootmppmmmm : Array Endpoint := #[
   ]

theorem seedsRootmppmmmm_checked :
    (seedsRootmppmmmm.all (fun (b,v) => b.check inputRootmppmmmm tableRootmppmmmm ancestorsRootmppmmmm v)) = true := by decide +kernel

def stepsRootmppmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 7)) [37,26,9],⟨27,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [39,22,14],⟨136,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [39,23,18],⟨127,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [40,25,14],⟨146,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [25,0,14,4,40],⟨26,true,(100879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,7⟩)) [26,46,27,4,42],⟨246,true,(103971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,7⟩)) [21,15,26,12,40],⟨237,true,(103989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [48,14,27,12,44],⟨236,true,(52189/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,10,28,1,16,8,37],⟨169,true,(6923/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [47,18,31,12,27,17,43],⟨247,true,(14731/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,47,15,29,45],⟨237,true,(140869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [12,31,21,20,17,27,40],⟨367,true,(93311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [49,39,14],⟨136,false,(349811/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [52,39,18],⟨127,false,(663131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [47,40,14],⟨146,false,(700029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,50],⟨129,true,(4637/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [53,18,20],⟨136,true,(279311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [4],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [12],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [13],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,4⟩)) [13,59,60,33,39],⟨14,true,(131229/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,6⟩)) [14,59,58,0,39],⟨16,true,(158829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [15,59,18,0,39],⟨17,true,(48957/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [52,14,27,12,55],⟨236,true,(23417/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [51,14,27,13,55],⟨246,true,(1779/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [30,62,19,7,60],⟨49,true,(2783/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [21,19,30,13,60],⟨249,true,(9689/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,67,28,62,57,8,37],⟨169,true,(16743/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [66,18,31,12,27,17,54],⟨247,true,(121079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,66,15,29,56],⟨237,true,(14439/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [65,39,14],⟨136,false,(137383/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [71,39,18],⟨127,false,(65961/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [66,40,14],⟨146,false,(21567/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,69],⟨129,true,(39993/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [71,14,27,12,73],⟨236,true,(59103/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [70,14,27,13,73],⟨246,true,(114919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [68,62,19,4,40],⟨49,true,(142827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,75,8,37],⟨169,true,(141533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [77,18,31,12,27,17,72],⟨247,true,(61731/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,77,15,29,74],⟨237,true,(146601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [76,39,14],⟨136,false,(342897/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [81,39,18],⟨127,false,(657399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [77,40,14],⟨146,false,(689081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,79],⟨129,true,(327533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [81,14,27,12,83],⟨236,true,(29729/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [80,14,27,13,83],⟨246,true,(115643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,85,8,37],⟨169,true,(71947/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [87,18,31,12,27,17,82],⟨247,true,(61881/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,87,15,29,84],⟨237,true,(5877/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [86,39,14],⟨136,false,(171271/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [90,39,18],⟨127,false,(26283/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [87,40,14],⟨146,false,(688357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,88],⟨129,true,(164947/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [90,14,27,12,92],⟨236,true,(119021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [89,14,27,13,92],⟨246,true,(115743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,94,8,37],⟨169,true,(36157/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [96,18,31,12,27,17,91],⟨247,true,(1936/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,96,15,29,93],⟨237,true,(147093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [95,39,14],⟨136,false,(684979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [99,39,18],⟨127,false,(656907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [96,40,14],⟨146,false,(688257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,97],⟨129,true,(82657/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [99,14,27,12,101],⟨236,true,(4763/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [98,14,27,13,101],⟨246,true,(7237/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,103,8,37],⟨169,true,(18107/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [105,18,31,12,27,17,100],⟨247,true,(12393/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,105,15,29,102],⟨237,true,(147121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [104,39,14],⟨136,false,(27397/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [108,39,18],⟨127,false,(656879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [105,40,14],⟨146,false,(43013/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,106],⟨129,true,(41357/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [108,14,27,12,110],⟨236,true,(29771/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [107,14,27,13,110],⟨246,true,(115801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,112,8,37],⟨169,true,(144927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [114,18,31,12,27,17,109],⟨247,true,(123941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,114,15,29,111],⟨237,true,(147133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [113,39,14],⟨136,false,(171229/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [117,39,18],⟨127,false,(656867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [114,40,14],⟨146,false,(688199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,115],⟨129,true,(330927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [117,14,27,12,119],⟨236,true,(7443/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [116,14,27,13,119],⟨246,true,(23161/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,7⟩)) [116,62,13,9,37],⟨147,true,(108217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,121,8,37],⟨169,true,(144949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [123,18,31,12,27,17,118],⟨247,true,(123943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 7)) [12,31,18,123,15,29,120],⟨237,true,(2299/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [122,39,14],⟨136,false,(42807/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [127,39,18],⟨127,false,(20527/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [123,40,14],⟨146,false,(137639/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,125],⟨129,true,(330949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [31,124,20],⟨146,true,(294217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,19,131,17,40],⟨139,true,(21991/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [123,0,14,4,40],⟨26,true,(26993/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [127,14,27,12,129],⟨236,true,(119089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [21,133,30,12,60],⟨239,true,(61983/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,7⟩)) [126,62,13,9,37],⟨147,true,(54109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,6,9⟩)) [30,132,29,19,60],⟨469,true,(117683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,131,8,37],⟨169,true,(36239/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [123,18,31,12,27,17,128],⟨247,true,(15493/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [123,37,134],⟨46,false,(673223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [140,37,9],⟨27,false,(85007/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [27,142,11],⟨26,false,(61757/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [27,134,11],⟨27,true,(73493/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [135,39,14],⟨136,false,(684911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,139],⟨129,true,(82739/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [31,137,20],⟨146,true,(147109/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [40,14,147],⟨246,false,(254891/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [148,38,68,134,4],⟨269,false,(155303/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [14,78,28,62,146,8,37],⟨169,true,(144959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 9)) [68,58,19,135,146,29,40],⟨369,true,(24417/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [28,14,150],⟨129,true,(330959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,19,152,17,40],⟨139,true,(27489/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 4 9)) [68,63,19,134,152,8,40],⟨69,true,(4907/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,9))) [28,134,154],⟨29,true,(89499/250000)⟩⟩]

def recordsRootmppmmmm : Array Endpoint := recordsThrough seedsRootmppmmmm stepsRootmppmmmm 114

theorem recordsRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : RecordsHold A recordsRootmppmmmm := by
  have hsigns := signsRootmppmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmmm_sound S hp) records_empty seedsRootmppmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmmm stepsRootmppmmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmmm stepsRootmppmmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmmm stepsRootmppmmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmppmmmm stepsRootmppmmmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootmppmmmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootmppmmmm stepsRootmppmmmm 114) :=
    S.run_area hsigns h3 (ss := (stepsRootmppmmmm.drop 96).take 18) (by decide +kernel)
  exact h4

def factorsRootmppmmmm : List PhysicalFactor := [
   ⟨.quadArea (0,2,4,1) false (.original (.scalar 37)) [5,6,7] 4 0 62 13,[((-45536463/250000000),[]),((-11373/91000),[0,1]),((93/91),[0,3])]⟩,
   ⟨.quadArea (0,2,4,1) true (.original (.scalar 33)) [5,6,7] 4 0 62 13,[((-45536463/250000000),[]),((-93/91),[0,1]),((93/91),[0,3]),((804609/1000000),[1])]⟩,
   ⟨.quadArea (1,0,2,7) true (.original (.scalar 36)) [5,6] 0 64 15 144,[((-13659003/200000000),[]),((69579/1000000),[0,1]),((93/125),[1,9])]⟩,
   ⟨.quadArea (4,1,0,6) true (.original (.scalar 130)) [7] 62 147 8 63,[((-44313291/1000000000),[]),((146737/1000000),[0,3]),((270729/500000),[0,6])]⟩,
   ⟨.quadArea (0,6,4,9) false (.original (.scalar 141)) [7] 8 154 78 138,[((-16808309841/1000000000000),[]),((449/1000),[3,13]),((224223/1000000),[6,13]),((-224223/1000000),[7,12]),((-449/1000),[12])]⟩,
   ⟨.endpoint (2,3,4) true 61,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,6,9) false 149,[((155303/250000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (1,4,6) false 130,[((137639/200000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,2,4) true 37,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,2,6) true 143,[((61757/125000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,4,6) false 141,[((673223/1000000),[]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,3) false 34,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 24,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 135,[((-119089/1000000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,6,7) false 27,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 28,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (4,7,9) false 32,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 31,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,3) true 12,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 13,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 15,[((-279/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,6) true 14,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 18,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,6) false 58,[((-279311/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 19,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 147,[((-147109/500000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,4) true 4,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 144,[((-73493/250000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,7) false 9,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 8,[((-279/1000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 59,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 64,[((-48957/200000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,4,1) [5,6,7] false) true,[((-93/91),[]),(1,[0,3]),(1,[1])]⟩,
   ⟨.quadSupport (1,0,2,6) true (.original (.scalar 35)) [5] (.standard 0),[((274179/1000000),[0,1]),((2697/5000),[1,7])]⟩,
   ⟨.quadSupport (0,2,4,9) false (.original (.scalar 37)) [6,7] (.standard 1),[((5919/125000),[1,13]),((53103/62500),[3,13]),((-53103/62500),[12])]⟩,
   ⟨.quadSupport (3,9,1,2) false (.original (.scalar 41)) [6,7] (.opposite [6,7] [6] (199/10)),[((18507/10000),[0]),((-18507/10000),[0,1]),((157/250),[1,2]),((12227/10000),[1,13]),((12227/10000),[2,12]),((-12227/10000),[13])]⟩,
   ⟨.quadSupport (1,6,3,9) false (.original (.scalar 145)) [7] (.standard 0),[((-2697/5000),[0]),((-145511/1000000),[0,6]),((684911/1000000),[0,12]),((-2697/5000),[2,12]),((145511/1000000),[6,13]),((-145511/1000000),[7,12]),((2697/5000),[13])]⟩,
   ⟨.quadSupport (1,6,4,9) false (.original (.scalar 130)) [7] (.standard 0),[((-2697/5000),[0,3]),((-29759/200000),[0,6]),((137639/200000),[0,12]),((2697/5000),[3,13]),((29759/200000),[6,13]),((-29759/200000),[7,12]),((-2697/5000),[12])]⟩]

def polynomialsRootmppmmmm : List Polynomial := factorsRootmppmmmm.map PhysicalFactor.polynomial

theorem factorsRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : ∀ p ∈ polynomialsRootmppmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmmm_sound S hp) (signsRootmppmmmm_sound S hp) (recordsRootmppmmmm_sound S hp)
  decide +kernel

def midRootmppmmmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmmmm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((385647/1000000),(723949/1000000)),((87097/500000),(600449/1000000)),((313771/1000000),(45417/62500)),((1803/5000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)]

def cutsRootmppmmmm : List Cut := [
   ⟨30,11,true,(105749/1000000)⟩,
   ⟨28,1,true,(347/500)⟩,
   ⟨34,0,true,(347/500)⟩,
   ⟨36,12,true,(10571/100000)⟩,
   ⟨14,2,true,(40967/100000)⟩,
   ⟨14,10,true,(209123/250000)⟩,
   ⟨14,11,false,(287919/500000)⟩,
   ⟨5,3,true,(13337/31250)⟩,
   ⟨20,2,true,(306047/500000)⟩,
   ⟨21,3,true,(122447/200000)⟩,
   ⟨26,13,true,(83653/100000)⟩,
   ⟨31,5,true,(105749/1000000)⟩,
   ⟨37,4,true,(10571/100000)⟩,
   ⟨9,7,false,(711897/1000000)⟩,
   ⟨27,7,false,(663561/1000000)⟩,
   ⟨15,6,false,(13047/15625)⟩,
   ⟨29,9,true,(5223/15625)⟩,
   ⟨35,8,true,(1739/6250)⟩,
   ⟨17,6,false,(723949/1000000)⟩,
   ⟨19,8,false,(741487/1000000)⟩,
   ⟨24,9,false,(19669/25000)⟩,
   ⟨32,8,true,(297653/1000000)⟩,
   ⟨25,7,false,(600449/1000000)⟩,
   ⟨33,6,true,(385647/1000000)⟩,
   ⟨22,9,true,(341819/1000000)⟩,
   ⟨19,8,false,(45417/62500)⟩,
   ⟨32,8,true,(302273/1000000)⟩,
   ⟨22,9,true,(1803/5000)⟩,
   ⟨32,8,true,(313771/1000000)⟩]

theorem midRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : midRootmppmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : boxRootmppmmmm.Holds x := by
  have hb := midRootmppmmmm_sound S hp
  have hf := factorsRootmppmmmm_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((385647/1000000),(723949/1000000)),((87097/500000),(600449/1000000)),((313771/1000000),(45417/62500)),((1803/5000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmmm.drop 0).take 29) (by decide +kernel)
  exact b0

def combinationRootmppmmmm : Combination := ⟨[.coordinate 1 false,.physical 39,.coordinate 0 true,.coordinate 12 false,.coordinate 1 true,.coordinate 6 true,.coordinate 13 false,.coordinate 7 true,.coordinate 0 false,.physical 38,.coordinate 2 true,.coordinate 3 false,.coordinate 13 true,.coordinate 8 false,.coordinate 6 false,.coordinate 7 false,.coordinate 8 true,.physical 40,.coordinate 9 true,.coordinate 12 true,.coordinate 2 false,.physical 26,.physical 8,.physical 23,.coordinate 9 false,.physical 7,.physical 18,.physical 22,.physical 17,.physical 6,.physical 16,.physical 11,.physical 19,.physical 24,.physical 32,.coordinate 3 true,.physical 33,.physical 10,.physical 41,.physical 0,.physical 1,.physical 42,.physical 2,.physical 3,.physical 43,.physical 4,.physical 44,.physical 45,.physical 46,.physical 12,.physical 13],
   [(1,[0,1]),
    (32,[2,2,3]),
    (5,[2,3,4]),
    (18,[2,5,6]),
    (50,[2,3,7]),
    (10,[2,8,9]),
    (15,[0,2,6]),
    (17,[4,8,9]),
    (17,[0,4,6]),
    (4,[0,1,10]),
    (35,[0,5,8]),
    (5,[5,8,11]),
    (63,[3,7,7]),
    (58,[7,9,12]),
    (6,[0,7,8]),
    (12,[7,8,13]),
    (25,[0,7,11]),
    (5,[7,9,11]),
    (63,[6,7,14]),
    (63,[7,9,15]),
    (4,[8,11,16]),
    (17,[3,16,17]),
    (17,[9,12,18]),
    (2,[8,9,18]),
    (8,[0,11,18]),
    (2,[0,9,18]),
    (4,[9,11,18]),
    (10,[9,15,18]),
    (75,[0,8,19]),
    (57,[0,11,12]),
    (83,[0,8,11]),
    (20,[1,8,14]),
    (2,[8,9,9]),
    (52,[0,6,15]),
    (14,[0,1,15]),
    (6,[0,3,17]),
    (6,[1,3,20]),
    (29,[21]),
    (68,[7,21]),
    (38,[21,22]),
    (56,[23]),
    (14,[12,23]),
    (38,[8,23]),
    (3,[11,23]),
    (12,[23,24]),
    (14,[6,25]),
    (2,[9,25]),
    (18,[1,25]),
    (100,[7,26]),
    (4,[11,27]),
    (28,[28]),
    (63,[7,28]),
    (18,[0,28]),
    (100,[24,28]),
    (8,[1,29]),
    (19,[30]),
    (83,[12,30]),
    (78,[15,30]),
    (10,[30,31]),
    (47,[32]),
    (78,[7,32]),
    (17,[12,32]),
    (2,[31,32]),
    (17,[3,33]),
    (13,[34]),
    (4,[34,35]),
    (38,[15,34]),
    (26,[18,36]),
    (47,[8,36]),
    (16,[15,36]),
    (79,[6,37]),
    (2,[9,37]),
    (33,[6,38]),
    (2,[1,39]),
    (10,[1,40]),
    (7,[9,41]),
    (3,[9,42]),
    (12,[1,43]),
    (1,[1,44]),
    (14,[1,45]),
    (6,[1,46]),
    (24,[1,47]),
    (23,[1,48]),
    (6,[3,49]),
    (7,[8,50]),
    (3,[0,50])]⟩

theorem terminalRootmppmmmm_checked : combinationRootmppmmmm.check polynomialsRootmppmmmm boxRootmppmmmm = true := by decide +kernel

theorem caseRootmppmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmmm) : False :=
  Combination.false_of_check (boxRootmppmmmm_sound S hp) (factorsRootmppmmmm_sound S hp) terminalRootmppmmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
