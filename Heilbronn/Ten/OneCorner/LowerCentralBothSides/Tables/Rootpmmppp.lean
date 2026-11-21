module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmppp. -/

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

def pathRootpmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) true]

def inputRootpmmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : inputRootpmmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmppp : List SignStep := [
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,5),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,3,6) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨9,1,2,6,7⟩ (Bracket.fact (9,6,7) false)]

def tableRootpmmppp : List SFact := conclusions (initial ++ pathRootpmmppp) traceRootpmmppp

theorem signsRootpmmppp_checked :
    replaySigns inputRootpmmppp (initial ++ pathRootpmmppp) traceRootpmmppp = some tableRootpmmppp := by decide +kernel

theorem signsRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : AllHold (SFact.Holds V) tableRootpmmppp :=
  S.stage_signs hp (inputRootpmmppp_sound S hp) signsRootpmmppp_checked

def seedsRootpmmppp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5],(279/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [5],(279/1000)),
   (.cost (0,3,9) true [5,6],(347/500)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,9) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,3,9) true .box,(71867/74750)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,9) true .box,(897/1000)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,5,9) true .box,(20257/25000)),
   (.cap (2,3,9) true .box,(217171/250000))]

def ancestorsRootpmmppp : Array Endpoint := #[
   ]

theorem seedsRootpmmppp_checked :
    (seedsRootpmmppp.all (fun (b,v) => b.check inputRootpmmppp tableRootpmmppp ancestorsRootpmmppp v)) = true := by decide +kernel

def stepsRootpmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [14,10,18,2,34],⟨236,true,(130053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 9)) [16,11,24,2,17,9,34],⟨259,true,(115227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,10,36],⟨126,true,(4037/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,44,12,14,10,16,33],⟨356,true,(93909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,19,28,0,8,18,37],⟨69,true,(64903/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,8,10,17,41],⟨16,true,(7751/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,47],⟨36,false,(24409/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [45,9,12],⟨36,true,(279909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [42,44,18],⟨123,true,(384533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] true)) [34],⟨134,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,9,1) [5,6,7] true)) [34],⟨139,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [51],⟨123,false,(437511/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [34,18,49],⟨16,false,(524091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,46,48],⟨59,true,(2511/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,3⟩)) [44,49,18,5,54],⟨236,true,(16969/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,49,36],⟨126,true,(10109/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,57,12,50,49,16,33],⟨356,true,(95493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,55],⟨29,true,(333777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [58,9,12],⟨36,true,(281493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [56,57,18],⟨123,true,(12203/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [61,60,18,2,34],⟨236,true,(136891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,60,36],⟨126,true,(40551/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,63,12,61,60,16,33],⟨356,true,(96419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,52,28,0,59,18,53],⟨69,true,(37271/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,59,60,17,41],⟨16,true,(5011/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,66],⟨36,false,(15089/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [64,9,12],⟨36,true,(282419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [62,63,18],⟨123,true,(78419/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,65,67],⟨59,true,(129907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [69,68,18,2,34],⟨236,true,(137797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,68,36],⟨126,true,(20309/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,72,12,69,68,16,33],⟨356,true,(48371/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,70],⟨29,true,(169067/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [73,9,12],⟨36,true,(141371/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [71,72,18],⟨123,true,(393269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [76,75,18,2,34],⟨236,true,(138309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,75,36],⟨126,true,(81283/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,78,12,76,75,16,33],⟨356,true,(48463/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,52,28,0,74,18,53],⟨69,true,(149547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,74,75,17,41],⟨16,true,(50327/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,81],⟨36,false,(150673/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [79,9,12],⟨36,true,(141463/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [77,78,18],⟨123,true,(3151/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,80,82],⟨59,true,(26033/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [84,83,18,2,34],⟨236,true,(138581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,83,36],⟨126,true,(8131/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,87,12,84,83,16,33],⟨356,true,(97023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,85],⟨29,true,(42299/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [88,9,12],⟨36,true,(283023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [86,87,18],⟨123,true,(394201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [91,90,18,2,34],⟨236,true,(69363/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,90,36],⟨126,true,(20331/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,93,12,91,90,16,33],⟨356,true,(3883/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,52,28,0,89,18,53],⟨69,true,(74787/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,89,90,17,41],⟨16,true,(100713/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,96],⟨36,false,(301287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [94,9,12],⟨36,true,(11323/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [92,93,18],⟨123,true,(197187/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,95,97],⟨59,true,(26039/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [99,98,18,2,34],⟨236,true,(138803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,98,36],⟨126,true,(162663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,102,12,99,98,16,33],⟨356,true,(97103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,100],⟨29,true,(169211/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [103,9,12],⟨36,true,(283103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [101,102,18],⟨123,true,(197233/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [106,105,18,2,34],⟨236,true,(27769/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,105,36],⟨126,true,(162671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,108,12,106,105,16,33],⟨356,true,(48559/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,52,28,0,104,18,53],⟨69,true,(74789/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,104,105,17,41],⟨16,true,(40291/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,111],⟨36,false,(120509/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [109,9,12],⟨36,true,(141559/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [107,108,18],⟨123,true,(98629/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,110,112],⟨59,true,(65101/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [114,113,18,2,34],⟨236,true,(138867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,113,36],⟨126,true,(6507/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,117,12,114,113,16,33],⟨356,true,(48563/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,115],⟨29,true,(338429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [118,9,12],⟨36,true,(141563/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [116,117,18],⟨123,true,(197271/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [121,120,18,2,34],⟨236,true,(138879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,120,36],⟨126,true,(81339/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,123,12,121,120,16,33],⟨356,true,(9713/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,119,120,17,41],⟨16,true,(201463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,125],⟨36,false,(602537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [124,9,12],⟨36,true,(28313/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [122,123,18],⟨123,true,(394557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [11,12,9,110,126],⟨59,true,(32551/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [128,127,18,2,34],⟨236,true,(27777/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,127,36],⟨126,true,(162679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,131,12,128,127,16,33],⟨356,true,(24283/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [43,4,129],⟨29,true,(338431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [132,9,12],⟨36,true,(70783/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [130,131,18],⟨123,true,(98641/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [135,134,18,2,34],⟨236,true,(17361/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,131,12,135,134,16,33],⟨356,true,(97133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 9)) [5,52,28,0,133,18,53],⟨69,true,(149579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,133,134,17,41],⟨16,true,(40293/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,34,139],⟨36,false,(120507/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [137,9,12],⟨36,true,(283133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [136,131,18],⟨123,true,(394567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [9,139,0,12,140],⟨15,true,(138213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [142,141,18,2,34],⟨236,true,(13889/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [28,0,25,2,17,141,36],⟨126,true,(4067/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,145,12,142,141,16,33],⟨356,true,(48567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [16,4,143],⟨12,true,(324213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [146,9,12],⟨36,true,(141567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [144,145,18],⟨123,true,(39457/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [34,18,148],⟨16,false,(260433/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 6)) [9,145,12,149,148,16,33],⟨356,true,(19427/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 3 6)) [0,28,18,133,148,17,41],⟨16,true,(100733/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 3 6)) [0,31,18,13,148,23,150],⟨357,true,(191071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [151,9,12],⟨36,true,(56627/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [153,9,13],⟨37,true,(377071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [151,18,22],⟨135,true,(56627/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [34,154,152],⟨136,false,(412399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [34,18,154],⟨16,false,(104173/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,6⟩)) [53,158,18,147,0],⟨126,false,(613281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,9⟩)) [39,158,157,35,0],⟨169,false,(720909/1000000)⟩⟩]

def recordsRootpmmppp : Array Endpoint := recordsThrough seedsRootpmmppp stepsRootpmmppp 119

theorem recordsRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : RecordsHold A recordsRootpmmppp := by
  have hsigns := signsRootpmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppp_sound S hp) records_empty seedsRootpmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppp stepsRootpmmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppp stepsRootpmmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppp stepsRootpmmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppp stepsRootpmmppp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppp stepsRootpmmppp 119) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmppp.drop 96).take 23) (by decide +kernel)
  exact h4

def factorsRootpmmppp : List PhysicalFactor := [
   ⟨.quadArea (0,6,9,1) true (.original (.scalar 158)) [7] 138 152 1 25,[((-8649/1000000),[]),((-449/1000),[0,6]),((449/1000),[0,12]),((104173/200000),[6,13]),((-104173/200000),[7,12])]⟩,
   ⟨.quadArea (9,1,0,6) true (.original (.scalar 160)) [7] 1 25 138 152,[((-8649/1000000),[]),((449/1000),[0,6]),((271909/1000000),[0,12])]⟩,
   ⟨.quadArea (1,2,4,9) true (.original (.scalar 38)) [7] 15 17 21 27,[((-8649/1000000),[]),((-54/125),[0,1]),((54/125),[0,3]),((897/1000),[1]),((-93/200),[1,13]),((93/200),[3,13]),((-93/200),[12])]⟩,
   ⟨.quadArea (9,1,5,6) false (.original (.scalar 40)) [7] 24 25 32 22,[((-8649/1000000),[]),((-1129/3125),[0,6]),((1129/3125),[0,12]),((449/1000),[4,7]),((-449/1000),[4,13]),((-449/1000),[5,6]),((449/1000),[5,12]),((20257/25000),[6,13]),((-20257/25000),[7,12])]⟩,
   ⟨.quadArea (9,1,5,6) true (.original (.scalar 160)) [7] 24 25 32 22,[((-8649/1000000),[]),((-720909/1000000),[0,4]),((449/1000),[0,6]),((271909/1000000),[0,12]),((449/1000),[4,7]),((271909/1000000),[4,13]),((-449/1000),[5,6]),((-271909/1000000),[5,12])]⟩,
   ⟨.endpoint (0,1,6) false 158,[((104173/200000),[]),((-1),[0,6])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 29,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 28,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (4,6,9) false 30,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 51,[((437511/500000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,5) false 156,[((-56627/200000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 18,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 20,[((-93/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,4) true 3,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 6,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 5,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 155,[((-377071/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,9) true 11,[((-347/500),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,3,5) true 9,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 154,[((-56627/200000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 143,[((-138213/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) true 12,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,2) true true (.original (.scalar 53)),[((437511/500000),[]),((-1023/1000),[0]),((1023/1000),[0,3]),((73989/500000),[1]),((-73989/500000),[1,2]),((-437511/500000),[2,3])]⟩,
   ⟨.relation (.quad (0,3,4,1) [5,6,7] false) true,[((-2/91),[]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (0,3,9,1) [5,6,7] false) true,[((-93/91),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,5,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),(1,[2,4]),((-1),[2,12]),((-1),[5]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.quadSupport (1,2,6,9) false (.original (.scalar 159)) [7] (.standard 0),[((-73881/1000000),[0,1]),((-2697/5000),[0,6]),((613281/1000000),[0,12]),((73881/1000000),[1,13]),((2697/5000),[6,13]),((-2697/5000),[7,12])]⟩]

def polynomialsRootpmmppp : List Polynomial := factorsRootpmmppp.map PhysicalFactor.polynomial

theorem factorsRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : ∀ p ∈ polynomialsRootpmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppp_sound S hp) (signsRootpmmppp_sound S hp) (recordsRootpmmppp_sound S hp)
  decide +kernel

def midRootpmmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmppp : Box := [((347/500),(439357/500000)),((416203/1000000),(218149/250000)),((93/250),(418253/500000)),((409749/1000000),(218149/250000)),((207483/1000000),(597769/1000000)),((2659/15625),(41471/100000)),((97833/250000),(375263/500000)),((42871/100000),(769197/1000000)),((174723/1000000),(624039/1000000)),((442067/1000000),(432719/500000)),((171363/250000),1),((106577/1000000),(157181/250000)),((26457/250000),(65087/125000)),((104711/125000),1)]

def cutsRootpmmppp : List Cut := [
   ⟨19,11,true,(105749/1000000)⟩,
   ⟨26,0,true,(347/500)⟩,
   ⟨27,12,true,(10571/100000)⟩,
   ⟨15,3,true,(409631/1000000)⟩,
   ⟨15,13,true,(83653/100000)⟩,
   ⟨20,5,true,(105749/1000000)⟩,
   ⟨28,4,true,(157103/1000000)⟩,
   ⟨21,7,true,(317247/1000000)⟩,
   ⟨5,6,false,(375263/500000)⟩,
   ⟨18,9,true,(317247/1000000)⟩,
   ⟨8,8,false,(672629/1000000)⟩,
   ⟨14,7,false,(19669/25000)⟩,
   ⟨24,5,true,(75721/500000)⟩,
   ⟨29,4,true,(40709/250000)⟩,
   ⟨13,5,false,(4773/8000)⟩,
   ⟨25,7,true,(184693/500000)⟩,
   ⟨22,9,true,(442067/1000000)⟩,
   ⟨33,2,false,(85477/100000)⟩,
   ⟨34,2,false,(52347/62500)⟩,
   ⟨36,6,true,(94307/250000)⟩,
   ⟨37,5,false,(437707/1000000)⟩,
   ⟨7,1,false,(872917/1000000)⟩,
   ⟨11,4,false,(616943/1000000)⟩,
   ⟨8,8,false,(156053/250000)⟩,
   ⟨14,7,false,(385419/500000)⟩,
   ⟨24,5,true,(76787/500000)⟩,
   ⟨29,4,true,(195803/1000000)⟩,
   ⟨25,7,true,(423463/1000000)⟩,
   ⟨30,3,false,(872917/1000000)⟩,
   ⟨36,6,true,(390049/1000000)⟩,
   ⟨37,5,false,(52621/125000)⟩,
   ⟨19,11,true,(106539/1000000)⟩,
   ⟨7,1,false,(43639/50000)⟩,
   ⟨15,0,false,(439391/500000)⟩,
   ⟨15,13,true,(167519/200000)⟩,
   ⟨11,4,false,(614427/1000000)⟩,
   ⟨8,8,false,(78017/125000)⟩,
   ⟨14,7,false,(769701/1000000)⟩,
   ⟨24,5,true,(82919/500000)⟩,
   ⟨29,4,true,(40973/200000)⟩,
   ⟨25,7,true,(428233/1000000)⟩,
   ⟨30,3,false,(43639/50000)⟩,
   ⟨34,2,false,(418287/500000)⟩,
   ⟨36,6,true,(97733/250000)⟩,
   ⟨37,5,false,(208029/500000)⟩,
   ⟨19,11,true,(26639/250000)⟩,
   ⟨27,12,true,(26457/250000)⟩,
   ⟨7,1,false,(436303/500000)⟩,
   ⟨15,0,false,(878741/1000000)⟩,
   ⟨15,3,true,(409749/1000000)⟩,
   ⟨15,13,true,(837659/1000000)⟩,
   ⟨11,4,false,(602093/1000000)⟩,
   ⟨8,8,false,(624039/1000000)⟩,
   ⟨14,7,false,(769257/1000000)⟩,
   ⟨24,5,true,(169209/1000000)⟩,
   ⟨29,4,true,(103443/500000)⟩,
   ⟨25,7,true,(428561/1000000)⟩,
   ⟨30,3,false,(436303/500000)⟩,
   ⟨34,2,false,(836533/1000000)⟩,
   ⟨36,6,true,(195647/500000)⟩,
   ⟨37,5,false,(415021/1000000)⟩,
   ⟨19,11,true,(106577/1000000)⟩,
   ⟨7,1,false,(218149/250000)⟩,
   ⟨15,0,false,(439357/500000)⟩,
   ⟨15,13,true,(104711/125000)⟩,
   ⟨11,4,false,(598729/1000000)⟩,
   ⟨14,7,false,(769209/1000000)⟩,
   ⟨24,5,true,(169961/1000000)⟩,
   ⟨29,4,true,(103681/500000)⟩,
   ⟨25,7,true,(53587/125000)⟩,
   ⟨30,3,false,(218149/250000)⟩,
   ⟨34,2,false,(418253/500000)⟩,
   ⟨36,6,true,(97833/250000)⟩,
   ⟨37,5,false,(414771/1000000)⟩,
   ⟨11,4,false,(298991/500000)⟩,
   ⟨14,7,false,(769197/1000000)⟩,
   ⟨24,5,true,(85069/500000)⟩,
   ⟨29,4,true,(207463/1000000)⟩,
   ⟨25,7,true,(42871/100000)⟩,
   ⟨37,5,false,(1296/3125)⟩,
   ⟨11,4,false,(597807/1000000)⟩,
   ⟨24,5,true,(2659/15625)⟩,
   ⟨29,4,true,(207483/1000000)⟩,
   ⟨37,5,false,(41471/100000)⟩,
   ⟨11,4,false,(597769/1000000)⟩]

theorem midRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : midRootpmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppp) : boxRootpmmppp.Holds x := by
  have hb := midRootpmmppp_sound S hp
  have hf := factorsRootpmmppp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((416203/1000000),(872917/1000000)),((93/250),(52347/62500)),((409631/1000000),(872917/1000000)),((195803/1000000),(616943/1000000)),((76787/500000),(52621/125000)),((390049/1000000),(375263/500000)),((423463/1000000),(385419/500000)),((174723/1000000),(156053/250000)),((442067/1000000),(432719/500000)),((171363/250000),1),((106539/1000000),(157181/250000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(439357/500000)),((416203/1000000),(218149/250000)),((93/250),(836533/1000000)),((409749/1000000),(436303/500000)),((103443/500000),(602093/1000000)),((169209/1000000),(415021/1000000)),((195647/500000),(375263/500000)),((428561/1000000),(769257/1000000)),((174723/1000000),(624039/1000000)),((442067/1000000),(432719/500000)),((171363/250000),1),((106577/1000000),(157181/250000)),((26457/250000),(65087/125000)),((837659/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(439357/500000)),((416203/1000000),(218149/250000)),((93/250),(418253/500000)),((409749/1000000),(218149/250000)),((207483/1000000),(597769/1000000)),((2659/15625),(41471/100000)),((97833/250000),(375263/500000)),((42871/100000),(769197/1000000)),((174723/1000000),(624039/1000000)),((442067/1000000),(432719/500000)),((171363/250000),1),((106577/1000000),(157181/250000)),((26457/250000),(65087/125000)),((104711/125000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppp.drop 64).take 21) (by decide +kernel)
  exact b2

def combinationRootpmmppp : Combination := ⟨[.coordinate 0 true,.coordinate 2 true,.coordinate 3 false,.coordinate 13 true,.physical 30,.coordinate 0 false,.coordinate 7 false,.coordinate 6 true,.coordinate 1 false,.coordinate 4 false,.physical 31,.coordinate 6 false,.coordinate 12 false,.physical 23,.physical 12,.coordinate 13 false,.physical 15,.physical 10,.physical 16,.physical 9,.physical 14,.coordinate 4 true,.coordinate 2 false,.coordinate 5 false,.physical 17,.physical 24,.physical 29,.physical 25,.physical 0,.physical 1,.physical 35,.physical 2,.physical 36,.physical 39,.physical 37,.coordinate 7 true,.physical 38,.physical 3,.physical 4,.physical 6,.physical 32],
   [(1,[0,1,2]),
    (1,[0,3,4]),
    (3,[0,4,5]),
    (1,[0,4,6]),
    (1,[1,5,7]),
    (9,[1,7,8]),
    (1,[1,5,9]),
    (21,[3,4,10]),
    (9,[5,8,11]),
    (7,[2,5,11]),
    (27,[5,9,11]),
    (54,[4,5,10]),
    (1,[4,6,10]),
    (1,[4,10,12]),
    (1,[4,13]),
    (26,[14,15]),
    (8,[16]),
    (4,[0,16]),
    (3,[3,16]),
    (17,[6,16]),
    (52,[10,16]),
    (25,[0,17]),
    (16,[15,18]),
    (3,[19]),
    (13,[0,19]),
    (20,[10,19]),
    (21,[20]),
    (52,[20,21]),
    (13,[3,20]),
    (1,[20,22]),
    (14,[20,23]),
    (33,[12,20]),
    (9,[20,24]),
    (55,[25]),
    (65,[7,25]),
    (74,[26]),
    (1,[22,26]),
    (46,[9,27]),
    (3,[15,28]),
    (4,[4,29]),
    (32,[5,30]),
    (6,[15,31]),
    (19,[1,32]),
    (24,[5,32]),
    (40,[15,33]),
    (14,[34,35]),
    (14,[5,34]),
    (33,[11,34]),
    (12,[36]),
    (1,[0,36]),
    (72,[3,36]),
    (12,[10,36]),
    (61,[15,37]),
    (100,[15,38]),
    (6,[3,39]),
    (2,[22,39]),
    (7,[6,39]),
    (6,[15,40])]⟩

theorem terminalRootpmmppp_checked : combinationRootpmmppp.check polynomialsRootpmmppp boxRootpmmppp = true := by decide +kernel

theorem caseRootpmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppp) : False :=
  Combination.false_of_check (boxRootpmmppp_sound S hp) (factorsRootpmmppp_sound S hp) terminalRootpmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
