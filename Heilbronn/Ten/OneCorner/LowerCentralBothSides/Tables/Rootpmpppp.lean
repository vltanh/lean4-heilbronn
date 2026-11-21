module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmpppp. -/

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

def pathRootpmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) true,Bracket.fact (0,4,7) true]

def inputRootpmpppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : inputRootpmpppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmpppp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (6,8,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpppp : List SFact := conclusions (initial ++ pathRootpmpppp) traceRootpmpppp

theorem signsRootpmpppp_checked :
    replaySigns inputRootpmpppp (initial ++ pathRootpmpppp) traceRootpmpppp = some tableRootpmpppp := by decide +kernel

theorem signsRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : AllHold (SFact.Holds V) tableRootpmpppp :=
  S.stage_signs hp (inputRootpmpppp_sound S hp) signsRootpmpppp_checked

def seedsRootpmpppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,4) false [7],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [7],(279/1000)),
   (.cost (0,1,7) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(195391/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,7,8) false [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,9) false [6],(279/1000)),
   (.cost (3,8,9) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,9) true .box,(71867/74750)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,4,8) false .box,(217171/250000)),
   (.cap (1,8,9) true .box,(217171/250000)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (3,4,7) true .box,(13667949/18687500)),
   (.cap (3,4,9) true .box,(21038/37375))]

def ancestorsRootpmpppp : Array Endpoint := #[
   ]

theorem seedsRootpmpppp_checked :
    (seedsRootpmpppp.all (fun (b,v) => b.check inputRootpmpppp tableRootpmpppp ancestorsRootpmpppp v)) = true := by decide +kernel

def stepsRootpmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [48,23,5],⟨37,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [49,25,13],⟨17,false,(618609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [55,37,22],⟨146,false,(221/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,21,39,16,59],⟨138,true,(48203/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 3 4 6)) [37,0,24,7,22,8,55],⟨26,true,(116899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [16,13,23,8,19,12,49],⟨237,true,(54289/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 8 9)) [47,16,36,22,34,65,56],⟨268,true,(55341/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [68,34,47],⟨289,true,(148341/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,8,1) [5,7] false)) [53],⟨18,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,9,1) [6,7] false)) [51],⟨89,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [21],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [72,19,23],⟨237,false,(107/200)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [31,2,65,8,20,12,72],⟨48,true,(161337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [19,74,30,8,20,13,49],⟨278,true,(93893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 8 9)) [47,16,69,22,34,65,56],⟨268,true,(113301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 1 2 3)) [0,42,7,29,1,34,72],⟨69,true,(5091/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 1 3 6)) [1,47,22,71,4,44,58],⟨36,true,(52191/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [42,54,77],⟨36,false,(191653/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [75,19,30],⟨128,true,(279893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [76,34,47],⟨289,true,(299301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [31,2,65,8,80,12,72],⟨48,true,(161579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [19,82,30,8,80,13,49],⟨278,true,(11753/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 8 9)) [47,16,81,22,34,65,56],⟨268,true,(113689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [83,19,30],⟨128,true,(35003/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [84,34,47],⟨289,true,(299689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [31,2,65,8,85,12,72],⟨48,true,(80807/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [19,87,30,8,85,13,49],⟨278,true,(94043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 8 9)) [47,16,86,22,34,65,56],⟨268,true,(56873/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [88,19,30],⟨128,true,(280043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [89,34,47],⟨289,true,(149873/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [31,2,65,8,90,12,72],⟨48,true,(161619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [19,92,30,8,90,13,49],⟨278,true,(47023/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 8 9)) [47,16,91,22,34,65,56],⟨268,true,(56877/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [93,19,30],⟨128,true,(140023/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [94,34,47],⟨289,true,(149877/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 2 3 6)) [16,47,22,96,18,44,58],⟨236,true,(50893/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [97,34,42],⟨239,true,(143893/500000)⟩⟩]

def recordsRootpmpppp : Array Endpoint := recordsThrough seedsRootpmpppp stepsRootpmpppp 37

theorem recordsRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : RecordsHold A recordsRootpmpppp := by
  have hsigns := signsRootpmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpppp_sound S hp) records_empty seedsRootpmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpppp stepsRootpmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpppp stepsRootpmpppp 37) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpppp.drop 24).take 13) (by decide +kernel)
  exact h1

def factorsRootpmpppp : List PhysicalFactor := [
   ⟨.quadArea (1,0,2,7) true (.original (.scalar 63)) [5] 0 5 19 10,[((-8649/1000000),[]),((169609/1000000),[0,1]),((449/1000),[1,9])]⟩,
   ⟨.quadArea (0,2,8,1) false (.original (.scalar 53)) [5,7] 11 0 70 95,[((-25947/1000000),[]),((-81/250),[0,1]),((93/125),[0,10])]⟩,
   ⟨.quadArea (8,4,1,2) false (.original (.scalar 57)) [6,7] 26 32 95 17,[((-25947/1000000),[]),((-93/125),[0,1]),((93/125),[0,10]),((-31171/250000),[1]),((217171/250000),[1,11]),((-31171/250000),[3,11]),((31171/250000),[10])]⟩,
   ⟨.quadArea (4,1,2,8) true (.original (.scalar 57)) [6,7] 17 26 32 95,[((-13022139/500000000),[]),((-217171/250000),[0,1]),((31171/250000),[0,3]),((93/125),[0,10]),((31171/250000),[1]),((93/125),[1,11])]⟩,
   ⟨.endpoint (3,4,7) true 60,[((-5019551/18687500),[]),(1,[2,3]),((-1),[2,8]),((-1),[3,9]),(1,[8]),(1,[9])]⟩,
   ⟨.endpoint (3,4,9) true 61,[((-16337/37375),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (1,2,3) true 72,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,3,4) true 55,[((-93/250),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,4,6) false 64,[((221/500),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,2,4) true 52,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,3,7) true 62,[((711/1000),[]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (0,1,3) false 48,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 31,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 98,[((-143893/500000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) false 35,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 33,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 39,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,6) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 40,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 41,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,9) false 42,[((-93/1000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,6,9) false 45,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,7) true 19,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,4) true 21,[((721/1000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,6) true 22,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 26,[((-279/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,6,7) false 28,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 7,[((-8649/62500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,4) true 8,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 9,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,7) true 13,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/250),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 5,[((-93/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 70,[((-81/250),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 6,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 4,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,8) false 15,[((-93/1000),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,8,9) true 71,[((-81/250),[]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (0,6,7) true 14,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) false 46,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) true 47,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5,7] false) true,[((-93/125),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,3,9,1) [6,7] false) true,[((-93/125),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,7,3,9) [6] false) true,[((-449/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[2,8]),((-1),[2,12]),((-1),[9]),(1,[13])]⟩,
   ⟨.relation (.quad (1,7,8,4) [6] false) true,[((-449/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,11]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.relation (.quad (1,7,8,9) [6] false) true,[((-449/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,11]),((-1),[9,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (3,4,9,7) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,13]),((-1),[8,13]),((-1),[9]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,9,7,8) [6] false) true,[((-449/1000),[]),(1,[2,10]),((-1),[2,12]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.spread (1,2,8,9) 6 7 1 8 false (1457/250),[((-135501/250000),[]),((-1),[0,1]),((-1),[0,6]),(1,[0,8]),(1,[0,12]),(1,[1,11]),(1,[6,11]),((-1),[7,10]),((-1),[8,11]),(1,[9,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.quadSupport (2,3,1,0) false (.original (.scalar 72)) [5,7] (.opposite [5] [7] 12),[((279/250),[0,1]),((-79/200),[1,2])]⟩,
   ⟨.quadSupport (6,1,0,2) false (.original (.scalar 50)) [5,7] (.standard 1),[((36069/1000000),[0,1]),((-36069/1000000),[0,6]),((813579/1000000),[1,7])]⟩,
   ⟨.quadSupport (3,6,1,0) true (.original (.scalar 79)) [7] (.opposite [7] [7] 12),[((87347/250000),[0]),((191653/250000),[0,6]),((87347/250000),[2,6]),((-87347/250000),[7])]⟩,
   ⟨.quadSupport (7,3,4,1) false (.original (.scalar 60)) [6] (.opposite [] [6] (149/20)),[((5762517/149500000),[0]),((13857/20000),[0,3]),((-13667949/18687500),[0,8]),((5762517/149500000),[2,8]),((-13857/20000),[3,9]),((13857/20000),[8]),((-5762517/149500000),[9])]⟩,
   ⟨.quadSupport (7,2,3,9) false (.original (.scalar 73)) [6] (.opposite [6] [6] 12),[((581/1000),[1,9]),((-581/1000),[1,13]),((279/250),[2,8]),((-279/250),[2,12]),((-107/200),[8,13]),((-279/250),[9]),((107/200),[9,12]),((279/250),[13])]⟩]

def polynomialsRootpmpppp : List Polynomial := factorsRootpmpppp.map PhysicalFactor.polynomial

theorem factorsRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : ∀ p ∈ polynomialsRootpmpppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpppp_sound S hp) (signsRootpmpppp_sound S hp) (recordsRootpmpppp_sound S hp)
  decide +kernel

def midRootpmpppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmpppp : Box := [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((317131/1000000),(86563/100000)),((485251/1000000),(864527/1000000)),((174723/1000000),(109213/200000)),((38053/125000),(45417/62500)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmpppp : List Cut := [
   ⟨35,11,true,(105749/1000000)⟩,
   ⟨41,12,true,(10571/100000)⟩,
   ⟨36,5,true,(105749/1000000)⟩,
   ⟨42,4,true,(10571/100000)⟩,
   ⟨43,6,true,(317131/1000000)⟩,
   ⟨16,8,false,(176047/250000)⟩,
   ⟨27,7,true,(485251/1000000)⟩,
   ⟨31,9,false,(742899/1000000)⟩,
   ⟨37,8,false,(35021/62500)⟩,
   ⟨37,9,true,(38053/125000)⟩,
   ⟨54,3,true,(46171/100000)⟩,
   ⟨56,9,false,(45417/62500)⟩,
   ⟨13,1,true,(46171/100000)⟩,
   ⟨37,8,false,(109213/200000)⟩]

theorem midRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : midRootpmpppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppp) : boxRootpmpppp.Holds x := by
  have hb := midRootpmpppp_sound S hp
  have hf := factorsRootpmpppp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((317131/1000000),(86563/100000)),((485251/1000000),(864527/1000000)),((174723/1000000),(109213/200000)),((38053/125000),(45417/62500)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpppp.drop 0).take 14) (by decide +kernel)
  exact b0

def combinationRootpmpppp : Combination := ⟨[.coordinate 0 true,.coordinate 0 false,.physical 49,.coordinate 7 false,.physical 50,.coordinate 12 false,.physical 51,.coordinate 1 true,.coordinate 11 false,.coordinate 3 true,.coordinate 8 true,.coordinate 9 false,.coordinate 2 true,.coordinate 10 false,.coordinate 6 true,.coordinate 11 true,.coordinate 6 false,.physical 38,.coordinate 2 false,.coordinate 13 false,.coordinate 7 true,.coordinate 1 false,.coordinate 13 true,.coordinate 9 true,.coordinate 10 true,.coordinate 3 false,.coordinate 12 true,.coordinate 8 false,.physical 34,.physical 33,.physical 45,.physical 40,.physical 14,.physical 11,.physical 15,.physical 6,.physical 19,.physical 29,.physical 5,.physical 26,.physical 7,.physical 30,.physical 22,.physical 20,.physical 24,.physical 8,.physical 4,.physical 39,.physical 25,.physical 28,.physical 46,.physical 18,.physical 27,.physical 31,.physical 48,.physical 9,.physical 37,.physical 10,.physical 23,.physical 44,.physical 32,.physical 17,.physical 21,.physical 47,.physical 62,.physical 52,.physical 63,.physical 0,.physical 1,.physical 64,.physical 53,.physical 2,.physical 3,.physical 61,.physical 65,.physical 55,.physical 56,.physical 57,.physical 58,.physical 66,.physical 59,.physical 60,.physical 12,.physical 13],
   [(6,[0,1,2]),
    (6,[0,3,4]),
    (23,[0,5,6]),
    (3,[7,7,8]),
    (4,[7,8,9]),
    (76,[7,8,10]),
    (8,[3,7,11]),
    (3,[6,7,8]),
    (32,[5,6,7]),
    (7,[4,6,7]),
    (2,[12,12,13]),
    (9,[1,12,14]),
    (7,[10,12,13]),
    (5,[12,13,15]),
    (2,[4,12,16]),
    (7,[5,12,13]),
    (3,[12,13,17]),
    (3,[8,9,10]),
    (13,[9,18,19]),
    (3,[6,8,9]),
    (32,[1,14,15]),
    (18,[1,1,14]),
    (7,[6,6,14]),
    (2,[4,10,20]),
    (6,[1,1,20]),
    (11,[19,20,21]),
    (13,[5,6,20]),
    (12,[4,5,20]),
    (37,[4,10,15]),
    (7,[10,13,22]),
    (1,[1,10,21]),
    (18,[1,4,10]),
    (10,[10,19,21]),
    (2,[3,10,13]),
    (4,[3,6,10]),
    (26,[10,13,17]),
    (8,[2,6,10]),
    (8,[2,23,24]),
    (25,[2,15,23]),
    (60,[4,23,25]),
    (18,[4,5,23]),
    (2,[1,19,24]),
    (3,[19,21,24]),
    (7,[19,24,25]),
    (3,[15,15,21]),
    (3,[15,15,25]),
    (1,[13,15,22]),
    (3,[4,5,15]),
    (3,[3,6,26]),
    (7,[11,13,26]),
    (10,[2,11,22]),
    (4,[2,8,22]),
    (10,[2,4,22]),
    (16,[1,4,25]),
    (1,[1,11,13]),
    (1,[1,6,13]),
    (1,[1,4,5]),
    (2,[1,2,4]),
    (6,[16,19,21]),
    (11,[3,13,21]),
    (6,[16,18,19]),
    (12,[2,3,18]),
    (22,[2,17,18]),
    (2,[3,13,25]),
    (5,[11,13,25]),
    (2,[11,13,16]),
    (11,[5,6,16]),
    (6,[4,16,19]),
    (32,[3,13,17]),
    (28,[2,3,8]),
    (21,[2,3,6]),
    (10,[2,3,4]),
    (4,[19,27,28]),
    (5,[2,17,27]),
    (11,[2,8,11]),
    (1,[6,13,19]),
    (3,[2,8,17]),
    (47,[13,29]),
    (22,[2,30]),
    (2,[2,31]),
    (4,[32]),
    (53,[14,32]),
    (47,[20,32]),
    (1,[23,32]),
    (3,[15,32]),
    (8,[27,32]),
    (37,[5,32]),
    (3,[28,32]),
    (30,[32,33]),
    (23,[13,34]),
    (3,[19,35]),
    (2,[14,36]),
    (3,[15,36]),
    (1,[22,36]),
    (45,[3,36]),
    (23,[27,36]),
    (24,[5,36]),
    (4,[28,36]),
    (66,[19,37]),
    (16,[13,38]),
    (4,[19,39]),
    (16,[13,40]),
    (19,[11,41]),
    (23,[6,41]),
    (35,[0,42]),
    (3,[7,42]),
    (2,[12,42]),
    (86,[10,42]),
    (1,[11,42]),
    (1,[8,42]),
    (10,[19,43]),
    (20,[0,44]),
    (2,[10,44]),
    (6,[11,44]),
    (73,[8,44]),
    (11,[4,44]),
    (1,[19,45]),
    (2,[19,46]),
    (6,[13,47]),
    (100,[48]),
    (2,[14,48]),
    (79,[24,48]),
    (47,[22,48]),
    (23,[25,48]),
    (15,[3,48]),
    (37,[8,48]),
    (33,[5,48]),
    (1,[19,49]),
    (63,[12,50]),
    (1,[15,50]),
    (11,[22,50]),
    (43,[1,50]),
    (8,[28,50]),
    (14,[12,51]),
    (7,[23,51]),
    (2,[25,51]),
    (72,[8,51]),
    (10,[4,51]),
    (5,[12,52]),
    (17,[23,52]),
    (55,[24,52]),
    (3,[15,52]),
    (9,[1,52]),
    (54,[21,52]),
    (2,[25,52]),
    (22,[27,52]),
    (74,[5,52]),
    (44,[53]),
    (1,[20,53]),
    (84,[16,53]),
    (9,[27,53]),
    (62,[28,53]),
    (1,[33,53]),
    (78,[54]),
    (1,[15,54]),
    (2,[25,54]),
    (2,[27,54]),
    (56,[54,55]),
    (2,[33,54]),
    (2,[14,56]),
    (47,[24,56]),
    (36,[15,56]),
    (36,[21,56]),
    (6,[3,56]),
    (33,[5,56]),
    (41,[17,56]),
    (1,[4,56]),
    (30,[13,57]),
    (2,[23,58]),
    (1,[2,59]),
    (46,[12,60]),
    (2,[9,60]),
    (37,[24,60]),
    (23,[22,60]),
    (17,[1,60]),
    (56,[28,60]),
    (42,[13,61]),
    (3,[13,62]),
    (2,[12,63]),
    (9,[1,63]),
    (46,[21,63]),
    (4,[19,64]),
    (11,[2,64]),
    (3,[8,65]),
    (14,[19,66]),
    (67,[19,67]),
    (19,[2,68]),
    (10,[13,69]),
    (9,[2,70]),
    (16,[19,71]),
    (73,[19,72]),
    (1,[1,73]),
    (17,[19,74]),
    (31,[10,75]),
    (63,[14,76]),
    (8,[10,77]),
    (2,[10,78]),
    (13,[13,79]),
    (46,[0,80]),
    (11,[20,80]),
    (60,[7,81]),
    (33,[9,81]),
    (9,[19,82]),
    (20,[27,83]),
    (9,[5,83])]⟩

theorem terminalRootpmpppp_checked : combinationRootpmpppp.check polynomialsRootpmpppp boxRootpmpppp = true := by decide +kernel

theorem caseRootpmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpppp) : False :=
  Combination.false_of_check (boxRootpmpppp_sound S hp) (factorsRootpmpppp_sound S hp) terminalRootpmpppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
