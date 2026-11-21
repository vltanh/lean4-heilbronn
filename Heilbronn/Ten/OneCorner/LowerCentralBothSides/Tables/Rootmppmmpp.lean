module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmmpp. -/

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

def pathRootmppmmpp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true]

def inputRootmppmmpp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : inputRootmppmmpp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmmpp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,7,9⟩ (Bracket.fact (5,0,9) false),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨0,1,6,7,9⟩ (Bracket.fact (0,6,9) true)]

def tableRootmppmmpp : List SFact := conclusions (initial ++ pathRootmppmmpp) traceRootmppmmpp

theorem signsRootmppmmpp_checked :
    replaySigns inputRootmppmmpp (initial ++ pathRootmppmmpp) traceRootmppmmpp = some tableRootmppmmpp := by decide +kernel

theorem signsRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : AllHold (SFact.Holds V) tableRootmppmmpp :=
  S.stage_signs hp (inputRootmppmmpp_sound S hp) signsRootmppmmpp_checked

def seedsRootmppmmpp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5,6],(347/500)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(103/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,2,7) true .box,(813579/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(897/1000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,4,8) false .box,(217171/250000))]

def ancestorsRootmppmmpp : Array Endpoint := #[
   ]

theorem seedsRootmppmmpp_checked :
    (seedsRootmppmmpp.all (fun (b,v) => b.check inputRootmppmmpp tableRootmppmmpp ancestorsRootmppmmpp v)) = true := by decide +kernel

def stepsRootmppmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [29,23,8],⟨26,false,(627579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,7⟩)) [4,7,2,8,35],⟨57,true,(7289/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [13,15,11,17,33],⟨169,true,(96421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [20,12,21,10,32],⟨248,true,(103989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [38,14,26,10,34],⟨234,true,(107697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [22,35,7],⟨25,false,(441579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,37],⟨129,true,(282421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,4,9) [5,6,7] true)) [31],⟨249,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [14],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [39],⟨124,false,(892303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [10],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [41,15,11,17,44],⟨169,true,(48999/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [39,12,21,10,43],⟨248,true,(16399/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [47,14,26,10,34],⟨234,true,(58217/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,46],⟨129,true,(141999/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [48],⟨124,false,(441783/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [49,15,11,17,50],⟨169,true,(19893/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [48,12,21,10,43],⟨248,true,(33643/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [52,14,26,10,34],⟨234,true,(117519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,51],⟨129,true,(57093/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [53],⟨124,false,(882481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [54,15,11,17,55],⟨169,true,(100051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [53,12,21,10,43],⟨248,true,(8437/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [57,14,26,10,34],⟨234,true,(58827/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,56],⟨129,true,(286051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [58],⟨124,false,(441173/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [59,15,11,17,60],⟨169,true,(25063/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [58,12,21,10,43],⟨248,true,(27009/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [62,14,26,10,34],⟨234,true,(117671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,61],⟨129,true,(71563/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [63],⟨124,false,(882329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [64,15,11,17,65],⟨169,true,(100317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [63,12,21,10,43],⟨248,true,(135051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [67,14,26,10,34],⟨234,true,(117673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,66],⟨129,true,(286317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [68],⟨124,false,(882327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [69,15,11,17,70],⟨169,true,(50169/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,71],⟨129,true,(143169/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [72,15,11,17,70],⟨169,true,(20069/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,73],⟨129,true,(57269/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [74,15,11,17,70],⟨169,true,(100347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,75],⟨129,true,(286347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [9,17,76,14,70],⟨139,true,(25951/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [76,15,11,17,70],⟨169,true,(25087/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,78],⟨129,true,(71587/250000)⟩⟩]

def recordsRootmppmmpp : Array Endpoint := recordsThrough seedsRootmppmmpp stepsRootmppmmpp 45

theorem recordsRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : RecordsHold A recordsRootmppmmpp := by
  have hsigns := signsRootmppmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmpp_sound S hp) records_empty seedsRootmppmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmpp stepsRootmppmmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmpp stepsRootmppmmpp 45) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmmpp.drop 24).take 21) (by decide +kernel)
  exact h1

def factorsRootmppmmpp : List PhysicalFactor := [
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 70)) [6,7] 10 79 17 42,[((-5811477/500000000),[]),((-95327/1000000),[0,1]),((-787/1000),[0,3]),((882327/1000000),[0,12]),((95327/1000000),[1,13]),((787/1000),[3,13]),((-787/1000),[12])]⟩,
   ⟨.endpoint (2,3,4) true 45,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (1,2,3) true 43,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,2,8) true 30,[((21/50),[]),((-1),[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 40,[((441579/1000000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,6) false 22,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,9) false 24,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 25,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,8) true 26,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 28,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 27,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,4) true 10,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,8) true 12,[((-279/1000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 79,[((-71587/250000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 11,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,9) true 77,[((-25951/200000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,7) false 16,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 15,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,9) true 19,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,8) true 18,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,7) true 4,[((-347/500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 6,[((-347/500),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 3,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 36,[((-7289/62500),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) true 7,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (1,2,4,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,8,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 70)) [6,7] (.standard 1),[((-32679/1000000),[0,1]),((-53103/62500),[0,3]),((882327/1000000),[0,12]),((32679/1000000),[1,13]),((53103/62500),[3,13]),((-53103/62500),[12])]⟩]

def polynomialsRootmppmmpp : List Polynomial := factorsRootmppmmpp.map PhysicalFactor.polynomial

theorem factorsRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : ∀ p ∈ polynomialsRootmppmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmpp_sound S hp) (signsRootmppmmpp_sound S hp) (recordsRootmppmmpp_sound S hp)
  decide +kernel

def midRootmppmmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmmpp : Box := [((161441/200000),(211297/250000)),((406151/500000),(10253/12500)),((617817/1000000),(326397/500000)),((155981/200000),(823257/1000000)),((293093/1000000),(272951/500000)),((113381/1000000),(386183/1000000)),((45823/100000),(506833/1000000)),((12987/31250),(464187/1000000)),((566019/1000000),(75207/125000)),((846093/1000000),(854361/1000000)),((98967/100000),1),((141283/1000000),(170417/1000000)),((158831/1000000),(54749/250000)),((243011/250000),1)]

def cutsRootmppmmpp : List Cut := [
   ⟨23,11,true,(105749/1000000)⟩,
   ⟨24,1,true,(347/500)⟩,
   ⟨27,12,true,(10571/100000)⟩,
   ⟨5,2,true,(40967/100000)⟩,
   ⟨5,10,true,(209123/250000)⟩,
   ⟨5,11,false,(287919/500000)⟩,
   ⟨1,3,true,(13337/31250)⟩,
   ⟨2,2,false,(80843/100000)⟩,
   ⟨12,3,true,(131169/250000)⟩,
   ⟨25,5,true,(105749/1000000)⟩,
   ⟨28,4,true,(10571/100000)⟩,
   ⟨26,7,true,(317247/1000000)⟩,
   ⟨19,7,false,(778403/1000000)⟩,
   ⟨22,1,true,(400953/500000)⟩,
   ⟨22,9,true,(789139/1000000)⟩,
   ⟨8,8,false,(152993/200000)⟩,
   ⟨10,12,false,(54799/125000)⟩,
   ⟨20,8,true,(253859/1000000)⟩,
   ⟨7,6,false,(646519/1000000)⟩,
   ⟨21,7,false,(716293/1000000)⟩,
   ⟨11,8,false,(697321/1000000)⟩,
   ⟨30,4,true,(32813/200000)⟩,
   ⟨29,4,true,(10361/62500)⟩,
   ⟨32,0,true,(400953/500000)⟩,
   ⟨33,3,true,(73841/125000)⟩,
   ⟨38,13,true,(164253/200000)⟩,
   ⟨0,13,true,(827709/1000000)⟩,
   ⟨35,11,false,(57119/100000)⟩,
   ⟨36,2,false,(690887/1000000)⟩,
   ⟨37,7,false,(305633/500000)⟩,
   ⟨3,11,false,(523753/1000000)⟩,
   ⟨5,1,false,(105133/125000)⟩,
   ⟨5,2,true,(575223/1000000)⟩,
   ⟨5,10,true,(241709/250000)⟩,
   ⟨5,11,false,(221413/1000000)⟩,
   ⟨13,11,true,(65297/500000)⟩,
   ⟨12,3,true,(65767/100000)⟩,
   ⟨14,12,true,(149317/1000000)⟩,
   ⟨9,3,false,(106539/125000)⟩,
   ⟨16,13,true,(208071/250000)⟩,
   ⟨18,0,false,(867709/1000000)⟩,
   ⟨18,12,false,(191419/500000)⟩,
   ⟨18,13,true,(37829/40000)⟩,
   ⟨25,5,true,(55287/500000)⟩,
   ⟨4,5,false,(275331/500000)⟩,
   ⟨26,7,true,(165861/500000)⟩,
   ⟨15,6,true,(306613/1000000)⟩,
   ⟨22,9,true,(165029/200000)⟩,
   ⟨8,8,false,(86771/125000)⟩,
   ⟨10,3,true,(337671/500000)⟩,
   ⟨10,12,false,(320443/1000000)⟩,
   ⟨20,8,true,(48699/100000)⟩,
   ⟨7,6,false,(575363/1000000)⟩,
   ⟨21,7,false,(576547/1000000)⟩,
   ⟨11,8,false,(657383/1000000)⟩,
   ⟨30,4,true,(220109/1000000)⟩,
   ⟨31,3,false,(105133/125000)⟩,
   ⟨34,4,false,(589981/1000000)⟩,
   ⟨34,5,false,(101077/200000)⟩,
   ⟨36,2,false,(41657/62500)⟩,
   ⟨37,7,false,(566499/1000000)⟩,
   ⟨5,1,false,(413233/500000)⟩,
   ⟨5,2,true,(150017/250000)⟩,
   ⟨5,10,true,(245063/250000)⟩,
   ⟨5,11,false,(98519/500000)⟩,
   ⟨13,11,true,(133571/1000000)⟩,
   ⟨14,12,true,(152923/1000000)⟩,
   ⟨9,3,false,(418927/500000)⟩,
   ⟨18,0,false,(43211/50000)⟩,
   ⟨18,13,true,(949059/1000000)⟩,
   ⟨25,5,true,(112527/1000000)⟩,
   ⟨26,7,true,(337581/1000000)⟩,
   ⟨15,6,true,(17569/50000)⟩,
   ⟨15,7,true,(85629/250000)⟩,
   ⟨22,9,true,(839719/1000000)⟩,
   ⟨10,3,true,(733153/1000000)⟩,
   ⟨10,9,false,(43211/50000)⟩,
   ⟨10,12,false,(32203/125000)⟩,
   ⟨20,8,true,(62333/125000)⟩,
   ⟨20,13,true,(238043/250000)⟩,
   ⟨17,8,true,(533743/1000000)⟩,
   ⟨17,9,false,(214939/250000)⟩,
   ⟨7,6,false,(538629/1000000)⟩,
   ⟨21,7,false,(268393/500000)⟩,
   ⟨11,8,false,(31629/50000)⟩,
   ⟨30,4,true,(246913/1000000)⟩,
   ⟨31,3,false,(413233/500000)⟩,
   ⟨34,4,false,(140319/250000)⟩,
   ⟨34,5,false,(44873/100000)⟩,
   ⟨36,0,false,(860143/1000000)⟩,
   ⟨36,2,false,(329879/500000)⟩,
   ⟨5,1,false,(823257/1000000)⟩,
   ⟨5,2,true,(120609/200000)⟩,
   ⟨5,10,true,(982971/1000000)⟩,
   ⟨5,11,false,(47571/250000)⟩,
   ⟨13,11,true,(1693/12500)⟩,
   ⟨14,12,true,(30743/200000)⟩,
   ⟨25,5,true,(22593/200000)⟩,
   ⟨15,6,true,(381093/1000000)⟩,
   ⟨15,7,true,(1517/4000)⟩,
   ⟨22,1,true,(161441/200000)⟩,
   ⟨22,9,true,(842993/1000000)⟩,
   ⟨10,3,true,(149209/200000)⟩,
   ⟨10,12,false,(29267/125000)⟩,
   ⟨20,0,false,(429427/500000)⟩,
   ⟨20,13,true,(479453/500000)⟩,
   ⟨17,8,true,(566019/1000000)⟩,
   ⟨17,9,false,(854361/1000000)⟩,
   ⟨7,6,false,(506833/1000000)⟩,
   ⟨21,7,false,(511067/1000000)⟩,
   ⟨11,3,true,(155981/200000)⟩,
   ⟨11,7,false,(464187/1000000)⟩,
   ⟨11,8,false,(75207/125000)⟩,
   ⟨30,4,true,(293093/1000000)⟩,
   ⟨30,5,false,(439623/1000000)⟩,
   ⟨6,4,false,(272951/500000)⟩,
   ⟨31,3,false,(823257/1000000)⟩,
   ⟨32,0,true,(161441/200000)⟩,
   ⟨34,5,false,(386183/1000000)⟩,
   ⟨36,0,false,(2139/2500)⟩,
   ⟨36,2,false,(326397/500000)⟩,
   ⟨5,1,false,(10253/12500)⟩,
   ⟨5,2,true,(617817/1000000)⟩,
   ⟨5,10,true,(98967/100000)⟩,
   ⟨5,11,false,(170417/1000000)⟩,
   ⟨13,11,true,(141283/1000000)⟩,
   ⟨14,12,true,(158831/1000000)⟩,
   ⟨25,5,true,(113381/1000000)⟩,
   ⟨15,6,true,(45823/100000)⟩,
   ⟨15,7,true,(12987/31250)⟩,
   ⟨22,1,true,(406151/500000)⟩,
   ⟨22,9,true,(846093/1000000)⟩,
   ⟨10,12,false,(54749/250000)⟩,
   ⟨20,0,false,(211297/250000)⟩,
   ⟨20,13,true,(243011/250000)⟩]

theorem midRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : midRootmppmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : boxRootmppmmpp.Holds x := by
  have hb := midRootmppmmpp_sound S hp
  have hf := factorsRootmppmmpp_sound S hp
  have b0 : Box.Holds [((400953/500000),(10997/12500)),((400953/500000),(105133/125000)),((40967/100000),(690887/1000000)),((73841/125000),(10993/12500)),((10361/62500),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(646519/1000000)),((317247/1000000),(305633/500000)),((253859/1000000),(697321/1000000)),((789139/1000000),(432719/500000)),((209123/250000),1),((105749/1000000),(523753/1000000)),((10571/100000),(54799/125000)),((827709/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((400953/500000),(867709/1000000)),((400953/500000),(413233/500000)),((150017/250000),(41657/62500)),((337671/500000),(105133/125000)),((220109/1000000),(589981/1000000)),((55287/500000),(101077/200000)),((306613/1000000),(575363/1000000)),((165861/500000),(566499/1000000)),((48699/100000),(657383/1000000)),((165029/200000),(432719/500000)),((245063/250000),1),((65297/500000),(221413/1000000)),((149317/1000000),(320443/1000000)),((37829/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((400953/500000),(860143/1000000)),((400953/500000),(823257/1000000)),((120609/200000),(329879/500000)),((733153/1000000),(413233/500000)),((246913/1000000),(140319/250000)),((112527/1000000),(44873/100000)),((17569/50000),(538629/1000000)),((85629/250000),(268393/500000)),((533743/1000000),(31629/50000)),((839719/1000000),(214939/250000)),((982971/1000000),1),((1693/12500),(47571/250000)),((152923/1000000),(32203/125000)),((238043/250000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmmpp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((161441/200000),(2139/2500)),((161441/200000),(10253/12500)),((617817/1000000),(326397/500000)),((155981/200000),(823257/1000000)),((293093/1000000),(272951/500000)),((113381/1000000),(386183/1000000)),((381093/1000000),(506833/1000000)),((1517/4000),(464187/1000000)),((566019/1000000),(75207/125000)),((842993/1000000),(854361/1000000)),((98967/100000),1),((141283/1000000),(170417/1000000)),((158831/1000000),(29267/125000)),((479453/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootmppmmpp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((161441/200000),(211297/250000)),((406151/500000),(10253/12500)),((617817/1000000),(326397/500000)),((155981/200000),(823257/1000000)),((293093/1000000),(272951/500000)),((113381/1000000),(386183/1000000)),((45823/100000),(506833/1000000)),((12987/31250),(464187/1000000)),((566019/1000000),(75207/125000)),((846093/1000000),(854361/1000000)),((98967/100000),1),((141283/1000000),(170417/1000000)),((158831/1000000),(54749/250000)),((243011/250000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootmppmmpp.drop 128).take 7) (by decide +kernel)
  exact b4

theorem terminalRootmppmmpp_checked : emptyBox polynomialsRootmppmmpp[17]! boxRootmppmmpp = true := by decide +kernel

theorem caseRootmppmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmpp) : False :=
  by
  apply emptyBox_sound terminalRootmppmmpp_checked (boxRootmppmmpp_sound S hp)
  apply factorsRootmppmmpp_sound S hp
  exact List.getElem_mem (l := polynomialsRootmppmmpp) (n := 17) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
