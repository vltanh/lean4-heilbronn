module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmmpp. -/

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

def pathRootpmmmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) true,Bracket.fact (6,7,8) true]

def inputRootpmmmpp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : inputRootpmmmpp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmmpp : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,1,2,6,8⟩ (Bracket.fact (7,1,6) false),
   .plucker ⟨9,1,2,6,7⟩ (Bracket.fact (9,6,7) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false)]

def tableRootpmmmpp : List SFact := conclusions (initial ++ pathRootpmmmpp) traceRootpmmmpp

theorem signsRootpmmmpp_checked :
    replaySigns inputRootpmmmpp (initial ++ pathRootpmmmpp) traceRootpmmmpp = some tableRootpmmmpp := by decide +kernel

theorem signsRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : AllHold (SFact.Holds V) tableRootpmmmpp :=
  S.stage_signs hp (inputRootpmmmpp_sound S hp) signsRootpmmmpp_checked

def seedsRootpmmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,8) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,2,7) true .box,(813579/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,4) true .box,(53851/62500)),
   (.cap (0,3,8) false .box,(237203/299000)),
   (.cap (0,3,9) true .box,(71867/74750)),
   (.cap (0,6,9) true .box,(80125707/89401000)),
   (.cap (1,2,4) true .box,(897/1000))]

def ancestorsRootpmmmpp : Array Endpoint := #[
   ]

theorem seedsRootpmmmpp_checked :
    (seedsRootpmmmpp.all (fun (b,v) => b.check inputRootpmmmpp tableRootpmmmpp ancestorsRootpmmmpp v)) = true := by decide +kernel

def stepsRootpmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [33,20,11],⟨17,false,(627579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [43,19,10],⟨15,false,(441579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [42,24,13],⟨147,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,9))) [34,2,41],⟨169,false,(622251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,8,3,1) [5,6,7] false)) [39],⟨13,true,(14291/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [18,2,17,5,46],⟨14,true,(58811/500000)⟩⟩]

def recordsRootpmmmpp : Array Endpoint := recordsThrough seedsRootpmmmpp stepsRootpmmmpp 6

theorem recordsRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : RecordsHold A recordsRootpmmmpp := by
  have hsigns := signsRootpmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmpp_sound S hp) records_empty seedsRootpmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmpp stepsRootpmmmpp 6) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmmpp.drop 0).take 6) (by decide +kernel)
  exact h0

def factorsRootpmmmpp : List PhysicalFactor := [
   ⟨.endpoint (1,4,7) false 45,[((711/1000),[]),((-1),[0,3]),(1,[0,8]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,2,4) true 35,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,3,4) true 38,[((-8649/62500),[]),(1,[2,3])]⟩,
   ⟨.endpoint (0,3,9) true 40,[((71867/74750),[]),(1,[2,12]),((-1),[13])]⟩,
   ⟨.endpoint (0,1,3) false 32,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (0,1,7) false 43,[((627579/1000000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 44,[((441579/1000000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,6,9) true 41,[((80125707/89401000),[]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 23,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 22,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 26,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 25,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 28,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 27,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 29,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,9) false 30,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 12,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,7) true 13,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 15,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,6) false 16,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 18,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 21,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,6,7) false 20,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/1000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,3) false 47,[((-14291/62500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,4) false 48,[((-58811/500000),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 3,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 4,[((-347/500),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,8) true 31,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,2,8,3) [6,7] false) true,[((-93/125),[]),(1,[0]),((-1),[0,1]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,8,4) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,3]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.quadSupport (2,7,1,0) true (.original (.scalar 36)) [5] (.opposite [5] [5] 12),[((302421/1000000),[0,1]),((813579/1000000),[0,8]),((-302421/1000000),[1,9])]⟩,
   ⟨.quadSupport (1,0,2,7) true (.original (.scalar 43)) [5] (.standard 0),[((88179/1000000),[0,1]),((2697/5000),[1,9])]⟩,
   ⟨.quadSupport (0,2,8,1) false (.original (.scalar 37)) [5,7] (.opposite [5,7] [7] (199/10)),[((-14307/10000),[0,1]),((18507/10000),[0,10])]⟩]

def polynomialsRootpmmmpp : List Polynomial := factorsRootpmmmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : ∀ p ∈ polynomialsRootpmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmpp_sound S hp) (signsRootpmmmpp_sound S hp) (recordsRootpmmmpp_sound S hp)
  decide +kernel

def midRootpmmmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmmpp : Box := [((12527/15625),(874881/1000000)),((300339/500000),(874881/1000000)),((71719/125000),(874881/1000000)),((300339/500000),(874881/1000000)),((13287/125000),(110157/200000)),((34809/200000),(304617/500000)),((3173/4000),(86563/100000)),((56831/200000),(706767/1000000)),((3189/10000),(337169/500000)),((114639/500000),(127687/200000)),((3173/4000),1),((13287/125000),(425063/1000000)),((65813/500000),(405829/1000000)),((937853/1000000),1)]

def cutsRootpmmmpp : List Cut := [
   ⟨25,11,true,(105749/1000000)⟩,
   ⟨30,0,true,(347/500)⟩,
   ⟨30,10,true,(788851/1000000)⟩,
   ⟨31,12,true,(10571/100000)⟩,
   ⟨17,2,true,(433439/1000000)⟩,
   ⟨21,3,true,(409631/1000000)⟩,
   ⟨21,13,true,(83653/100000)⟩,
   ⟨26,5,true,(105749/1000000)⟩,
   ⟨32,4,true,(10571/100000)⟩,
   ⟨33,0,true,(12527/15625)⟩,
   ⟨33,6,true,(788851/1000000)⟩,
   ⟨29,8,true,(317131/1000000)⟩,
   ⟨5,8,false,(782783/1000000)⟩,
   ⟨11,8,false,(176047/250000)⟩,
   ⟨20,7,false,(19669/25000)⟩,
   ⟨34,5,true,(33297/200000)⟩,
   ⟨22,9,false,(707149/1000000)⟩,
   ⟨36,7,true,(205013/1000000)⟩,
   ⟨19,12,true,(130507/1000000)⟩,
   ⟨21,0,false,(54739/62500)⟩,
   ⟨21,3,true,(599559/1000000)⟩,
   ⟨21,12,false,(102597/250000)⟩,
   ⟨21,13,true,(9369/10000)⟩,
   ⟨32,4,true,(21237/200000)⟩,
   ⟨6,4,false,(110157/200000)⟩,
   ⟨12,7,true,(226803/1000000)⟩,
   ⟨15,11,false,(27457/62500)⟩,
   ⟨14,7,false,(355459/500000)⟩,
   ⟨33,6,true,(198099/250000)⟩,
   ⟨29,8,true,(318557/1000000)⟩,
   ⟨11,8,false,(42431/62500)⟩,
   ⟨34,5,true,(10803/62500)⟩,
   ⟨22,9,false,(643771/1000000)⟩,
   ⟨39,2,false,(54739/62500)⟩,
   ⟨37,1,true,(599559/1000000)⟩,
   ⟨38,1,false,(54739/62500)⟩,
   ⟨41,2,true,(43563/100000)⟩,
   ⟨8,3,false,(54739/62500)⟩,
   ⟨25,11,true,(21237/200000)⟩,
   ⟨30,10,true,(198099/250000)⟩,
   ⟨17,2,true,(572561/1000000)⟩,
   ⟨19,12,true,(131401/1000000)⟩,
   ⟨21,0,false,(13673/15625)⟩,
   ⟨21,3,true,(600453/1000000)⟩,
   ⟨21,12,false,(101693/250000)⟩,
   ⟨21,13,true,(46883/50000)⟩,
   ⟨32,4,true,(26569/250000)⟩,
   ⟨12,7,true,(141689/500000)⟩,
   ⟨15,11,false,(26741/62500)⟩,
   ⟨14,7,false,(707583/1000000)⟩,
   ⟨33,6,true,(793077/1000000)⟩,
   ⟨29,8,true,(31883/100000)⟩,
   ⟨11,8,false,(675281/1000000)⟩,
   ⟨34,5,true,(43451/250000)⟩,
   ⟨22,9,false,(639487/1000000)⟩,
   ⟨39,2,false,(13673/15625)⟩,
   ⟨37,1,true,(600453/1000000)⟩,
   ⟨38,1,false,(13673/15625)⟩,
   ⟨8,3,false,(13673/15625)⟩,
   ⟨25,11,true,(26569/250000)⟩,
   ⟨30,10,true,(793077/1000000)⟩,
   ⟨17,2,true,(573513/1000000)⟩,
   ⟨19,12,true,(131587/1000000)⟩,
   ⟨21,0,false,(437457/500000)⟩,
   ⟨21,3,true,(600639/1000000)⟩,
   ⟨21,12,false,(20301/50000)⟩,
   ⟨21,13,true,(937819/1000000)⟩,
   ⟨32,4,true,(13287/125000)⟩,
   ⟨12,7,true,(283999/1000000)⟩,
   ⟨15,11,false,(42563/100000)⟩,
   ⟨14,7,false,(70693/100000)⟩,
   ⟨33,6,true,(39661/50000)⟩,
   ⟨29,8,true,(39861/125000)⟩,
   ⟨11,8,false,(674529/1000000)⟩,
   ⟨34,5,true,(43501/250000)⟩,
   ⟨22,9,false,(638643/1000000)⟩,
   ⟨39,2,false,(437457/500000)⟩,
   ⟨37,1,true,(600639/1000000)⟩,
   ⟨38,1,false,(437457/500000)⟩,
   ⟨8,3,false,(437457/500000)⟩,
   ⟨25,11,true,(13287/125000)⟩,
   ⟨30,10,true,(39661/50000)⟩,
   ⟨17,2,true,(573711/1000000)⟩,
   ⟨19,12,true,(65813/500000)⟩,
   ⟨21,0,false,(874881/1000000)⟩,
   ⟨21,3,true,(300339/500000)⟩,
   ⟨21,12,false,(202931/500000)⟩,
   ⟨21,13,true,(937853/1000000)⟩,
   ⟨12,7,true,(28413/100000)⟩,
   ⟨15,11,false,(425161/1000000)⟩,
   ⟨14,7,false,(706793/1000000)⟩,
   ⟨33,6,true,(3173/4000)⟩,
   ⟨29,8,true,(3189/10000)⟩,
   ⟨11,8,false,(674371/1000000)⟩,
   ⟨34,5,true,(34809/200000)⟩,
   ⟨22,9,false,(319233/500000)⟩,
   ⟨39,2,false,(874881/1000000)⟩,
   ⟨37,1,true,(300339/500000)⟩,
   ⟨38,1,false,(874881/1000000)⟩,
   ⟨8,3,false,(874881/1000000)⟩,
   ⟨30,10,true,(3173/4000)⟩,
   ⟨17,2,true,(71719/125000)⟩,
   ⟨21,12,false,(405829/1000000)⟩,
   ⟨12,7,true,(56831/200000)⟩,
   ⟨15,11,false,(425063/1000000)⟩,
   ⟨14,7,false,(706767/1000000)⟩,
   ⟨11,8,false,(337169/500000)⟩,
   ⟨22,9,false,(127687/200000)⟩]

theorem midRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : midRootpmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : boxRootpmmmpp.Holds x := by
  have hb := midRootpmmmpp_sound S hp
  have hf := factorsRootpmmmpp_sound S hp
  have b0 : Box.Holds [((12527/15625),(54739/62500)),((416203/1000000),(879439/1000000)),((433439/1000000),(879759/1000000)),((599559/1000000),(10993/12500)),((21237/200000),(110157/200000)),((10803/62500),(304617/500000)),((198099/250000),(86563/100000)),((226803/1000000),(355459/500000)),((318557/1000000),(42431/62500)),((114639/500000),(707149/1000000)),((788851/1000000),1),((105749/1000000),(27457/62500)),((130507/1000000),(102597/250000)),((9369/10000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((12527/15625),(437457/500000)),((600453/1000000),(13673/15625)),((573513/1000000),(13673/15625)),((600453/1000000),(13673/15625)),((26569/250000),(110157/200000)),((43451/250000),(304617/500000)),((793077/1000000),(86563/100000)),((141689/500000),(707583/1000000)),((31883/100000),(675281/1000000)),((114639/500000),(639487/1000000)),((793077/1000000),1),((26569/250000),(26741/62500)),((131587/1000000),(101693/250000)),((46883/50000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((12527/15625),(874881/1000000)),((600639/1000000),(437457/500000)),((573711/1000000),(437457/500000)),((300339/500000),(437457/500000)),((13287/125000),(110157/200000)),((34809/200000),(304617/500000)),((3173/4000),(86563/100000)),((28413/100000),(706793/1000000)),((3189/10000),(674371/1000000)),((114639/500000),(319233/500000)),((39661/50000),1),((13287/125000),(425161/1000000)),((65813/500000),(202931/500000)),((937853/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmmpp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((12527/15625),(874881/1000000)),((300339/500000),(874881/1000000)),((71719/125000),(874881/1000000)),((300339/500000),(874881/1000000)),((13287/125000),(110157/200000)),((34809/200000),(304617/500000)),((3173/4000),(86563/100000)),((56831/200000),(706767/1000000)),((3189/10000),(337169/500000)),((114639/500000),(127687/200000)),((3173/4000),1),((13287/125000),(425063/1000000)),((65813/500000),(405829/1000000)),((937853/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmmpp.drop 96).take 12) (by decide +kernel)
  exact b3

def combinationRootpmmmpp : Combination := ⟨[.coordinate 1 false,.coordinate 13 false,.coordinate 0 true,.physical 38,.coordinate 3 true,.coordinate 8 true,.coordinate 10 false,.physical 37,.coordinate 11 true,.coordinate 6 false,.coordinate 0 false,.coordinate 3 false,.coordinate 7 false,.coordinate 8 false,.coordinate 9 false,.physical 24,.coordinate 1 true,.coordinate 6 true,.physical 39,.coordinate 12 false,.coordinate 2 true,.coordinate 10 true,.coordinate 11 false,.coordinate 12 true,.coordinate 2 false,.coordinate 7 true,.coordinate 9 true,.coordinate 13 true,.physical 27,.physical 1,.physical 4,.physical 2,.physical 3,.physical 28,.physical 9,.physical 13,.physical 21,.physical 12,.physical 15,.physical 14,.physical 16,.physical 33,.physical 10,.physical 18,.physical 0,.physical 35,.physical 11,.physical 22,.physical 36,.physical 7,.physical 23,.physical 44,.physical 45,.physical 46,.physical 40,.physical 42,.physical 43],
   [(310,[0,1]),
    (2545,[2,2,3]),
    (3893,[2,3,4]),
    (5194,[2,5,6]),
    (2663,[2,5,7]),
    (567,[2,8,9]),
    (671,[2,6,10]),
    (1166,[2,6,11]),
    (697,[2,3,12]),
    (1841,[2,3,13]),
    (2771,[2,7,14]),
    (1792,[1,2,15]),
    (726,[16,17,18]),
    (456,[16,18,19]),
    (953,[1,7,16]),
    (704,[15,16,18]),
    (1170,[7,16,18]),
    (2752,[5,6,20]),
    (3487,[6,9,20]),
    (38,[6,14,20]),
    (329,[3,3,20]),
    (4310,[1,4,17]),
    (98,[4,18,21]),
    (734,[4,10,18]),
    (5508,[0,1,4]),
    (3386,[4,6,12]),
    (2117,[1,3,4]),
    (2592,[17,17,18]),
    (6354,[5,17,22]),
    (10000,[7,8,17]),
    (105,[3,8,17]),
    (6750,[14,17,23]),
    (2055,[0,10,17]),
    (58,[10,17,24]),
    (2963,[10,11,17]),
    (567,[10,14,17]),
    (4716,[3,10,17]),
    (275,[7,12,17]),
    (6750,[1,13,17]),
    (4049,[7,14,17]),
    (5042,[1,15,17]),
    (4963,[7,17,18]),
    (965,[7,8,25]),
    (1975,[6,7,25]),
    (697,[3,3,25]),
    (720,[5,5,22]),
    (4893,[5,18,21]),
    (2475,[5,10,10]),
    (1659,[5,10,14]),
    (1683,[0,5,18]),
    (5962,[5,9,18]),
    (5962,[5,6,12]),
    (720,[5,6,14]),
    (303,[5,14,22]),
    (5022,[5,7,22]),
    (342,[0,1,26]),
    (924,[3,11,26]),
    (392,[6,9,26]),
    (151,[3,6,26]),
    (1436,[3,7,26]),
    (163,[3,3,26]),
    (1069,[1,13,21]),
    (58,[14,18,21]),
    (965,[3,8,23]),
    (965,[0,1,8]),
    (965,[7,8,18]),
    (9220,[3,10,23]),
    (2295,[3,23,24]),
    (2300,[14,14,23]),
    (1252,[6,14,27]),
    (1808,[10,10,10]),
    (329,[10,10,24]),
    (163,[10,10,14]),
    (6061,[3,10,11]),
    (411,[7,10,12]),
    (818,[1,10,13]),
    (76,[10,15,18]),
    (1708,[0,1,9]),
    (914,[0,6,12]),
    (983,[0,7,12]),
    (97,[0,14,18]),
    (1055,[0,1,6]),
    (3300,[0,1,28]),
    (2538,[6,11,14]),
    (683,[1,6,11]),
    (2592,[6,9,12]),
    (5655,[6,9,15]),
    (5655,[6,9,29]),
    (392,[6,9,30]),
    (444,[3,9,18]),
    (1533,[3,12,13]),
    (868,[3,6,12]),
    (1973,[3,12,19]),
    (2300,[1,13,14]),
    (338,[3,13,14]),
    (1252,[1,13,22]),
    (416,[3,13,22]),
    (4049,[7,13,18]),
    (303,[6,14,14]),
    (1069,[6,14,19]),
    (2033,[6,14,15]),
    (2484,[6,7,14]),
    (14,[1,3,6]),
    (255,[3,6,28]),
    (96,[3,6,30]),
    (953,[1,3,15]),
    (136,[15,15,18]),
    (192,[3,3,28]),
    (930,[3,3,30]),
    (822,[6,31]),
    (3118,[1,31]),
    (1045,[6,32]),
    (3754,[1,33]),
    (1973,[25,34]),
    (1683,[5,34]),
    (965,[23,34]),
    (5260,[9,34]),
    (97,[14,34]),
    (80,[21,35]),
    (823,[10,35]),
    (1973,[9,35]),
    (187,[15,35]),
    (3118,[20,36]),
    (6282,[17,36]),
    (412,[26,36]),
    (602,[21,36]),
    (1973,[27,36]),
    (6910,[0,36]),
    (1973,[12,36]),
    (965,[22,36]),
    (7365,[28,36]),
    (1855,[3,36]),
    (868,[10,37]),
    (1973,[24,37]),
    (275,[9,37]),
    (5640,[4,38]),
    (5962,[5,38]),
    (2867,[9,38]),
    (2554,[16,39]),
    (4640,[21,39]),
    (965,[8,39]),
    (1561,[10,39]),
    (275,[9,39]),
    (4049,[13,39]),
    (1973,[1,40]),
    (228,[2,41]),
    (1641,[20,41]),
    (8592,[4,41]),
    (2592,[9,41]),
    (1929,[13,41]),
    (2100,[14,41]),
    (406,[22,41]),
    (6282,[19,41]),
    (4932,[3,41]),
    (582,[2,42]),
    (1416,[16,42]),
    (1571,[4,42]),
    (2938,[8,42]),
    (4049,[13,42]),
    (1973,[19,42]),
    (265,[15,42]),
    (8283,[17,43]),
    (338,[5,43]),
    (97,[8,43]),
    (2070,[27,43]),
    (2359,[11,43]),
    (2300,[14,43]),
    (1272,[15,43]),
    (1965,[28,43]),
    (3112,[30,43]),
    (412,[1,44]),
    (1533,[3,45]),
    (1299,[46]),
    (6750,[17,46]),
    (1069,[21,46]),
    (412,[10,46]),
    (2300,[14,46]),
    (1038,[47]),
    (392,[17,47]),
    (720,[5,47]),
    (1252,[27,47]),
    (512,[10,47]),
    (662,[11,47]),
    (303,[14,47]),
    (605,[29,47]),
    (4360,[7,48]),
    (602,[6,49]),
    (311,[7,50]),
    (516,[6,51]),
    (207,[1,52]),
    (684,[1,53]),
    (1973,[1,54]),
    (965,[1,55]),
    (602,[6,56])]⟩

theorem terminalRootpmmmpp_checked : combinationRootpmmmpp.check polynomialsRootpmmmpp boxRootpmmmpp = true := by decide +kernel

theorem caseRootpmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmpp) : False :=
  Combination.false_of_check (boxRootpmmmpp_sound S hp) (factorsRootpmmmpp_sound S hp) terminalRootpmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
