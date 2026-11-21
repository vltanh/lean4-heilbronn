module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmppmpp. -/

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

def pathRootpmppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true]

def inputRootpmppmpp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : inputRootpmppmpp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmppmpp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,5),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true)]

def tableRootpmppmpp : List SFact := conclusions (initial ++ pathRootpmppmpp) traceRootpmppmpp

theorem signsRootpmppmpp_checked :
    replaySigns inputRootpmppmpp (initial ++ pathRootpmppmpp) traceRootpmppmpp = some tableRootpmppmpp := by decide +kernel

theorem signsRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : AllHold (SFact.Holds V) tableRootpmppmpp :=
  S.stage_signs hp (inputRootpmppmpp_sound S hp) signsRootpmppmpp_checked

def seedsRootpmppmpp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,7) false [],(93/1000)),
   (.cost (0,1,8) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,3,8) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,5) false [7],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,8) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,3,4) true .box,(53851/62500))]

def ancestorsRootpmppmpp : Array Endpoint := #[
   ]

theorem seedsRootpmppmpp_checked :
    (seedsRootpmppmpp.all (fun (b,v) => b.check inputRootpmppmpp tableRootpmppmpp ancestorsRootpmppmpp v)) = true := by decide +kernel

def stepsRootpmppmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [28,19,1],⟨37,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [28,19,9],⟨17,false,(21/40)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,1,0,11,30],⟨15,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [27,0,16,10,29],⟨138,true,(52511/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,10,24,4,15,9,28],⟨278,true,(6923/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [13,5,32],⟨12,true,(14447/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [34,14,24],⟨128,true,(4637/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [16],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,0,19,35,37],⟨17,true,(63393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [25,0,33,4,37],⟨38,true,(54837/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [27,0,16,39,29],⟨138,true,(110421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,39,24,4,36,9,28],⟨278,true,(14753/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [19,28,38],⟨37,false,(338607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [41,14,24],⟨128,true,(38003/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,38,0,11,42],⟨15,true,(28179/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [25,0,40,4,37],⟨38,true,(11071/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [27,0,16,45,29],⟨138,true,(110757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,45,24,4,43,9,28],⟨278,true,(30097/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [13,5,44],⟨12,true,(74679/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [47,14,24],⟨128,true,(76597/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,0,19,48,37],⟨17,true,(128047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [25,0,46,4,37],⟨38,true,(4431/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [27,0,16,51,29],⟨138,true,(55389/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,51,24,4,49,9,28],⟨278,true,(12113/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [19,28,50],⟨37,false,(675953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [53,14,24],⟨128,true,(30713/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,50,0,11,54],⟨15,true,(1131/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [25,0,52,4,37],⟨38,true,(110779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,55,9,28],⟨278,true,(121361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [13,5,56],⟨12,true,(2991/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [58,14,24],⟨128,true,(307361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,0,19,59,37],⟨17,true,(128097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,60,9,28],⟨278,true,(121433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [19,28,61],⟨37,false,(675903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [62,14,24],⟨128,true,(307433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,61,0,11,63],⟨15,true,(22623/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,64,9,28],⟨278,true,(24291/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [13,5,65],⟨12,true,(59823/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [66,14,24],⟨128,true,(61491/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,0,19,67,37],⟨17,true,(128099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,68,9,28],⟨278,true,(60731/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [23,69,12],⟨16,true,(314099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [70,14,24],⟨128,true,(153731/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,72,9,28],⟨278,true,(15183/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [73,14,24],⟨128,true,(38433/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [14,57,24,4,74,9,28],⟨278,true,(24293/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [75,14,24],⟨128,true,(61493/200000)⟩⟩]

def recordsRootpmppmpp : Array Endpoint := recordsThrough seedsRootpmppmpp stepsRootpmppmpp 47

theorem recordsRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : RecordsHold A recordsRootpmppmpp := by
  have hsigns := signsRootpmppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmpp_sound S hp) records_empty seedsRootpmppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmpp stepsRootpmppmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmppmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmppmpp stepsRootpmppmpp 47) :=
    S.run_area hsigns h0 (ss := (stepsRootpmppmpp.drop 24).take 23) (by decide +kernel)
  exact h1

def factorsRootpmppmpp : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 37,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,1,7) false 31,[((21/40),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (2,3,8) false 25,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 26,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,2,5) false 13,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,5) false 17,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) true 18,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 20,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 24,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,5,8) true 22,[((-279/1000),[]),((-1),[0,4]),(1,[0,10]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,5,6) true 21,[((-279/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,2,7) true 6,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,7) true 9,[((-279/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,8) false 2,[((-347/500),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 65,[((-22623/200000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 71,[((-314099/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 11,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩]

def polynomialsRootpmppmpp : List Polynomial := factorsRootpmppmpp.map PhysicalFactor.polynomial

theorem factorsRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : ∀ p ∈ polynomialsRootpmppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmpp_sound S hp) (signsRootpmppmpp_sound S hp) (recordsRootpmppmpp_sound S hp)
  decide +kernel

def midRootpmppmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmppmpp : Box := [((347/500),(219037/250000)),((416203/1000000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((165529/1000000),(599663/1000000)),((154571/1000000),(542049/1000000)),((47067/125000),(86563/100000)),((508267/1000000),(864527/1000000)),((174723/1000000),(129663/200000)),((85999/250000),(181247/250000)),((792103/1000000),1),((21703/200000),(271639/500000)),((53073/500000),(65087/125000)),((420209/500000),1)]

def cutsRootpmppmpp : List Cut := [
   ⟨12,11,true,(105749/1000000)⟩,
   ⟨16,0,true,(347/500)⟩,
   ⟨16,10,true,(788851/1000000)⟩,
   ⟨17,12,true,(10571/100000)⟩,
   ⟨0,2,false,(758873/1000000)⟩,
   ⟨7,3,true,(409631/1000000)⟩,
   ⟨7,13,true,(83653/100000)⟩,
   ⟨13,5,true,(105749/1000000)⟩,
   ⟨18,4,true,(64287/500000)⟩,
   ⟨19,6,true,(89257/250000)⟩,
   ⟨11,9,true,(317247/1000000)⟩,
   ⟨1,8,false,(151297/200000)⟩,
   ⟨3,8,false,(672629/1000000)⟩,
   ⟨6,7,true,(508267/1000000)⟩,
   ⟨8,9,false,(742899/1000000)⟩,
   ⟨20,4,true,(18757/125000)⟩,
   ⟨15,5,true,(7441/50000)⟩,
   ⟨5,5,false,(582621/1000000)⟩,
   ⟨9,5,false,(563091/1000000)⟩,
   ⟨10,5,false,(554811/1000000)⟩,
   ⟨14,9,true,(85999/250000)⟩,
   ⟨22,11,false,(298499/500000)⟩,
   ⟨23,6,true,(365739/1000000)⟩,
   ⟨24,11,false,(561541/1000000)⟩,
   ⟨2,1,false,(107201/125000)⟩,
   ⟨4,4,false,(24273/40000)⟩,
   ⟨3,8,false,(81089/125000)⟩,
   ⟨8,9,false,(18279/25000)⟩,
   ⟨20,4,true,(81379/500000)⟩,
   ⟨15,5,true,(30709/200000)⟩,
   ⟨9,5,false,(68621/125000)⟩,
   ⟨21,3,false,(107201/125000)⟩,
   ⟨23,6,true,(74671/200000)⟩,
   ⟨24,11,false,(54621/100000)⟩,
   ⟨12,11,true,(108441/1000000)⟩,
   ⟨2,1,false,(857019/1000000)⟩,
   ⟨7,0,false,(438157/500000)⟩,
   ⟨7,13,true,(840159/1000000)⟩,
   ⟨4,4,false,(600729/1000000)⟩,
   ⟨3,8,false,(324163/500000)⟩,
   ⟨8,9,false,(362819/500000)⟩,
   ⟨20,4,true,(82567/500000)⟩,
   ⟨15,5,true,(154429/1000000)⟩,
   ⟨9,5,false,(542803/1000000)⟩,
   ⟨21,3,false,(857019/1000000)⟩,
   ⟨23,6,true,(188119/500000)⟩,
   ⟨24,11,false,(136449/250000)⟩,
   ⟨12,11,true,(21703/200000)⟩,
   ⟨16,10,true,(791953/1000000)⟩,
   ⟨17,12,true,(53063/500000)⟩,
   ⟨2,1,false,(428501/500000)⟩,
   ⟨7,0,false,(219037/250000)⟩,
   ⟨7,3,true,(410047/1000000)⟩,
   ⟨7,13,true,(105051/125000)⟩,
   ⟨4,4,false,(299901/500000)⟩,
   ⟨3,8,false,(129663/200000)⟩,
   ⟨8,9,false,(181357/250000)⟩,
   ⟨20,4,true,(33079/200000)⟩,
   ⟨15,5,true,(77263/500000)⟩,
   ⟨9,5,false,(54251/100000)⟩,
   ⟨21,3,false,(428501/500000)⟩,
   ⟨23,6,true,(75293/200000)⟩,
   ⟨24,11,false,(543393/1000000)⟩,
   ⟨16,10,true,(792103/1000000)⟩,
   ⟨17,12,true,(53073/500000)⟩,
   ⟨7,3,true,(410067/1000000)⟩,
   ⟨7,13,true,(420209/500000)⟩,
   ⟨4,4,false,(599707/1000000)⟩,
   ⟨8,9,false,(725009/1000000)⟩,
   ⟨20,4,true,(82757/500000)⟩,
   ⟨15,5,true,(154571/1000000)⟩,
   ⟨9,5,false,(542073/1000000)⟩,
   ⟨23,6,true,(47067/125000)⟩,
   ⟨24,11,false,(271639/500000)⟩,
   ⟨4,4,false,(599663/1000000)⟩,
   ⟨8,9,false,(181247/250000)⟩,
   ⟨20,4,true,(165529/1000000)⟩,
   ⟨9,5,false,(542049/1000000)⟩]

theorem midRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : midRootpmppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpp) : boxRootpmppmpp.Holds x := by
  have hb := midRootpmppmpp_sound S hp
  have hf := factorsRootpmppmpp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((416203/1000000),(107201/125000)),((93/250),(758873/1000000)),((409631/1000000),(107201/125000)),((81379/500000),(24273/40000)),((30709/200000),(68621/125000)),((365739/1000000),(86563/100000)),((508267/1000000),(864527/1000000)),((174723/1000000),(81089/125000)),((85999/250000),(18279/25000)),((788851/1000000),1),((105749/1000000),(561541/1000000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(219037/250000)),((416203/1000000),(428501/500000)),((93/250),(758873/1000000)),((410047/1000000),(428501/500000)),((33079/200000),(299901/500000)),((77263/500000),(54251/100000)),((75293/200000),(86563/100000)),((508267/1000000),(864527/1000000)),((174723/1000000),(129663/200000)),((85999/250000),(181357/250000)),((792103/1000000),1),((21703/200000),(543393/1000000)),((53063/500000),(65087/125000)),((105051/125000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmppmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(219037/250000)),((416203/1000000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((165529/1000000),(599663/1000000)),((154571/1000000),(542049/1000000)),((47067/125000),(86563/100000)),((508267/1000000),(864527/1000000)),((174723/1000000),(129663/200000)),((85999/250000),(181247/250000)),((792103/1000000),1),((21703/200000),(271639/500000)),((53073/500000),(65087/125000)),((420209/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmppmpp.drop 64).take 14) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
