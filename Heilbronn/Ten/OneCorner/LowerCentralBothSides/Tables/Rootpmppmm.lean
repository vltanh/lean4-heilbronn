module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmppmm. -/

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

def pathRootpmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) false]

def inputRootpmppmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : inputRootpmppmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmppmm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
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
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,2,3,5,6⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmppmm : List SFact := conclusions (initial ++ pathRootpmppmm) traceRootpmppmm

theorem signsRootpmppmm_checked :
    replaySigns inputRootpmppmm (initial ++ pathRootpmppmm) traceRootpmppmm = some tableRootpmppmm := by decide +kernel

theorem signsRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : AllHold (SFact.Holds V) tableRootpmppmm :=
  S.stage_signs hp (inputRootpmppmm_sound S hp) signsRootpmppmm_checked

def seedsRootpmppmm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,8) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,8) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,3,4) true .box,(53851/62500)),
   (.cap (1,3,4) true .box,(157/250))]

def ancestorsRootpmppmm : Array Endpoint := #[
   ]

theorem seedsRootpmppmm_checked :
    (seedsRootpmppmm.all (fun (b,v) => b.check inputRootpmppmm tableRootpmppmm ancestorsRootpmppmm v)) = true := by decide +kernel

def stepsRootpmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [31,23,16],⟨136,false,(221/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [24,0,14,9,30],⟨138,true,(52511/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [32,26,2],⟨36,false,(129/200)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] false)) [27],⟨34,true,(217369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [14],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [21,0,33,6,36],⟨38,true,(54837/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [23,0,15,35,31],⟨36,true,(134963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [25,0,15,37,34],⟨138,true,(57939/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [38,3,0,11,28],⟨37,true,(125613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [21,0,39,6,36],⟨38,true,(55879/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [25,0,15,41,34],⟨138,true,(116179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,8⟩)) [42,2,15,4,26],⟨168,true,(161839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,6,7,8⟩)) [19,2,43,3,29],⟨167,true,(122291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [21,0,42,6,36],⟨38,true,(22363/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,8⟩)) [25,0,15,45,34],⟨138,true,(116187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [44,28,11],⟨17,false,(37393/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [1,11,2,10,47],⟨56,true,(61167/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,8⟩)) [46,2,15,4,26],⟨168,true,(32369/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,6,7,8⟩)) [19,2,49,3,29],⟨167,true,(30573/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [50,28,11],⟨17,false,(598287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [51,18,10],⟨15,false,(412287/1000000)⟩⟩]

def recordsRootpmppmm : Array Endpoint := recordsThrough seedsRootpmppmm stepsRootpmppmm 21

theorem recordsRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : RecordsHold A recordsRootpmppmm := by
  have hsigns := signsRootpmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmm_sound S hp) records_empty seedsRootpmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmm stepsRootpmppmm 21) :=
    S.run_area hsigns hbase (ss := (stepsRootpmppmm.drop 0).take 21) (by decide +kernel)
  exact h0

def factorsRootpmppmm : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 36,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,1,7) false 51,[((598287/1000000),[]),((-1),[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 52,[((412287/1000000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 20,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 22,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,4,6) true 23,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 25,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,9) true 13,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 12,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,6) true 15,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 19,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,7) true 40,[((-125613/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,1,7) false 3,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 4,[((-347/500),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-347/500),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 10,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 48,[((-61167/500000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (1,5,2,8) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩]

def polynomialsRootpmppmm : List Polynomial := factorsRootpmppmm.map PhysicalFactor.polynomial

theorem factorsRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : ∀ p ∈ polynomialsRootpmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmm_sound S hp) (signsRootpmppmm_sound S hp) (recordsRootpmppmm_sound S hp)
  decide +kernel

def midRootpmppmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmppmm : Box := [((836977/1000000),(423319/500000)),((309509/500000),(713603/1000000)),((93/250),(440863/1000000)),((38241/50000),(160151/200000)),((54923/500000),(208477/500000)),((55407/250000),(58599/100000)),((400951/500000),(414587/500000)),((54443/100000),(601529/1000000)),((161189/500000),(286273/500000)),((157699/500000),(112797/200000)),((232583/250000),1),((5807/50000),(196757/1000000)),((194349/1000000),(57571/250000)),((248171/250000),1)]

def cutsRootpmppmm : List Cut := [
   ⟨14,11,true,(105749/1000000)⟩,
   ⟨18,0,true,(347/500)⟩,
   ⟨18,10,true,(788851/1000000)⟩,
   ⟨19,12,true,(10571/100000)⟩,
   ⟨0,2,false,(758873/1000000)⟩,
   ⟨12,3,true,(409631/1000000)⟩,
   ⟨12,13,true,(83653/100000)⟩,
   ⟨15,5,true,(105749/1000000)⟩,
   ⟨20,4,true,(10571/100000)⟩,
   ⟨2,4,false,(297037/500000)⟩,
   ⟨21,0,true,(12527/15625)⟩,
   ⟨21,6,true,(788851/1000000)⟩,
   ⟨5,7,true,(100593/500000)⟩,
   ⟨17,8,true,(317131/1000000)⟩,
   ⟨1,8,false,(746247/1000000)⟩,
   ⟨6,8,false,(176047/250000)⟩,
   ⟨11,7,true,(261371/500000)⟩,
   ⟨13,9,false,(707149/1000000)⟩,
   ⟨22,5,true,(33297/200000)⟩,
   ⟨16,9,true,(48717/200000)⟩,
   ⟨23,5,true,(5129/25000)⟩,
   ⟨27,11,false,(298499/500000)⟩,
   ⟨28,2,false,(172767/250000)⟩,
   ⟨28,3,true,(432623/1000000)⟩,
   ⟨29,11,false,(561541/1000000)⟩,
   ⟨3,1,true,(432623/1000000)⟩,
   ⟨4,1,false,(841113/1000000)⟩,
   ⟨4,11,false,(131789/250000)⟩,
   ⟨9,12,true,(69993/500000)⟩,
   ⟨12,0,false,(109279/125000)⟩,
   ⟨12,3,true,(304519/500000)⟩,
   ⟨12,12,false,(102597/250000)⟩,
   ⟨12,13,true,(939037/1000000)⟩,
   ⟨20,4,true,(106379/1000000)⟩,
   ⟨2,4,false,(64281/125000)⟩,
   ⟨8,11,false,(453839/1000000)⟩,
   ⟨7,7,false,(700481/1000000)⟩,
   ⟨21,6,true,(793839/1000000)⟩,
   ⟨17,8,true,(319137/1000000)⟩,
   ⟨24,9,true,(150079/500000)⟩,
   ⟨6,8,false,(154707/250000)⟩,
   ⟨11,2,false,(577329/1000000)⟩,
   ⟨13,9,false,(64707/100000)⟩,
   ⟨23,5,true,(51391/250000)⟩,
   ⟨25,1,true,(304519/500000)⟩,
   ⟨25,3,false,(841113/1000000)⟩,
   ⟨14,11,true,(110567/1000000)⟩,
   ⟨18,10,true,(793839/1000000)⟩,
   ⟨4,1,false,(160151/200000)⟩,
   ⟨4,10,true,(844999/1000000)⟩,
   ⟨4,11,false,(67891/200000)⟩,
   ⟨9,12,true,(74983/500000)⟩,
   ⟨12,0,false,(432721/500000)⟩,
   ⟨12,3,true,(309509/500000)⟩,
   ⟨12,12,false,(372061/1000000)⟩,
   ⟨12,13,true,(473823/500000)⟩,
   ⟨20,4,true,(107459/1000000)⟩,
   ⟨10,4,false,(503097/1000000)⟩,
   ⟨8,6,false,(841651/1000000)⟩,
   ⟨8,11,false,(218817/1000000)⟩,
   ⟨7,6,false,(414587/500000)⟩,
   ⟨7,7,false,(601529/1000000)⟩,
   ⟨21,0,true,(836977/1000000)⟩,
   ⟨21,6,true,(400951/500000)⟩,
   ⟨17,8,true,(161189/500000)⟩,
   ⟨24,9,true,(157699/500000)⟩,
   ⟨6,8,false,(286273/500000)⟩,
   ⟨11,2,false,(440863/1000000)⟩,
   ⟨11,7,true,(54443/100000)⟩,
   ⟨13,9,false,(112797/200000)⟩,
   ⟨22,5,true,(55407/250000)⟩,
   ⟨25,1,true,(309509/500000)⟩,
   ⟨25,3,false,(160151/200000)⟩,
   ⟨26,4,false,(23959/50000)⟩,
   ⟨14,11,true,(5807/50000)⟩,
   ⟨4,1,false,(713603/1000000)⟩,
   ⟨4,10,true,(232583/250000)⟩,
   ⟨4,11,false,(196757/1000000)⟩,
   ⟨9,12,true,(194349/1000000)⟩,
   ⟨12,0,false,(423319/500000)⟩,
   ⟨12,3,true,(38241/50000)⟩,
   ⟨12,12,false,(57571/250000)⟩,
   ⟨12,13,true,(248171/250000)⟩,
   ⟨20,4,true,(54923/500000)⟩,
   ⟨10,4,false,(208477/500000)⟩,
   ⟨10,5,false,(58599/100000)⟩]

theorem midRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : midRootpmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmm) : boxRootpmppmm.Holds x := by
  have hb := midRootpmppmm_sound S hp
  have hf := factorsRootpmppmm_sound S hp
  have b0 : Box.Holds [((12527/15625),(109279/125000)),((432623/1000000),(841113/1000000)),((93/250),(172767/250000)),((304519/500000),(10993/12500)),((10571/100000),(297037/500000)),((5129/25000),(304617/500000)),((788851/1000000),(86563/100000)),((261371/500000),(864527/1000000)),((317131/1000000),(176047/250000)),((48717/200000),(707149/1000000)),((788851/1000000),1),((105749/1000000),(131789/250000)),((69993/500000),(102597/250000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((836977/1000000),(432721/500000)),((304519/500000),(160151/200000)),((93/250),(577329/1000000)),((309509/500000),(841113/1000000)),((107459/1000000),(503097/1000000)),((51391/250000),(304617/500000)),((400951/500000),(414587/500000)),((261371/500000),(601529/1000000)),((319137/1000000),(154707/250000)),((150079/500000),(64707/100000)),((844999/1000000),1),((110567/1000000),(218817/1000000)),((74983/500000),(372061/1000000)),((473823/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((836977/1000000),(423319/500000)),((309509/500000),(713603/1000000)),((93/250),(440863/1000000)),((38241/50000),(160151/200000)),((54923/500000),(208477/500000)),((55407/250000),(58599/100000)),((400951/500000),(414587/500000)),((54443/100000),(601529/1000000)),((161189/500000),(286273/500000)),((157699/500000),(112797/200000)),((232583/250000),1),((5807/50000),(196757/1000000)),((194349/1000000),(57571/250000)),((248171/250000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmppmm.drop 64).take 22) (by decide +kernel)
  exact b2

theorem terminalRootpmppmm_checked : emptyBox polynomialsRootpmppmm[8]! boxRootpmppmm = true := by decide +kernel

theorem caseRootpmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmppmm) : False :=
  by
  apply emptyBox_sound terminalRootpmppmm_checked (boxRootpmppmm_sound S hp)
  apply factorsRootpmppmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmppmm) (n := 8) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
