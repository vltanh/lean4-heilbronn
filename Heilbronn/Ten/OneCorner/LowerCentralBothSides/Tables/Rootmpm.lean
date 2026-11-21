module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmpm. -/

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

def pathRootmpm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) false]

def inputRootmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : inputRootmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmpm : List SignStep := [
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
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨5,1,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,1,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,7,8,9⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨7,1,2,4,5⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,1,2,5,9⟩ (Bracket.fact (7,2,9) true),
   .plucker ⟨7,2,3,4,8⟩ (Bracket.fact (7,4,8) false),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,3,9) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRootmpm : List SFact := conclusions (initial ++ pathRootmpm) traceRootmpm

theorem signsRootmpm_checked :
    replaySigns inputRootmpm (initial ++ pathRootmpm) traceRootmpm = some tableRootmpm := by decide +kernel

theorem signsRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : AllHold (SFact.Holds V) tableRootmpm :=
  S.stage_signs hp (inputRootmpm_sound S hp) signsRootmpm_checked

def seedsRootmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [],(93/1000)),
   (.cost (0,1,7) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,8) false [],(93/1000)),
   (.cost (0,4,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6],(279/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [6,7],(347/500)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,8,9) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,2,9) true .box,(897/1000)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,4,8) false .box,(217171/250000)),
   (.cap (1,4,9) true .box,(37240871/74750000)),
   (.cap (1,5,9) true .box,(20257/25000))]

def ancestorsRootmpm : Array Endpoint := #[
   ]

theorem seedsRootmpm_checked :
    (seedsRootmpm.all (fun (b,v) => b.check inputRootmpm tableRootmpm ancestorsRootmpm v)) = true := by decide +kernel

def stepsRootmpm : List AreaStep := [
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [14,32,31],⟨12,false,(623/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [33,14,37],⟨249,false,(350603/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [31],⟨29,true,(300989/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [32],⟨19,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [39],⟨14,false,(623/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [11],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [39,12,1],⟨25,false,(437/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [39,12,4],⟨15,false,(437/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [20,16,25,11,40],⟨134,true,(52189/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 5 7 9)) [17,41,30,0,19,4,38],⟨27,true,(27947/250000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,4,1) [5,6,7] false)) [43],⟨24,true,(199489/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [47],⟨123,false,(447811/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [10,16,14,47,33],⟨139,true,(54841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,5⟩)) [11,4,12,49,39],⟨245,true,(163157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [20,13,21,11,50],⟨248,true,(50517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [53,47,24,11,44],⟨148,true,(30673/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 1 2 4 8)) [11,26,53,51,13,25,36],⟨239,true,(29231/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [55,16,25,14,35],⟨249,true,(120089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 4 9)) [11,30,56,17,16,22,34],⟨457,true,(47023/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [57,15,17],⟨145,true,(140023/500000)⟩⟩]

def recordsRootmpm : Array Endpoint := recordsThrough seedsRootmpm stepsRootmpm 20

theorem recordsRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : RecordsHold A recordsRootmpm := by
  have hsigns := signsRootmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmpm_sound S hp) records_empty seedsRootmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmpm stepsRootmpm 20) :=
    S.run_area hsigns hbase (ss := (stepsRootmpm.drop 0).take 20) (by decide +kernel)
  exact h0

def factorsRootmpm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,5) false (.original (.scalar 33)) [6,7] 11 52 12 58,[((-13022139/500000000),[]),((787/1000),[0,1]),((-787/1000),[0,4]),((11/100),[1]),((-897/1000),[1,5]),((11/100),[3,5]),((-11/100),[4])]⟩,
   ⟨.quadArea (4,1,2,8) false (.original (.contact 1)) [6,7] 11 54 53 13,[((-14094243/500000000),[]),(1,[0,1,3]),((-1),[0,1,10]),((-397517/500000),[0,3]),((397517/500000),[0,10]),((-397517/500000),[1]),((-1),[1,3,11]),(1,[1,10]),((397517/500000),[1,11])]⟩,
   ⟨.endpoint (2,3,4) true 44,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (0,2,5) true 45,[((437/1000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,1,5) false 46,[((437/1000),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,9) true 56,[((-120089/1000000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,5,7) false 22,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,9) false 23,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 25,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,7,9) false 28,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,8,9) false 29,[((-93/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 27,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,4) true 11,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,9) true 14,[((-347/500),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 12,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 16,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,8) true 18,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,7) true 48,[((-27947/250000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 41,[((-300989/500000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 5,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 7,[((-93/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,4,9) true 8,[((-93/1000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,1,7) false 3,[((-93/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 42,[((-62489/500000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-93/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,6,7) true 9,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,7,9) false 30,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.quadSupport (4,1,5,2) true (.original (.contact 1)) [6,7] (.standard 1),[((53103/62500),[0,1]),(1,[0,1,3]),((-1),[0,1,4]),((-53103/62500),[0,3]),((-1),[1,3,5]),(1,[1,4]),((-53103/62500),[1,5]),((53103/62500),[3,5]),((-53103/62500),[4])]⟩,
   ⟨.quadSupport (4,1,2,8) false (.original (.contact 1)) [6,7] (.standard 1),[(1,[0,1,3]),((-1),[0,1,10]),((-53103/62500),[0,3]),((53103/62500),[0,10]),((-53103/62500),[1]),((-1),[1,3,11]),(1,[1,10]),((53103/62500),[1,11])]⟩,
   ⟨.quadSupport (2,4,9,1) true (.original (.scalar 33)) [6,7] (.opposite [6,7] [] (139/10)),[((-12927/10000),[0,3]),((12927/10000),[0,12]),((-3957/10000),[1]),((3957/10000),[1,13]),((897/1000),[3,13]),((-897/1000),[12])]⟩]

def polynomialsRootmpm : List Polynomial := factorsRootmpm.map PhysicalFactor.polynomial

theorem factorsRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : ∀ p ∈ polynomialsRootmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmpm_sound S hp) (signsRootmpm_sound S hp) (recordsRootmpm_sound S hp)
  decide +kernel

def midRootmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

def boxRootmpm : Box := [((719527/1000000),(368927/500000)),((719527/1000000),(368927/500000)),((93/250),(368927/500000)),((719527/1000000),(10993/12500)),((126041/1000000),(263197/500000)),((105749/1000000),(131589/250000)),((357/2500),(382917/500000)),((105749/1000000),(631753/1000000)),((126041/1000000),(282123/500000)),((83841/500000),(744597/1000000)),((780689/1000000),1),((105749/1000000),(80763/125000)),((131169/250000),(684589/1000000)),((228303/250000),1)]

def cutsRootmpm : List Cut := [
   ⟨19,11,true,(105749/1000000)⟩,
   ⟨20,1,true,(300989/500000)⟩,
   ⟨20,13,true,(342251/500000)⟩,
   ⟨23,11,false,(786759/1000000)⟩,
   ⟨24,12,false,(19661/25000)⟩,
   ⟨26,12,true,(142059/1000000)⟩,
   ⟨5,10,true,(755531/1000000)⟩,
   ⟨5,11,false,(80763/125000)⟩,
   ⟨2,3,true,(380947/1000000)⟩,
   ⟨6,12,false,(759351/1000000)⟩,
   ⟨13,3,true,(131169/250000)⟩,
   ⟨14,12,true,(131169/250000)⟩,
   ⟨14,13,true,(215129/250000)⟩,
   ⟨11,3,true,(560051/1000000)⟩,
   ⟨9,2,false,(157051/200000)⟩,
   ⟨9,3,true,(579331/1000000)⟩,
   ⟨9,12,false,(758129/1000000)⟩,
   ⟨16,0,false,(368927/500000)⟩,
   ⟨16,3,true,(719527/1000000)⟩,
   ⟨16,12,false,(684589/1000000)⟩,
   ⟨16,13,true,(228303/250000)⟩,
   ⟨21,5,true,(105749/1000000)⟩,
   ⟨3,5,false,(725941/1000000)⟩,
   ⟨27,4,true,(126041/1000000)⟩,
   ⟨4,4,false,(836023/1000000)⟩,
   ⟨15,4,false,(627357/1000000)⟩,
   ⟨15,5,false,(131589/250000)⟩,
   ⟨22,7,true,(105749/1000000)⟩,
   ⟨12,7,false,(744597/1000000)⟩,
   ⟨28,6,true,(126041/1000000)⟩,
   ⟨18,9,true,(15889/125000)⟩,
   ⟨10,9,false,(744597/1000000)⟩,
   ⟨25,8,true,(126041/1000000)⟩,
   ⟨29,6,true,(357/2500)⟩,
   ⟨8,6,false,(382917/500000)⟩,
   ⟨17,7,false,(631753/1000000)⟩,
   ⟨30,8,false,(282123/500000)⟩,
   ⟨7,9,true,(83841/500000)⟩,
   ⟨33,2,false,(368927/500000)⟩,
   ⟨31,1,true,(719527/1000000)⟩,
   ⟨32,0,true,(719527/1000000)⟩,
   ⟨32,1,false,(368927/500000)⟩,
   ⟨0,4,false,(76703/125000)⟩,
   ⟨34,4,false,(263197/500000)⟩,
   ⟨35,10,true,(152031/200000)⟩,
   ⟨1,10,true,(780689/1000000)⟩]

theorem midRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : midRootmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmpm))))))) (by decide +kernel)
  have b₀ := inputRootmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmpm) (by decide +kernel) hp))
  exact b6

theorem boxRootmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmpm) : boxRootmpm.Holds x := by
  have hb := midRootmpm_sound S hp
  have hf := factorsRootmpm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(368927/500000)),((300989/500000),(879439/1000000)),((93/250),(157051/200000)),((719527/1000000),(10993/12500)),((126041/1000000),(627357/1000000)),((105749/1000000),(131589/250000)),((126041/1000000),(907/1000)),((105749/1000000),(744597/1000000)),((31/299),(907/1000)),((15889/125000),(744597/1000000)),((755531/1000000),1),((105749/1000000),(80763/125000)),((131169/250000),(684589/1000000)),((228303/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((719527/1000000),(368927/500000)),((719527/1000000),(368927/500000)),((93/250),(368927/500000)),((719527/1000000),(10993/12500)),((126041/1000000),(263197/500000)),((105749/1000000),(131589/250000)),((357/2500),(382917/500000)),((105749/1000000),(631753/1000000)),((126041/1000000),(282123/500000)),((83841/500000),(744597/1000000)),((780689/1000000),1),((105749/1000000),(80763/125000)),((131169/250000),(684589/1000000)),((228303/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmpm.drop 32).take 14) (by decide +kernel)
  exact b1

theorem terminalRootmpm_checked : emptyBox polynomialsRootmpm[36]! boxRootmpm = true := by decide +kernel

theorem caseRootmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmpm) : False :=
  by
  apply emptyBox_sound terminalRootmpm_checked (boxRootmpm_sound S hp)
  apply factorsRootmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootmpm) (n := 36) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
