module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootppmppp. -/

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

def pathRootppmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true]

def inputRootppmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : inputRootppmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmppp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (157/250) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppmppp : List SFact := conclusions (initial ++ pathRootppmppp) traceRootppmppp

theorem signsRootppmppp_checked :
    replaySigns inputRootppmppp (initial ++ pathRootppmppp) traceRootppmppp = some tableRootppmppp := by decide +kernel

theorem signsRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : AllHold (SFact.Holds V) tableRootppmppp :=
  S.stage_signs hp (inputRootppmppp_sound S hp) signsRootppmppp_checked

def seedsRootppmppp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,4) false [7],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,3,4) true .box,(157/250))]

def ancestorsRootppmppp : Array Endpoint := #[
   ]

theorem seedsRootppmppp_checked :
    (seedsRootppmppp.all (fun (b,v) => b.check inputRootppmppp tableRootppmppp ancestorsRootppmppp v)) = true := by decide +kernel

def stepsRootppmppp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [13,1,14,0,20],⟨17,true,(48203/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [14,9,21],⟨14,true,(141203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [13,22,14,0,20],⟨17,true,(9691/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [14,9,23],⟨14,true,(28291/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [13,24,14,0,20],⟨17,true,(19397/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [14,9,25],⟨14,true,(56597/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [13,26,14,0,20],⟨17,true,(24249/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [14,9,27],⟨14,true,(70749/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [28],⟨12,true,(70749/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [29,17,4,15,28,16,19],⟨79,true,(389/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [17,9,30],⟨49,true,(1133/4000)⟩⟩]

def recordsRootppmppp : Array Endpoint := recordsThrough seedsRootppmppp stepsRootppmppp 11

theorem recordsRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : RecordsHold A recordsRootppmppp := by
  have hsigns := signsRootppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppp_sound S hp) records_empty seedsRootppmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmppp stepsRootppmppp 11) :=
    S.run_area hsigns hbase (ss := (stepsRootppmppp.drop 0).take 11) (by decide +kernel)
  exact h0

def factorsRootppmppp : List PhysicalFactor := [
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (1,3,7) true 13,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 11,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 12,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,2,7) true 7,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 6,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,4,7) true 9,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,9) true 31,[((-1133/4000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) true 10,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 18,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩]

def polynomialsRootppmppp : List Polynomial := factorsRootppmppp.map PhysicalFactor.polynomial

theorem factorsRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : ∀ p ∈ polynomialsRootppmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppp_sound S hp) (signsRootppmppp_sound S hp) (recordsRootppmppp_sound S hp)
  decide +kernel

def midRootppmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootppmppp : Box := [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(621837/1000000)),((105749/1000000),(15019/25000)),((11593/50000),(86563/100000)),((317247/1000000),(19669/25000)),((192117/1000000),(668101/1000000)),((515021/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(103667/200000)),((32071/40000),1)]

def cutsRootppmppp : List Cut := [
   ⟨5,11,true,(105749/1000000)⟩,
   ⟨9,3,true,(24183/62500)⟩,
   ⟨10,12,true,(10571/100000)⟩,
   ⟨6,5,true,(105749/1000000)⟩,
   ⟨11,4,true,(10571/100000)⟩,
   ⟨7,7,true,(317247/1000000)⟩,
   ⟨4,9,true,(317247/1000000)⟩,
   ⟨1,9,true,(12133/25000)⟩,
   ⟨12,4,true,(67967/500000)⟩,
   ⟨8,8,false,(668101/1000000)⟩,
   ⟨2,5,false,(15019/25000)⟩,
   ⟨13,8,true,(192117/1000000)⟩,
   ⟨3,7,false,(19669/25000)⟩,
   ⟨14,3,true,(46171/100000)⟩,
   ⟨0,1,true,(46171/100000)⟩,
   ⟨1,9,true,(515021/1000000)⟩,
   ⟨12,4,true,(14937/100000)⟩,
   ⟨15,12,false,(103667/200000)⟩]

theorem midRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : midRootppmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppp) : boxRootppmppp.Holds x := by
  have hb := midRootppmppp_sound S hp
  have hf := factorsRootppmppp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(621837/1000000)),((105749/1000000),(15019/25000)),((11593/50000),(86563/100000)),((317247/1000000),(19669/25000)),((192117/1000000),(668101/1000000)),((515021/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(103667/200000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppp.drop 0).take 18) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
