module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmppp. -/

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

def pathRootmppmppp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) true]

def inputRootmppmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : inputRootmppmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmppp : List SignStep := [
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
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,0,9) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,7) true)]

def tableRootmppmppp : List SFact := conclusions (initial ++ pathRootmppmppp) traceRootmppmppp

theorem signsRootmppmppp_checked :
    replaySigns inputRootmppmppp (initial ++ pathRootmppmppp) traceRootmppmppp = some tableRootmppmppp := by decide +kernel

theorem signsRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : AllHold (SFact.Holds V) tableRootmppmppp :=
  S.stage_signs hp (inputRootmppmppp_sound S hp) signsRootmppmppp_checked

def seedsRootmppmppp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cap (0,2,9) true .box,(897/1000))]

def ancestorsRootmppmppp : Array Endpoint := #[
   ]

theorem seedsRootmppmppp_checked :
    (seedsRootmppmppp.all (fun (b,v) => b.check inputRootmppmppp tableRootmppmppp ancestorsRootmppmppp v)) = true := by decide +kernel

def stepsRootmppmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [16,2,6],⟨259,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [11,4,14,2,17],⟨26,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [13,18,7],⟨27,true,(14447/50000)⟩⟩]

def recordsRootmppmppp : Array Endpoint := recordsThrough seedsRootmppmppp stepsRootmppmppp 3

theorem recordsRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : RecordsHold A recordsRootmppmppp := by
  have hsigns := signsRootmppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmppp_sound S hp) records_empty seedsRootmppmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmppp stepsRootmppmppp 3) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmppp.drop 0).take 3) (by decide +kernel)
  exact h0

def factorsRootmppmppp : List PhysicalFactor := [
   ⟨.endpoint (2,3,8) false 10,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,9) false 12,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,6,9) false 14,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,5,6) true 15,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 8,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,8) true 9,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,7) true 19,[((-14447/50000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 3,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 4,[((-347/500),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,7) false 5,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩]

def polynomialsRootmppmppp : List Polynomial := factorsRootmppmppp.map PhysicalFactor.polynomial

theorem factorsRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : ∀ p ∈ polynomialsRootmppmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmppp_sound S hp) (signsRootmppmppp_sound S hp) (recordsRootmppmppp_sound S hp)
  decide +kernel

def midRootmppmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(723949/1000000)),((87097/500000),(34613/50000)),((3556/15625),(54073/62500)),((6571/20000),(432719/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)]

def cutsRootmppmppp : List Cut := [
   ⟨7,11,true,(105749/1000000)⟩,
   ⟨8,1,true,(347/500)⟩,
   ⟨11,12,true,(10571/100000)⟩,
   ⟨0,2,true,(40967/100000)⟩,
   ⟨0,10,true,(209123/250000)⟩,
   ⟨0,11,false,(287919/500000)⟩,
   ⟨9,5,true,(105749/1000000)⟩,
   ⟨12,4,true,(10571/100000)⟩,
   ⟨6,9,true,(6571/20000)⟩,
   ⟨2,6,false,(723949/1000000)⟩,
   ⟨5,7,false,(716293/1000000)⟩,
   ⟨3,7,false,(34613/50000)⟩,
   ⟨1,4,false,(562503/1000000)⟩,
   ⟨10,8,true,(10761/50000)⟩,
   ⟨13,0,true,(347/500)⟩,
   ⟨4,3,true,(409631/1000000)⟩,
   ⟨4,13,true,(83653/100000)⟩,
   ⟨10,8,true,(3556/15625)⟩]

theorem midRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : midRootmppmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmppp) : boxRootmppmppp.Holds x := by
  have hb := midRootmppmppp_sound S hp
  have hf := factorsRootmppmppp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(723949/1000000)),((87097/500000),(34613/50000)),((3556/15625),(54073/62500)),((6571/20000),(432719/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmppp.drop 0).take 18) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
