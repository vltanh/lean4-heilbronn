module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppp. -/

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

def pathRootmppp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) true]

def inputRootmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : inputRootmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppp : List SignStep := [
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
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,4,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,7,9) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨7,2,3,4,9⟩ (Bracket.fact (7,3,9) true),
   .plucker ⟨7,2,3,8,9⟩ (Bracket.fact (7,8,9) true)]

def tableRootmppp : List SFact := conclusions (initial ++ pathRootmppp) traceRootmppp

theorem signsRootmppp_checked :
    replaySigns inputRootmppp (initial ++ pathRootmppp) traceRootmppp = some tableRootmppp := by decide +kernel

theorem signsRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : AllHold (SFact.Holds V) tableRootmppp :=
  S.stage_signs hp (inputRootmppp_sound S hp) signsRootmppp_checked

def seedsRootmppp : List (Seed × ℚ) := [
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,9) true [6,7],(347/500)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(897/1000))]

def ancestorsRootmppp : Array Endpoint := #[
   ]

theorem seedsRootmppp_checked :
    (seedsRootmppp.all (fun (b,v) => b.check inputRootmppp tableRootmppp ancestorsRootmppp v)) = true := by decide +kernel

def stepsRootmppp : List AreaStep := [
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [4],⟨29,true,(300989/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [5],⟨19,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [1],⟨234,false,(153/500)⟩⟩]

def recordsRootmppp : Array Endpoint := recordsThrough seedsRootmppp stepsRootmppp 3

theorem recordsRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : RecordsHold A recordsRootmppp := by
  have hsigns := signsRootmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppp_sound S hp) records_empty seedsRootmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppp stepsRootmppp 3) :=
    S.run_area hsigns hbase (ss := (stepsRootmppp.drop 0).take 3) (by decide +kernel)
  exact h0

def factorsRootmppp : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 8,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 3,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,4) true 1,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,9) true 2,[((-347/500),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,8) true 0,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 6,[((-300989/500000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,1,9) false 7,[((-62489/500000),[]),(1,[0,12])]⟩]

def polynomialsRootmppp : List Polynomial := factorsRootmppp.map PhysicalFactor.polynomial

theorem factorsRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : ∀ p ∈ polynomialsRootmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppp_sound S hp) (signsRootmppp_sound S hp) (recordsRootmppp_sound S hp)
  decide +kernel

def midRootmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppp : Box := [((522713/1000000),(10997/12500)),((300989/500000),(879439/1000000)),((93/250),(879759/1000000)),((131169/250000),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((755531/1000000),1),((105749/1000000),(157181/250000)),((142059/1000000),(65087/125000)),((32071/40000),1)]

def cutsRootmppp : List Cut := [
   ⟨4,11,true,(105749/1000000)⟩,
   ⟨5,1,true,(300989/500000)⟩,
   ⟨6,12,true,(142059/1000000)⟩,
   ⟨1,10,true,(755531/1000000)⟩,
   ⟨0,3,true,(380947/1000000)⟩,
   ⟨2,3,true,(131169/250000)⟩]

theorem midRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : midRootmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppp) : boxRootmppp.Holds x := by
  have hb := midRootmppp_sound S hp
  have hf := factorsRootmppp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((300989/500000),(879439/1000000)),((93/250),(879759/1000000)),((131169/250000),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((755531/1000000),1),((105749/1000000),(157181/250000)),((142059/1000000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppp.drop 0).take 6) (by decide +kernel)
  exact b0

theorem terminalRootmppp_checked : emptyBox polynomialsRootmppp[3]! boxRootmppp = true := by decide +kernel

theorem caseRootmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppp) : False :=
  by
  apply emptyBox_sound terminalRootmppp_checked (boxRootmppp_sound S hp)
  apply factorsRootmppp_sound S hp
  exact List.getElem_mem (l := polynomialsRootmppp) (n := 3) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
