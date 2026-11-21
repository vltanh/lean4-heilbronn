module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for root-feedback. -/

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

def pathGlobalFirstMetric0 : List SFact := []

def inputGlobalFirstMetric0 : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : inputGlobalFirstMetric0.Holds x := by
  apply containsBox_sound (inner := boundsList) (by decide +kernel)
  have b₀ := S.base_box
  exact b₀

def traceGlobalFirstMetric0 : List SignStep := [
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩]

def tableGlobalFirstMetric0 : List SFact := conclusions (initial ++ pathGlobalFirstMetric0) traceGlobalFirstMetric0

theorem signsGlobalFirstMetric0_checked :
    replaySigns inputGlobalFirstMetric0 (initial ++ pathGlobalFirstMetric0) traceGlobalFirstMetric0 = some tableGlobalFirstMetric0 := by decide +kernel

theorem signsGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : AllHold (SFact.Holds V) tableGlobalFirstMetric0 :=
  S.stage_signs hp (inputGlobalFirstMetric0_sound S hp) signsGlobalFirstMetric0_checked

def seedsGlobalFirstMetric0 : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000))]

def ancestorsGlobalFirstMetric0 : Array Endpoint := #[
   ]

theorem seedsGlobalFirstMetric0_checked :
    (seedsGlobalFirstMetric0.all (fun (b,v) => b.check inputGlobalFirstMetric0 tableGlobalFirstMetric0 ancestorsGlobalFirstMetric0 v)) = true := by decide +kernel

def stepsGlobalFirstMetric0 : List AreaStep := [
   ]

def recordsGlobalFirstMetric0 : Array Endpoint := recordsThrough seedsGlobalFirstMetric0 stepsGlobalFirstMetric0 0

theorem recordsGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : RecordsHold A recordsGlobalFirstMetric0 := by
  have hsigns := signsGlobalFirstMetric0_sound S hp
  have hbase := S.stage_seeds hsigns (inputGlobalFirstMetric0_sound S hp) records_empty seedsGlobalFirstMetric0_checked
  exact hbase

def factorsGlobalFirstMetric0 : List PhysicalFactor := [
   ⟨.endpoint (0,2,8) true 3,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩]

def polynomialsGlobalFirstMetric0 : List Polynomial := factorsGlobalFirstMetric0.map PhysicalFactor.polynomial

theorem factorsGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : ∀ p ∈ polynomialsGlobalFirstMetric0, 0 ≤ p.eval x := by
  apply S.physical_factors (inputGlobalFirstMetric0_sound S hp) (signsGlobalFirstMetric0_sound S hp) (recordsGlobalFirstMetric0_sound S hp)
  decide +kernel

def midGlobalFirstMetric0 : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxGlobalFirstMetric0 : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsGlobalFirstMetric0 : List Cut := [
   ⟨0,11,true,(105749/1000000)⟩,
   ⟨2,12,true,(10571/100000)⟩,
   ⟨1,5,true,(105749/1000000)⟩,
   ⟨3,4,true,(10571/100000)⟩]

theorem midGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : midGlobalFirstMetric0.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputGlobalFirstMetric0))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputGlobalFirstMetric0_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalFirstMetric0) (by decide +kernel) hp))
  exact b20

theorem boxGlobalFirstMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalFirstMetric0) : boxGlobalFirstMetric0.Holds x := by
  have hb := midGlobalFirstMetric0_sound S hp
  have hf := factorsGlobalFirstMetric0_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsGlobalFirstMetric0.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
