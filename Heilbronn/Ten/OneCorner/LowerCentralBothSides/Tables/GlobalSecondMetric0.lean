module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate2

/-! Exact signed and affine deductions for root-feedback-second. -/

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

def pathGlobalSecondMetric0 : List SFact := []

def inputGlobalSecondMetric0 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : inputGlobalSecondMetric0.Holds x := by
  apply containsBox_sound (inner := coordinateSecond16.target.result (coordinateSecond15.target.result (coordinateSecond14.target.result (coordinateSecond13.target.result (coordinateSecond12.target.result (coordinateSecond11.target.result (coordinateSecond10.target.result (coordinateSecond9.target.result (coordinateSecond8.target.result (coordinateSecond7.target.result (coordinateSecond6.target.result (coordinateSecond5.target.result (coordinateSecond4.target.result (coordinateSecond3.target.result (coordinateSecond2.target.result (coordinateSecond1.target.result (coordinateSecond0.target.result (meetBox (boundsList) boxGlobalCoordinate2)))))))))))))))))) (by decide +kernel)
  have b₀ := joinBox_sound (S.base_box) (boxGlobalCoordinate2_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b1 := CoordinateBound.result_sound (u := coordinateSecond0.target) b₀ (coordinateSecond0_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateSecond1.target) b1 (coordinateSecond1_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateSecond2.target) b2 (coordinateSecond2_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateSecond3.target) b3 (coordinateSecond3_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateSecond4.target) b4 (coordinateSecond4_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateSecond5.target) b5 (coordinateSecond5_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateSecond6.target) b6 (coordinateSecond6_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateSecond7.target) b7 (coordinateSecond7_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateSecond8.target) b8 (coordinateSecond8_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateSecond9.target) b9 (coordinateSecond9_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateSecond10.target) b10 (coordinateSecond10_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateSecond11.target) b11 (coordinateSecond11_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateSecond12.target) b12 (coordinateSecond12_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateSecond13.target) b13 (coordinateSecond13_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateSecond14.target) b14 (coordinateSecond14_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateSecond15.target) b15 (coordinateSecond15_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateSecond16.target) b16 (coordinateSecond16_sound S (scope_sound (earlier := pathGlobalCoordinate2) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  exact b17

def traceGlobalSecondMetric0 : List SignStep := [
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

def tableGlobalSecondMetric0 : List SFact := conclusions (initial ++ pathGlobalSecondMetric0) traceGlobalSecondMetric0

theorem signsGlobalSecondMetric0_checked :
    replaySigns inputGlobalSecondMetric0 (initial ++ pathGlobalSecondMetric0) traceGlobalSecondMetric0 = some tableGlobalSecondMetric0 := by decide +kernel

theorem signsGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : AllHold (SFact.Holds V) tableGlobalSecondMetric0 :=
  S.stage_signs hp (inputGlobalSecondMetric0_sound S hp) signsGlobalSecondMetric0_checked

def seedsGlobalSecondMetric0 : List (Seed × ℚ) := [
   ]

def ancestorsGlobalSecondMetric0 : Array Endpoint := #[
   ]

theorem seedsGlobalSecondMetric0_checked :
    (seedsGlobalSecondMetric0.all (fun (b,v) => b.check inputGlobalSecondMetric0 tableGlobalSecondMetric0 ancestorsGlobalSecondMetric0 v)) = true := by decide +kernel

def stepsGlobalSecondMetric0 : List AreaStep := [
   ]

def recordsGlobalSecondMetric0 : Array Endpoint := recordsThrough seedsGlobalSecondMetric0 stepsGlobalSecondMetric0 0

theorem recordsGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : RecordsHold A recordsGlobalSecondMetric0 := by
  have hsigns := signsGlobalSecondMetric0_sound S hp
  have hbase := S.stage_seeds hsigns (inputGlobalSecondMetric0_sound S hp) records_empty seedsGlobalSecondMetric0_checked
  exact hbase

def factorsGlobalSecondMetric0 : List PhysicalFactor := [
   ]

def polynomialsGlobalSecondMetric0 : List Polynomial := factorsGlobalSecondMetric0.map PhysicalFactor.polynomial

theorem factorsGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : ∀ p ∈ polynomialsGlobalSecondMetric0, 0 ≤ p.eval x := by
  apply S.physical_factors (inputGlobalSecondMetric0_sound S hp) (signsGlobalSecondMetric0_sound S hp) (recordsGlobalSecondMetric0_sound S hp)
  decide +kernel

def midGlobalSecondMetric0 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxGlobalSecondMetric0 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsGlobalSecondMetric0 : List Cut := [
   ]

theorem midGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : midGlobalSecondMetric0.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputGlobalSecondMetric0))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputGlobalSecondMetric0_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric0) (by decide +kernel) hp))
  exact b20

theorem boxGlobalSecondMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric0) : boxGlobalSecondMetric0.Holds x := by
  have hb := midGlobalSecondMetric0_sound S hp
  exact hb

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
