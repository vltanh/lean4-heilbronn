module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalSecondMetric0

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

def pathGlobalSecondMetric1 : List SFact := []

def inputGlobalSecondMetric1 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : inputGlobalSecondMetric1.Holds x := by
  apply containsBox_sound (inner := meetBox (boundsList) boxGlobalSecondMetric0) (by decide +kernel)
  have b₀ := joinBox_sound (S.base_box) (boxGlobalSecondMetric0_sound S (scope_sound (earlier := pathGlobalSecondMetric0) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  exact b₀

def traceGlobalSecondMetric1 : List SignStep := [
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

def tableGlobalSecondMetric1 : List SFact := conclusions (initial ++ pathGlobalSecondMetric1) traceGlobalSecondMetric1

theorem signsGlobalSecondMetric1_checked :
    replaySigns inputGlobalSecondMetric1 (initial ++ pathGlobalSecondMetric1) traceGlobalSecondMetric1 = some tableGlobalSecondMetric1 := by decide +kernel

theorem signsGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : AllHold (SFact.Holds V) tableGlobalSecondMetric1 :=
  S.stage_signs hp (inputGlobalSecondMetric1_sound S hp) signsGlobalSecondMetric1_checked

def seedsGlobalSecondMetric1 : List (Seed × ℚ) := [
   ]

def ancestorsGlobalSecondMetric1 : Array Endpoint := #[
   ]

theorem seedsGlobalSecondMetric1_checked :
    (seedsGlobalSecondMetric1.all (fun (b,v) => b.check inputGlobalSecondMetric1 tableGlobalSecondMetric1 ancestorsGlobalSecondMetric1 v)) = true := by decide +kernel

def stepsGlobalSecondMetric1 : List AreaStep := [
   ]

def recordsGlobalSecondMetric1 : Array Endpoint := recordsThrough seedsGlobalSecondMetric1 stepsGlobalSecondMetric1 0

theorem recordsGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : RecordsHold A recordsGlobalSecondMetric1 := by
  have hsigns := signsGlobalSecondMetric1_sound S hp
  have hbase := S.stage_seeds hsigns (inputGlobalSecondMetric1_sound S hp) records_empty seedsGlobalSecondMetric1_checked
  exact hbase

def factorsGlobalSecondMetric1 : List PhysicalFactor := [
   ]

def polynomialsGlobalSecondMetric1 : List Polynomial := factorsGlobalSecondMetric1.map PhysicalFactor.polynomial

theorem factorsGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : ∀ p ∈ polynomialsGlobalSecondMetric1, 0 ≤ p.eval x := by
  apply S.physical_factors (inputGlobalSecondMetric1_sound S hp) (signsGlobalSecondMetric1_sound S hp) (recordsGlobalSecondMetric1_sound S hp)
  decide +kernel

def midGlobalSecondMetric1 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxGlobalSecondMetric1 : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsGlobalSecondMetric1 : List Cut := [
   ]

theorem midGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : midGlobalSecondMetric1.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputGlobalSecondMetric1))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputGlobalSecondMetric1_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathGlobalSecondMetric1) (by decide +kernel) hp))
  exact b20

theorem boxGlobalSecondMetric1_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathGlobalSecondMetric1) : boxGlobalSecondMetric1.Holds x := by
  have hb := midGlobalSecondMetric1_sound S hp
  exact hb

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
