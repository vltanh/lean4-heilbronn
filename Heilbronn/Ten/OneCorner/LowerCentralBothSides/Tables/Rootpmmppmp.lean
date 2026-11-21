module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmppmp. -/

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

def pathRootpmmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true]

def inputRootpmmppmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : inputRootpmmppmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmppmp : List SignStep := [
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,5),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨9,1,2,6,7⟩ (Bracket.fact (9,6,7) false)]

def tableRootpmmppmp : List SFact := conclusions (initial ++ pathRootpmmppmp) traceRootpmmppmp

theorem signsRootpmmppmp_checked :
    replaySigns inputRootpmmppmp (initial ++ pathRootpmmppmp) traceRootpmmppmp = some tableRootpmmppmp := by decide +kernel

theorem signsRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : AllHold (SFact.Holds V) tableRootpmmppmp :=
  S.stage_signs hp (inputRootpmmppmp_sound S hp) signsRootpmmppmp_checked

def seedsRootpmmppmp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000))]

def ancestorsRootpmmppmp : Array Endpoint := #[
   ]

theorem seedsRootpmmppmp_checked :
    (seedsRootpmmppmp.all (fun (b,v) => b.check inputRootpmmppmp tableRootpmmppmp ancestorsRootpmmppmp v)) = true := by decide +kernel

def stepsRootpmmppmp : List AreaStep := [
   ]

def recordsRootpmmppmp : Array Endpoint := recordsThrough seedsRootpmmppmp stepsRootpmmppmp 0

theorem recordsRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : RecordsHold A recordsRootpmmppmp := by
  have hsigns := signsRootpmmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmp_sound S hp) records_empty seedsRootpmmppmp_checked
  exact hbase

def factorsRootpmmppmp : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 10,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,3,6) false 9,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,2,7) true 4,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) true 6,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 1,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 7,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 8,[((-279/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpmmppmp : List Polynomial := factorsRootpmmppmp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : ∀ p ∈ polynomialsRootpmmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmp_sound S hp) (signsRootpmmppmp_sound S hp) (recordsRootpmmppmp_sound S hp)
  decide +kernel

def midRootpmmppmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmppmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((68241/500000),(621837/1000000)),((143771/1000000),(304617/500000)),((188307/500000),(86563/100000)),((87097/500000),(19669/25000)),((174723/1000000),(3291/5000)),((89367/250000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmmppmp : List Cut := [
   ⟨3,11,true,(105749/1000000)⟩,
   ⟨6,12,true,(10571/100000)⟩,
   ⟨4,5,true,(105749/1000000)⟩,
   ⟨7,4,true,(10571/100000)⟩,
   ⟨8,6,true,(317131/1000000)⟩,
   ⟨2,9,true,(317247/1000000)⟩,
   ⟨10,6,true,(89387/250000)⟩,
   ⟨10,9,true,(89367/250000)⟩,
   ⟨0,8,false,(3291/5000)⟩,
   ⟨1,7,false,(19669/25000)⟩,
   ⟨9,4,true,(128809/1000000)⟩,
   ⟨5,5,true,(35229/250000)⟩,
   ⟨11,6,true,(188307/500000)⟩,
   ⟨9,4,true,(135909/1000000)⟩,
   ⟨5,5,true,(71779/500000)⟩,
   ⟨9,4,true,(68221/500000)⟩,
   ⟨5,5,true,(35939/250000)⟩,
   ⟨9,4,true,(68241/500000)⟩,
   ⟨5,5,true,(143771/1000000)⟩]

theorem midRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : midRootpmmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmp) : boxRootpmmppmp.Holds x := by
  have hb := midRootpmmppmp_sound S hp
  have hf := factorsRootpmmppmp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((68241/500000),(621837/1000000)),((143771/1000000),(304617/500000)),((188307/500000),(86563/100000)),((87097/500000),(19669/25000)),((174723/1000000),(3291/5000)),((89367/250000),(432719/500000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmp.drop 0).take 19) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
