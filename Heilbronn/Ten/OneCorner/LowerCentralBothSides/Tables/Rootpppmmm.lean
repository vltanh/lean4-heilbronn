module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpppmmm. -/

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

def pathRootpppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false]

def inputRootpppmmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : inputRootpppmmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpppmmm : List SignStep := [
   .extreme 3 4 true ⟨(0,1,5),[],4,Bracket.fact (1,5,4) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 3 4 true ⟨(2,5,8),[],4,Bracket.fact (5,8,4) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨9,0,3,6,7⟩ (Bracket.fact (9,3,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,4,7) true)]

def tableRootpppmmm : List SFact := conclusions (initial ++ pathRootpppmmm) traceRootpppmmm

theorem signsRootpppmmm_checked :
    replaySigns inputRootpppmmm (initial ++ pathRootpppmmm) traceRootpppmmm = some tableRootpppmmm := by decide +kernel

theorem signsRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : AllHold (SFact.Holds V) tableRootpppmmm :=
  S.stage_signs hp (inputRootpppmmm_sound S hp) signsRootpppmmm_checked

def seedsRootpppmmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,8) true [6],(279/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (2,3,5) true .box,(20257/25000))]

def ancestorsRootpppmmm : Array Endpoint := #[
   ]

theorem seedsRootpppmmm_checked :
    (seedsRootpppmmm.all (fun (b,v) => b.check inputRootpppmmm tableRootpppmmm ancestorsRootpppmmm v)) = true := by decide +kernel

def stepsRootpppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [11,0,9,3,19],⟨39,true,(3777/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 1 2 5)) [7,21,4,9,1,11,18],⟨359,true,(125889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [11,13,10,22,20],⟨369,true,(47051/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [15,23,17],⟨389,true,(140051/500000)⟩⟩]

def recordsRootpppmmm : Array Endpoint := recordsThrough seedsRootpppmmm stepsRootpppmmm 4

theorem recordsRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : RecordsHold A recordsRootpppmmm := by
  have hsigns := signsRootpppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmm_sound S hp) records_empty seedsRootpppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmm stepsRootpppmmm 4) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmm.drop 0).take 4) (by decide +kernel)
  exact h0

def factorsRootpppmmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 11,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,6,9) true 12,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,8,9) false 24,[((-140051/500000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,8) true 14,[((-279/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 13,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,3,8) false 8,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,5) false 6,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (5,7,9) true 16,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpppmmm : List Polynomial := factorsRootpppmmm.map PhysicalFactor.polynomial

theorem factorsRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : ∀ p ∈ polynomialsRootpppmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmm_sound S hp) (signsRootpppmmm_sound S hp) (recordsRootpppmmm_sound S hp)
  decide +kernel

def midRootpppmmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpppmmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((66169/500000),(621837/1000000)),((105749/1000000),(304617/500000)),((468331/1000000),(86563/100000)),((87097/500000),(18267/25000)),((192117/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((32071/40000),1)]

def cutsRootpppmmm : List Cut := [
   ⟨6,11,true,(105749/1000000)⟩,
   ⟨9,12,true,(10571/100000)⟩,
   ⟨0,12,false,(290939/1000000)⟩,
   ⟨2,11,false,(15221/25000)⟩,
   ⟨5,11,false,(15019/25000)⟩,
   ⟨7,5,true,(105749/1000000)⟩,
   ⟨3,11,false,(568487/1000000)⟩,
   ⟨10,4,true,(10571/100000)⟩,
   ⟨1,6,true,(39313/100000)⟩,
   ⟨4,7,false,(735119/1000000)⟩,
   ⟨8,4,true,(66169/500000)⟩,
   ⟨11,8,true,(192117/1000000)⟩,
   ⟨3,11,false,(279103/500000)⟩,
   ⟨1,6,true,(466953/1000000)⟩,
   ⟨4,7,false,(18267/25000)⟩,
   ⟨1,6,true,(468331/1000000)⟩]

theorem midRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : midRootpppmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmm) : boxRootpppmmm.Holds x := by
  have hb := midRootpppmmm_sound S hp
  have hf := factorsRootpppmmm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((66169/500000),(621837/1000000)),((105749/1000000),(304617/500000)),((468331/1000000),(86563/100000)),((87097/500000),(18267/25000)),((192117/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmm.drop 0).take 16) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
