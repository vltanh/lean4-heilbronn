module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpppmmp. -/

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

def pathRootpppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) true]

def inputRootpppmmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : inputRootpppmmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpppmmp : List SignStep := [
   .extreme 3 4 true ⟨(0,2,5),[],4,Bracket.fact (2,5,4) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 9 1 true ⟨(2,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 3 4 true ⟨(2,5,8),[],4,Bracket.fact (5,8,4) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (5,3,0) false⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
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
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨9,0,3,6,7⟩ (Bracket.fact (9,3,7) false)]

def tableRootpppmmp : List SFact := conclusions (initial ++ pathRootpppmmp) traceRootpppmmp

theorem signsRootpppmmp_checked :
    replaySigns inputRootpppmmp (initial ++ pathRootpppmmp) traceRootpppmmp = some tableRootpppmmp := by decide +kernel

theorem signsRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : AllHold (SFact.Holds V) tableRootpppmmp :=
  S.stage_signs hp (inputRootpppmmp_sound S hp) signsRootpppmmp_checked

def seedsRootpppmmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,8) true [6],(279/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (2,3,5) true .box,(20257/25000))]

def ancestorsRootpppmmp : Array Endpoint := #[
   ]

theorem seedsRootpppmmp_checked :
    (seedsRootpppmmp.all (fun (b,v) => b.check inputRootpppmmp tableRootpppmmp ancestorsRootpppmmp v)) = true := by decide +kernel

def stepsRootpppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [12,0,10,4,19],⟨39,true,(3777/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 1 2 5)) [8,21,5,10,1,12,18],⟨359,true,(125889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,14,11,22,20],⟨369,true,(47051/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [16,23,17],⟨389,true,(140051/500000)⟩⟩]

def recordsRootpppmmp : Array Endpoint := recordsThrough seedsRootpppmmp stepsRootpppmmp 4

theorem recordsRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : RecordsHold A recordsRootpppmmp := by
  have hsigns := signsRootpppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmp_sound S hp) records_empty seedsRootpppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmp stepsRootpppmmp 4) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmp.drop 0).take 4) (by decide +kernel)
  exact h0

def factorsRootpppmmp : List PhysicalFactor := [
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,9) true 12,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,6,9) true 13,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,8,9) false 24,[((-140051/500000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,8) true 15,[((-279/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 14,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,3,8) false 9,[((-279/1000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,5) true 7,[((-93/1000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.relation (.quad (0,4,9,1) [5] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpppmmp : List Polynomial := factorsRootpppmmp.map PhysicalFactor.polynomial

theorem factorsRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : ∀ p ∈ polynomialsRootpppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmp_sound S hp) (signsRootpppmmp_sound S hp) (recordsRootpppmmp_sound S hp)
  decide +kernel

def midRootpppmmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpppmmp : Box := [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(88557/200000)),((4519/20000),(304617/500000)),((543111/1000000),(86563/100000)),((87097/500000),(735119/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(28389/50000)),((10571/100000),(284719/1000000)),((32071/40000),1)]

def cutsRootpppmmp : List Cut := [
   ⟨7,11,true,(105749/1000000)⟩,
   ⟨10,12,true,(10571/100000)⟩,
   ⟨1,12,false,(290939/1000000)⟩,
   ⟨3,11,false,(15221/25000)⟩,
   ⟨6,11,false,(15019/25000)⟩,
   ⟨8,5,true,(105749/1000000)⟩,
   ⟨4,11,false,(568487/1000000)⟩,
   ⟨11,4,true,(10571/100000)⟩,
   ⟨12,6,true,(317131/1000000)⟩,
   ⟨2,6,true,(39313/100000)⟩,
   ⟨5,7,false,(735119/1000000)⟩,
   ⟨9,4,false,(88557/200000)⟩,
   ⟨9,5,true,(4519/20000)⟩,
   ⟨13,3,true,(46171/100000)⟩,
   ⟨14,6,true,(538723/1000000)⟩,
   ⟨0,1,true,(46171/100000)⟩,
   ⟨1,2,true,(437387/1000000)⟩,
   ⟨1,12,false,(284719/1000000)⟩,
   ⟨4,11,false,(28389/50000)⟩,
   ⟨14,6,true,(543111/1000000)⟩]

theorem midRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : midRootpppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmp) : boxRootpppmmp.Holds x := by
  have hb := midRootpppmmp_sound S hp
  have hf := factorsRootpppmmp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(88557/200000)),((4519/20000),(304617/500000)),((543111/1000000),(86563/100000)),((87097/500000),(735119/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(28389/50000)),((10571/100000),(284719/1000000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmp.drop 0).take 20) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
