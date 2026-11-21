module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmppmpm. -/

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

def pathRootpmppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false]

def inputRootpmppmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : inputRootpmppmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmppmpm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,5,6) true),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmppmpm : List SFact := conclusions (initial ++ pathRootpmppmpm) traceRootpmppmpm

theorem signsRootpmppmpm_checked :
    replaySigns inputRootpmppmpm (initial ++ pathRootpmppmpm) traceRootpmppmpm = some tableRootpmppmpm := by decide +kernel

theorem signsRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : AllHold (SFact.Holds V) tableRootpmppmpm :=
  S.stage_signs hp (inputRootpmppmpm_sound S hp) signsRootpmppmpm_checked

def seedsRootpmppmpm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [7],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000))]

def ancestorsRootpmppmpm : Array Endpoint := #[
   ]

theorem seedsRootpmppmpm_checked :
    (seedsRootpmppmpm.all (fun (b,v) => b.check inputRootpmppmpm tableRootpmppmpm ancestorsRootpmppmpm v)) = true := by decide +kernel

def stepsRootpmppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [4,14,9,10,5,13,19],⟨267,true,(96421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [20,11,15],⟨126,true,(282421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [12],⟨123,false,(721/1000)⟩⟩]

def recordsRootpmppmpm : Array Endpoint := recordsThrough seedsRootpmppmpm stepsRootpmppmpm 3

theorem recordsRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : RecordsHold A recordsRootpmppmpm := by
  have hsigns := signsRootpmppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmpm_sound S hp) records_empty seedsRootpmppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmpm stepsRootpmppmpm 3) :=
    S.run_area hsigns hbase (ss := (stepsRootpmppmpm.drop 0).take 3) (by decide +kernel)
  exact h0

def factorsRootpmppmpm : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 18,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,3,6) true 13,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,7,8) true 16,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 4,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 7,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 1,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 8,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (2,3,6,1) true (.original (.contact 0)) [7] (.opposite [7] [] (149/20)),[((-13857/20000),[0]),(1,[0,1,2]),((-1),[0,1,7]),((-1),[0,2,6]),((13857/20000),[0,6]),(1,[0,7]),((-13857/20000),[1,2]),((13857/20000),[1,7])]⟩]

def polynomialsRootpmppmpm : List Polynomial := factorsRootpmppmpm.map PhysicalFactor.polynomial

theorem factorsRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : ∀ p ∈ polynomialsRootpmppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmpm_sound S hp) (signsRootpmppmpm_sound S hp) (recordsRootpmppmpm_sound S hp)
  decide +kernel

def midRootpmppmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmppmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(86563/100000)),((28147/50000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(148089/200000)),((171363/250000),1),((105749/1000000),(614683/1000000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmppmpm : List Cut := [
   ⟨4,11,true,(105749/1000000)⟩,
   ⟨8,12,true,(10571/100000)⟩,
   ⟨5,5,true,(105749/1000000)⟩,
   ⟨9,4,true,(10571/100000)⟩,
   ⟨6,7,true,(317247/1000000)⟩,
   ⟨10,6,true,(317131/1000000)⟩,
   ⟨3,9,true,(317247/1000000)⟩,
   ⟨0,8,false,(672629/1000000)⟩,
   ⟨1,7,true,(485251/1000000)⟩,
   ⟨2,9,false,(742899/1000000)⟩,
   ⟨11,4,true,(18757/125000)⟩,
   ⟨7,4,true,(225913/1000000)⟩,
   ⟨7,5,false,(454067/1000000)⟩,
   ⟨12,2,true,(461749/1000000)⟩,
   ⟨14,7,true,(485891/1000000)⟩,
   ⟨13,11,false,(614683/1000000)⟩,
   ⟨1,7,true,(28147/50000)⟩,
   ⟨2,9,false,(148089/200000)⟩]

theorem midRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : midRootpmppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpm) : boxRootpmppmpm.Holds x := by
  have hb := midRootpmppmpm_sound S hp
  have hf := factorsRootpmppmpm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(86563/100000)),((28147/50000),(864527/1000000)),((174723/1000000),(672629/1000000)),((317247/1000000),(148089/200000)),((171363/250000),1),((105749/1000000),(614683/1000000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmpm.drop 0).take 18) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
