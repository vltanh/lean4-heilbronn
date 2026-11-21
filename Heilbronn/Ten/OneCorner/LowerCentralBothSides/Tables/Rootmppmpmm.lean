module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmpmm. -/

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

def pathRootmppmpmm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,5) false]

def inputRootmppmpmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : inputRootmppmpmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmpmm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,0,9) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true)]

def tableRootmppmpmm : List SFact := conclusions (initial ++ pathRootmppmpmm) traceRootmppmpmm

theorem signsRootmppmpmm_checked :
    replaySigns inputRootmppmpmm (initial ++ pathRootmppmpmm) traceRootmppmpmm = some tableRootmppmpmm := by decide +kernel

theorem signsRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : AllHold (SFact.Holds V) tableRootmppmpmm :=
  S.stage_signs hp (inputRootmppmpmm_sound S hp) signsRootmppmpmm_checked

def seedsRootmppmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5,6],(347/500)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,2,3) true .box,(804609/1000000)),
   (.cap (0,2,7) true .box,(813579/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50))]

def ancestorsRootmppmpmm : Array Endpoint := #[
   ]

theorem seedsRootmppmpmm_checked :
    (seedsRootmppmpmm.all (fun (b,v) => b.check inputRootmppmpmm tableRootmppmpmm ancestorsRootmppmpmm v)) = true := by decide +kernel

def stepsRootmppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,6,7⟩)) [2,9,4,8,24],⟨46,true,(111223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [2],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [3,27,7,0,23],⟨15,true,(112463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [10,3,28],⟨12,true,(298463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [3,27,7,29,23],⟨15,true,(14339/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [10,3,30],⟨12,true,(37589/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [3,27,7,31,23],⟨15,true,(28743/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [10,3,32],⟨12,true,(75243/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [3,27,7,33,23],⟨15,true,(57501/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [10,3,34],⟨12,true,(150501/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [3,27,7,35,23],⟨15,true,(57503/500000)⟩⟩]

def recordsRootmppmpmm : Array Endpoint := recordsThrough seedsRootmppmpmm stepsRootmppmpmm 11

theorem recordsRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : RecordsHold A recordsRootmppmpmm := by
  have hsigns := signsRootmppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpmm_sound S hp) records_empty seedsRootmppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpmm stepsRootmppmpmm 11) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpmm.drop 0).take 11) (by decide +kernel)
  exact h0

def factorsRootmppmpmm : List PhysicalFactor := [
   ⟨.endpoint (0,2,8) true 25,[((21/50),[]),((-1),[1,11])]⟩,
   ⟨.endpoint (2,3,8) false 17,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,6,9) false 18,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 19,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,9) true 20,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,7,9) false 22,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) true 21,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,8) true 12,[((-279/1000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 13,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 11,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,4,9) true 14,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 16,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,8) true 15,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 2,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 5,[((-347/500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 4,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 7,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) false 8,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 26,[((-111223/1000000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 27,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 36,[((-57503/500000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,6,7) true 9,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootmppmpmm : List Polynomial := factorsRootmppmpmm.map PhysicalFactor.polynomial

theorem factorsRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : ∀ p ∈ polynomialsRootmppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpmm_sound S hp) (signsRootmppmpmm_sound S hp) (recordsRootmppmpmm_sound S hp)
  decide +kernel

def midRootmppmpmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmpmm : Box := [((400953/500000),(834993/1000000)),((400953/500000),(174197/200000)),((150017/250000),(13539/15625)),((150559/250000),(696373/1000000)),((225913/1000000),(621837/1000000)),((4271/40000),(454067/1000000)),((150809/500000),(50277/100000)),((415109/1000000),(10087/15625)),((31989/50000),(706287/1000000)),((796799/1000000),(432719/500000)),((938383/1000000),1),((66381/500000),(401511/1000000)),((66381/500000),(226899/1000000)),((973221/1000000),1)]

def cutsRootmppmpmm : List Cut := [
   ⟨15,11,true,(105749/1000000)⟩,
   ⟨13,1,true,(347/500)⟩,
   ⟨21,0,true,(347/500)⟩,
   ⟨22,12,true,(10571/100000)⟩,
   ⟨1,2,true,(40967/100000)⟩,
   ⟨1,10,true,(209123/250000)⟩,
   ⟨1,11,false,(287919/500000)⟩,
   ⟨10,3,true,(409631/1000000)⟩,
   ⟨10,13,true,(83653/100000)⟩,
   ⟨16,5,true,(105749/1000000)⟩,
   ⟨23,4,true,(32681/250000)⟩,
   ⟨17,7,true,(317247/1000000)⟩,
   ⟨14,1,true,(400953/500000)⟩,
   ⟨14,9,true,(789139/1000000)⟩,
   ⟨3,8,false,(152993/200000)⟩,
   ⟨5,12,false,(54799/125000)⟩,
   ⟨11,8,true,(84197/250000)⟩,
   ⟨2,6,false,(646519/1000000)⟩,
   ⟨12,7,false,(716293/1000000)⟩,
   ⟨6,8,true,(490941/1000000)⟩,
   ⟨18,4,true,(225913/1000000)⟩,
   ⟨18,5,false,(454067/1000000)⟩,
   ⟨20,6,true,(241177/1000000)⟩,
   ⟨19,3,false,(851517/1000000)⟩,
   ⟨25,0,true,(400953/500000)⟩,
   ⟨27,2,true,(461749/1000000)⟩,
   ⟨0,11,false,(523753/1000000)⟩,
   ⟨1,2,true,(575223/1000000)⟩,
   ⟨1,10,true,(232857/250000)⟩,
   ⟨1,11,false,(82057/200000)⟩,
   ⟨7,11,true,(65297/500000)⟩,
   ⟨8,12,true,(65337/500000)⟩,
   ⟨10,0,false,(174197/200000)⟩,
   ⟨10,3,true,(150037/250000)⟩,
   ⟨10,12,false,(382043/1000000)⟩,
   ⟨10,13,true,(470761/500000)⟩,
   ⟨3,8,false,(706287/1000000)⟩,
   ⟨24,6,true,(143713/500000)⟩,
   ⟨2,6,false,(314321/500000)⟩,
   ⟨12,7,false,(10087/15625)⟩,
   ⟨6,3,false,(696373/1000000)⟩,
   ⟨6,6,false,(50277/100000)⟩,
   ⟨6,8,true,(31989/50000)⟩,
   ⟨20,6,true,(150809/500000)⟩,
   ⟨26,2,false,(174197/200000)⟩,
   ⟨25,1,false,(174197/200000)⟩,
   ⟨1,2,true,(150017/250000)⟩,
   ⟨1,10,true,(938383/1000000)⟩,
   ⟨1,11,false,(401511/1000000)⟩,
   ⟨7,11,true,(66381/500000)⟩,
   ⟨8,12,true,(66381/500000)⟩,
   ⟨4,2,false,(13539/15625)⟩,
   ⟨10,0,false,(834993/1000000)⟩,
   ⟨10,3,true,(150559/250000)⟩,
   ⟨10,12,false,(226899/1000000)⟩,
   ⟨10,13,true,(973221/1000000)⟩,
   ⟨16,5,true,(4271/40000)⟩,
   ⟨17,7,true,(160163/500000)⟩,
   ⟨9,7,true,(415109/1000000)⟩,
   ⟨14,9,true,(796799/1000000)⟩]

theorem midRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : midRootmppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : boxRootmppmpmm.Holds x := by
  have hb := midRootmppmpmm_sound S hp
  have hf := factorsRootmppmpmm_sound S hp
  have b0 : Box.Holds [((400953/500000),(10997/12500)),((400953/500000),(879439/1000000)),((575223/1000000),(879759/1000000)),((409631/1000000),(851517/1000000)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((241177/1000000),(646519/1000000)),((317247/1000000),(716293/1000000)),((490941/1000000),(152993/200000)),((789139/1000000),(432719/500000)),((232857/250000),1),((65297/500000),(82057/200000)),((65337/500000),(54799/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((400953/500000),(834993/1000000)),((400953/500000),(174197/200000)),((150017/250000),(13539/15625)),((150559/250000),(696373/1000000)),((225913/1000000),(621837/1000000)),((4271/40000),(454067/1000000)),((150809/500000),(50277/100000)),((415109/1000000),(10087/15625)),((31989/50000),(706287/1000000)),((796799/1000000),(432719/500000)),((938383/1000000),1),((66381/500000),(401511/1000000)),((66381/500000),(226899/1000000)),((973221/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmpmm.drop 32).take 28) (by decide +kernel)
  exact b1

theorem terminalRootmppmpmm_checked : emptyBox polynomialsRootmppmpmm[3]! boxRootmppmpmm = true := by decide +kernel

theorem caseRootmppmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmpmm) : False :=
  by
  apply emptyBox_sound terminalRootmppmpmm_checked (boxRootmppmpmm_sound S hp)
  apply factorsRootmppmpmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootmppmpmm) (n := 3) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
