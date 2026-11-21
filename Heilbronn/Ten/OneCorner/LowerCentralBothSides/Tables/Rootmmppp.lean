module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmmppp. -/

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

def pathRootmmppp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) true,Bracket.fact (0,5,6) true,Bracket.fact (1,6,7) true]

def inputRootmmppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : inputRootmmppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmppp : List SignStep := [
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,6,8),[],9,Bracket.fact (6,8,9) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,2,6,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true)]

def tableRootmmppp : List SFact := conclusions (initial ++ pathRootmmppp) traceRootmmppp

theorem signsRootmmppp_checked :
    replaySigns inputRootmmppp (initial ++ pathRootmmppp) traceRootmmppp = some tableRootmmppp := by decide +kernel

theorem signsRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : AllHold (SFact.Holds V) tableRootmmppp :=
  S.stage_signs hp (inputRootmmppp_sound S hp) signsRootmmppp_checked

def seedsRootmmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [],(93/1000)),
   (.cost (0,1,4) false [],(93/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,8,9) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,6,7) true .box,(72584643249/89401000000)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,6,7) true .box,(217855051/299000000)),
   (.cap (2,3,7) true .box,(20257/25000)),
   (.cap (2,3,9) true .box,(217171/250000)),
   (.cap (2,8,9) true .box,(217171/250000))]

def ancestorsRootmmppp : Array Endpoint := #[
   ]

theorem seedsRootmmppp_checked :
    (seedsRootmmppp.all (fun (b,v) => b.check inputRootmmppp tableRootmmppp ancestorsRootmmppp v)) = true := by decide +kernel

def stepsRootmmppp : List AreaStep := [
   ]

def recordsRootmmppp : Array Endpoint := recordsThrough seedsRootmmppp stepsRootmmppp 0

theorem recordsRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : RecordsHold A recordsRootmmppp := by
  have hsigns := signsRootmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmppp_sound S hp) records_empty seedsRootmmppp_checked
  exact hbase

def factorsRootmmppp : List PhysicalFactor := [
   ⟨.quadArea (2,8,9,1) false (.original (.scalar 41)) [6] 28 14 15 24,[((-8649/1000000),[]),((-217171/250000),[0,1]),((104921/250000),[0,10]),((449/1000),[0,12]),((104921/250000),[1,11]),((449/1000),[1,13])]⟩,
   ⟨.endpoint (2,3,7) true 39,[((20257/25000),[]),((-1),[1,2]),(1,[1,9]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (2,3,9) true 40,[((217171/250000),[]),((-1),[1,2]),(1,[1,13]),(1,[2,12]),((-1),[13])]⟩,
   ⟨.endpoint (1,3,8) false 37,[((237203/299000),[]),((-1),[0]),(1,[0,10]),((-1),[2,10]),(1,[11])]⟩,
   ⟨.endpoint (1,6,7) true 38,[((217855051/299000000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,4) true 35,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,1,3) false 33,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (0,6,7) true 36,[((72584643249/89401000000),[]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 25,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 26,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,6,9) false 27,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,6,7) true 29,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,7,9) false 31,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 30,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,7) false 17,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 18,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 16,[((-93/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,8) false 22,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 23,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 19,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 20,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 21,[((-93/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/1000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 9,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 8,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/1000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,4) false 2,[((-93/1000),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) true 11,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 12,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (0,2,8,9,1) true true (.original (.scalar 34)),[((-603/1000),[0,1]),((1023/1000),[1,13])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,2,8,6) [5] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.quadSupport (1,0,2,6) false (.original (.scalar 32)) [5] (.opposite [] [5] (149/20)),[((-13857/20000),[0,1]),((804609/1000000),[0,6]),((13857/20000),[1,7])]⟩]

def polynomialsRootmmppp : List Polynomial := factorsRootmmppp.map PhysicalFactor.polynomial

theorem factorsRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : ∀ p ∈ polynomialsRootmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmmppp_sound S hp) (signsRootmmppp_sound S hp) (recordsRootmmppp_sound S hp)
  decide +kernel

def midRootmmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmmppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((67967/500000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(672629/1000000)),((317247/1000000),(864527/1000000)),((174723/1000000),(54073/62500)),((317247/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmmppp : List Cut := [
   ⟨25,11,true,(105749/1000000)⟩,
   ⟨30,12,true,(10571/100000)⟩,
   ⟨26,5,true,(105749/1000000)⟩,
   ⟨31,4,true,(10571/100000)⟩,
   ⟨27,7,true,(317247/1000000)⟩,
   ⟨24,9,true,(317247/1000000)⟩,
   ⟨11,6,false,(672629/1000000)⟩,
   ⟨32,4,true,(67967/500000)⟩,
   ⟨40,11,false,(19209/40000)⟩]

theorem midRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : midRootmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmppp) : boxRootmmppp.Holds x := by
  have hb := midRootmmppp_sound S hp
  have hf := factorsRootmmppp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((67967/500000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(672629/1000000)),((317247/1000000),(864527/1000000)),((174723/1000000),(54073/62500)),((317247/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmmppp.drop 0).take 9) (by decide +kernel)
  exact b0

def combinationRootmmppp : Combination := ⟨[.coordinate 7 true,.coordinate 13 false,.coordinate 0 true,.coordinate 8 false,.coordinate 2 true,.coordinate 10 false,.coordinate 12 false,.coordinate 9 true,.coordinate 0 false,.physical 34,.coordinate 7 false,.coordinate 9 false,.coordinate 1 true,.coordinate 10 true,.coordinate 6 true,.physical 35,.coordinate 6 false,.physical 23,.coordinate 11 true,.coordinate 1 false,.coordinate 13 true,.coordinate 2 false,.physical 36,.coordinate 8 true,.coordinate 12 true,.physical 28,.coordinate 3 false,.physical 25,.physical 29,.physical 9,.physical 2,.physical 3,.physical 16,.physical 5,.physical 27,.physical 14,.physical 22,.physical 17,.physical 24,.physical 13,.physical 19,.physical 15,.physical 1,.physical 33,.physical 7,.physical 11,.physical 21,.physical 12,.physical 6,.physical 20,.physical 4,.physical 10,.physical 18,.physical 38,.physical 41,.physical 39,.physical 0,.physical 8,.physical 37],
   [(7,[0,1]),
    (15,[2,2,3]),
    (1,[2,4,5]),
    (20,[0,2,6]),
    (49,[2,6,7]),
    (3,[2,8,9]),
    (55,[2,10,11]),
    (4,[1,2,3]),
    (29,[1,7,12]),
    (3,[1,12,13]),
    (59,[3,4,14]),
    (8,[4,11,14]),
    (5,[4,5,14]),
    (1,[4,6,7]),
    (4,[4,8,15]),
    (6,[4,15,16]),
    (1,[3,4,10]),
    (3,[3,4,11]),
    (7,[4,5,17]),
    (11,[14,18,19]),
    (1,[6,14,18]),
    (3,[9,14,20]),
    (81,[8,10,14]),
    (15,[8,14,15]),
    (16,[14,15,21]),
    (88,[14,16,22]),
    (34,[11,11,14]),
    (16,[9,11,14]),
    (29,[0,8,23]),
    (84,[0,5,23]),
    (12,[0,1,23]),
    (34,[0,6,7]),
    (18,[0,8,16]),
    (2,[0,8,11]),
    (38,[0,8,9]),
    (16,[0,11,19]),
    (7,[0,5,19]),
    (4,[0,6,22]),
    (28,[22,23,23]),
    (18,[13,22,23]),
    (52,[18,19,23]),
    (6,[8,19,23]),
    (22,[8,21,23]),
    (35,[8,16,23]),
    (30,[5,8,23]),
    (39,[1,8,23]),
    (3,[6,22,23]),
    (8,[5,7,7]),
    (7,[6,7,7]),
    (46,[1,7,16]),
    (2,[7,9,16]),
    (17,[7,15,16]),
    (57,[7,10,15]),
    (8,[8,13,15]),
    (7,[1,13,16]),
    (1,[13,16,22]),
    (8,[11,11,13]),
    (1,[6,13,22]),
    (6,[16,18,24]),
    (6,[6,18,19]),
    (1,[15,18,19]),
    (7,[11,11,24]),
    (15,[15,16,20]),
    (33,[9,20,25]),
    (2,[9,15,20]),
    (7,[8,8,19]),
    (8,[8,19,26]),
    (40,[8,16,19]),
    (13,[8,16,26]),
    (15,[8,11,16]),
    (6,[5,8,16]),
    (1,[1,8,16]),
    (6,[8,9,17]),
    (2,[8,15,17]),
    (47,[8,9,25]),
    (64,[8,15,25]),
    (4,[10,19,22]),
    (22,[1,11,19]),
    (4,[1,5,19]),
    (3,[6,16,21]),
    (5,[15,21,25]),
    (34,[3,10,11]),
    (6,[10,15,17]),
    (6,[3,15,25]),
    (16,[6,15,25]),
    (1,[24,27]),
    (8,[8,27]),
    (1,[3,27]),
    (16,[1,28]),
    (11,[14,29]),
    (12,[23,29]),
    (1,[6,29]),
    (1,[17,29]),
    (8,[25,29]),
    (1,[15,30]),
    (7,[15,31]),
    (9,[32]),
    (1,[14,32]),
    (37,[0,32]),
    (4,[23,32]),
    (2,[32,33]),
    (51,[25,32]),
    (19,[6,34]),
    (8,[1,34]),
    (3,[3,35]),
    (12,[15,36]),
    (1,[3,37]),
    (1,[15,37]),
    (18,[1,38]),
    (3,[14,39]),
    (39,[0,40]),
    (49,[8,40]),
    (1,[21,40]),
    (1,[26,40]),
    (18,[14,41]),
    (1,[24,41]),
    (4,[1,42]),
    (11,[2,43]),
    (77,[4,43]),
    (100,[10,43]),
    (31,[11,43]),
    (17,[1,44]),
    (6,[45]),
    (73,[7,45]),
    (7,[13,45]),
    (39,[8,45]),
    (4,[21,45]),
    (7,[17,45]),
    (64,[23,46]),
    (1,[6,46]),
    (88,[14,47]),
    (28,[23,47]),
    (6,[13,47]),
    (4,[20,47]),
    (3,[11,47]),
    (3,[6,47]),
    (12,[17,47]),
    (74,[25,47]),
    (25,[47,48]),
    (100,[0,49]),
    (16,[13,49]),
    (28,[8,49]),
    (8,[19,49]),
    (71,[21,49]),
    (88,[16,49]),
    (28,[3,49]),
    (6,[1,50]),
    (4,[9,50]),
    (36,[1,51]),
    (22,[16,52]),
    (29,[1,53]),
    (1,[9,54]),
    (42,[23,55]),
    (6,[6,55]),
    (4,[15,56]),
    (1,[1,57]),
    (2,[15,58])]⟩

theorem terminalRootmmppp_checked : combinationRootmmppp.check polynomialsRootmmppp boxRootmmppp = true := by decide +kernel

theorem caseRootmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmppp) : False :=
  Combination.false_of_check (boxRootmmppp_sound S hp) (factorsRootmmppp_sound S hp) terminalRootmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
