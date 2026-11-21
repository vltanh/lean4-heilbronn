module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmmpmp. -/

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

def pathRootmmpmp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) true,Bracket.fact (0,5,6) false,Bracket.fact (1,6,7) true]

def inputRootmmpmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : inputRootmmpmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmpmp : List SignStep := [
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
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,2,6,7,9⟩ (Bracket.fact (3,7,9) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) true)]

def tableRootmmpmp : List SFact := conclusions (initial ++ pathRootmmpmp) traceRootmmpmp

theorem signsRootmmpmp_checked :
    replaySigns inputRootmmpmp (initial ++ pathRootmmpmp) traceRootmmpmp = some tableRootmmpmp := by decide +kernel

theorem signsRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : AllHold (SFact.Holds V) tableRootmmpmp :=
  S.stage_signs hp (inputRootmmpmp_sound S hp) signsRootmmpmp_checked

def seedsRootmmpmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [],(93/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,8) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,8) false [],(93/1000)),
   (.cost (1,2,4) true [6],(279/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,6) false .box,(813579/1000000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (1,8,9) true .box,(217171/250000))]

def ancestorsRootmmpmp : Array Endpoint := #[
   ]

theorem seedsRootmmpmp_checked :
    (seedsRootmmpmp.all (fun (b,v) => b.check inputRootmmpmp tableRootmmpmp ancestorsRootmmpmp v)) = true := by decide +kernel

def stepsRootmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [40,19,20],⟨689,false,(170671/250000)⟩⟩]

def recordsRootmmpmp : Array Endpoint := recordsThrough seedsRootmmpmp stepsRootmmpmp 1

theorem recordsRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : RecordsHold A recordsRootmmpmp := by
  have hsigns := signsRootmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmpmp_sound S hp) records_empty seedsRootmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmmpmp stepsRootmmpmp 1) :=
    S.run_area hsigns hbase (ss := (stepsRootmmpmp.drop 0).take 1) (by decide +kernel)
  exact h0

def factorsRootmmpmp : List PhysicalFactor := [
   ⟨.quadArea (1,0,2,6) true (.original (.scalar 37)) [5] 0 3 15 8,[((-8649/1000000),[]),((364579/1000000),[0,1]),((449/1000),[1,7])]⟩,
   ⟨.endpoint (0,2,4) true 39,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,1,3) false 36,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (6,8,9) true 41,[((170671/250000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (2,3,7) true 23,[((-93/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 24,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,8) false 26,[((-93/1000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,4,6) true 25,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,8) false 29,[((-93/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,6,8) false 27,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) false 28,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 30,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,7) true 31,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,7,9) false 33,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) true 32,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,4) true 13,[((-279/1000),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,5) false 14,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,7) false 16,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 21,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 22,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 18,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 19,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/1000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 8,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/1000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 3,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) false 10,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,8,9) true 34,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,6,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.quadSupport (0,2,6,1) true (.original (.scalar 35)) [5] (.opposite [5] [] (149/20)),[((-13857/20000),[0,1]),((13857/20000),[0,6]),((804609/1000000),[1,7])]⟩,
   ⟨.quadSupport (1,0,2,6) true (.original (.scalar 37)) [5] (.standard 0),[((274179/1000000),[0,1]),((2697/5000),[1,7])]⟩,
   ⟨.quadSupport (0,8,6,1) true (.original (.scalar 38)) [5] (.opposite [5] [] (149/20)),[((13857/20000),[0,6]),((-13857/20000),[0,10]),((-897/1000),[6,11]),((897/1000),[7,10])]⟩,
   ⟨.quadSupport (1,0,8,6) false (.original (.scalar 38)) [5] (.standard 0),[((897/1000),[0,6]),((-2697/5000),[0,10]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩,
   ⟨.quadSupport (1,0,8,6) true (.original (.scalar 37)) [5] (.standard 0),[((274179/1000000),[0,10]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩]

def polynomialsRootmmpmp : List Polynomial := factorsRootmmpmp.map PhysicalFactor.polynomial

theorem factorsRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : ∀ p ∈ polynomialsRootmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmmpmp_sound S hp) (signsRootmmpmp_sound S hp) (recordsRootmmpmp_sound S hp)
  decide +kernel

def midRootmmpmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmmpmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(305429/500000)),((2546/15625),(304617/500000)),((317131/1000000),(354823/500000)),((107053/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmmpmp : List Cut := [
   ⟨24,11,true,(105749/1000000)⟩,
   ⟨28,12,true,(10571/100000)⟩,
   ⟨25,5,true,(105749/1000000)⟩,
   ⟨29,4,true,(10571/100000)⟩,
   ⟨30,6,true,(317131/1000000)⟩,
   ⟨10,6,false,(723949/1000000)⟩,
   ⟨22,7,true,(39591/200000)⟩,
   ⟨31,5,true,(157367/1000000)⟩,
   ⟨39,11,false,(19209/40000)⟩,
   ⟨16,4,false,(616419/1000000)⟩,
   ⟨10,6,false,(28617/40000)⟩,
   ⟨22,7,true,(10379/50000)⟩,
   ⟨31,5,true,(20083/125000)⟩,
   ⟨16,4,false,(613123/1000000)⟩,
   ⟨10,6,false,(177993/250000)⟩,
   ⟨22,7,true,(211479/1000000)⟩,
   ⟨31,5,true,(81011/500000)⟩,
   ⟨16,4,false,(305883/500000)⟩,
   ⟨10,6,false,(710573/1000000)⟩,
   ⟨22,7,true,(213059/1000000)⟩,
   ⟨31,5,true,(10161/62500)⟩,
   ⟨16,4,false,(152803/250000)⟩,
   ⟨10,6,false,(355003/500000)⟩,
   ⟨22,7,true,(213699/1000000)⟩,
   ⟨31,5,true,(162801/1000000)⟩,
   ⟨16,4,false,(610987/1000000)⟩,
   ⟨10,6,false,(44361/62500)⟩,
   ⟨22,7,true,(213959/1000000)⟩,
   ⟨31,5,true,(162893/1000000)⟩,
   ⟨16,4,false,(122179/200000)⟩,
   ⟨10,6,false,(709683/1000000)⟩,
   ⟨22,7,true,(13379/62500)⟩,
   ⟨31,5,true,(16293/100000)⟩,
   ⟨16,4,false,(305429/500000)⟩,
   ⟨10,6,false,(354823/500000)⟩,
   ⟨22,7,true,(107053/500000)⟩,
   ⟨31,5,true,(2546/15625)⟩]

theorem midRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : midRootmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmpmp) : boxRootmmpmp.Holds x := by
  have hb := midRootmmpmp_sound S hp
  have hf := factorsRootmmpmp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(122179/200000)),((162893/1000000),(304617/500000)),((317131/1000000),(709683/1000000)),((13379/62500),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmmpmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(305429/500000)),((2546/15625),(304617/500000)),((317131/1000000),(354823/500000)),((107053/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmmpmp.drop 32).take 5) (by decide +kernel)
  exact b1

def combinationRootmmpmp : Combination := ⟨[.coordinate 7 true,.coordinate 13 false,.coordinate 10 true,.physical 35,.coordinate 12 false,.physical 34,.coordinate 0 true,.coordinate 9 true,.physical 36,.coordinate 1 true,.coordinate 8 true,.coordinate 1 false,.coordinate 2 false,.coordinate 2 true,.coordinate 6 true,.coordinate 8 false,.coordinate 9 false,.coordinate 11 true,.coordinate 0 false,.coordinate 10 false,.coordinate 7 false,.coordinate 3 true,.physical 27,.coordinate 3 false,.coordinate 6 false,.coordinate 13 true,.physical 2,.coordinate 12 true,.physical 23,.coordinate 11 false,.physical 24,.physical 5,.physical 6,.physical 15,.physical 18,.physical 1,.physical 26,.physical 9,.physical 8,.physical 11,.physical 13,.physical 20,.physical 17,.physical 4,.physical 32,.physical 10,.physical 22,.physical 12,.physical 21,.physical 33,.physical 3,.physical 7,.physical 14,.physical 19,.physical 37,.physical 40,.physical 41,.physical 0,.physical 38,.physical 42,.physical 43,.physical 44],
   [(1,[0,1]),
    (3,[2,3]),
    (1,[4,5]),
    (44,[4,6,6]),
    (14,[0,4,6]),
    (1,[4,6,7]),
    (1,[4,6,8]),
    (4,[1,9,10]),
    (39,[1,7,9]),
    (1,[1,9,11]),
    (5,[1,9,12]),
    (14,[13,14,15]),
    (25,[13,14,16]),
    (15,[2,3,13]),
    (5,[11,13,17]),
    (1,[4,13,17]),
    (7,[13,18,19]),
    (2,[1,11,13]),
    (22,[13,19,20]),
    (9,[13,15,16]),
    (17,[13,19,19]),
    (1,[5,13,19]),
    (1,[1,10,21]),
    (1,[1,2,21]),
    (1,[1,21,22]),
    (6,[1,3,21]),
    (15,[1,14,14]),
    (3,[14,17,18]),
    (5,[14,17,23]),
    (9,[14,17,19]),
    (1,[4,14,17]),
    (46,[14,18,20]),
    (4,[3,14,18]),
    (35,[3,12,14]),
    (8,[8,14,24]),
    (50,[14,16,16]),
    (4,[1,14,16]),
    (6,[5,14,16]),
    (1,[1,14,19]),
    (74,[0,10,19]),
    (5,[0,4,10]),
    (91,[0,4,7]),
    (2,[0,5,25]),
    (3,[0,18,19]),
    (61,[0,5,18]),
    (68,[0,11,16]),
    (4,[0,5,11]),
    (1,[0,4,23]),
    (15,[0,4,24]),
    (9,[0,19,19]),
    (5,[0,5,19]),
    (12,[0,4,22]),
    (8,[0,4,8]),
    (2,[0,4,5]),
    (6,[10,10,12]),
    (49,[8,10,10]),
    (10,[7,10,18]),
    (34,[2,8,10]),
    (84,[10,11,17]),
    (8,[10,17,20]),
    (11,[10,18,18]),
    (33,[10,11,18]),
    (11,[10,12,18]),
    (7,[10,18,23]),
    (56,[10,18,19]),
    (5,[1,10,24]),
    (22,[8,10,24]),
    (1,[4,8,10]),
    (1,[7,7,19]),
    (16,[4,7,7]),
    (1,[7,18,23]),
    (87,[1,7,24]),
    (5,[5,7,24]),
    (48,[3,7,24]),
    (8,[2,16,20]),
    (1,[2,16,16]),
    (1,[2,4,8]),
    (2,[1,2,8]),
    (1,[2,5,8]),
    (1,[17,18,23]),
    (1,[4,17,18]),
    (2,[11,17,23]),
    (46,[11,17,20]),
    (22,[11,17,19]),
    (7,[11,17,22]),
    (13,[11,17,26]),
    (1,[4,17,23]),
    (1,[11,18,27]),
    (16,[16,16,27]),
    (22,[5,22,25]),
    (28,[11,12,18]),
    (6,[11,18,23]),
    (47,[11,18,24]),
    (2,[12,18,23]),
    (7,[18,23,24]),
    (1,[15,16,18]),
    (12,[3,15,18]),
    (9,[18,19,19]),
    (49,[5,18,22]),
    (49,[3,18,22]),
    (2,[11,12,23]),
    (30,[8,11,20]),
    (53,[1,11,16]),
    (1,[1,12,24]),
    (6,[3,12,15]),
    (3,[3,12,22]),
    (6,[15,16,23]),
    (15,[3,20,24]),
    (1,[4,8,24]),
    (13,[1,24,28]),
    (5,[1,8,24]),
    (18,[3,22,24]),
    (1,[8,8,24]),
    (1,[15,15,20]),
    (50,[15,16,20]),
    (39,[15,19,20]),
    (4,[5,16,29]),
    (1,[4,8,29]),
    (4,[3,4,22]),
    (1,[3,4,8]),
    (5,[13,30]),
    (1,[0,30]),
    (27,[10,30]),
    (1,[23,30]),
    (4,[24,30]),
    (6,[19,30]),
    (9,[14,31]),
    (24,[10,31]),
    (2,[23,31]),
    (39,[20,31]),
    (17,[19,31]),
    (1,[4,31]),
    (5,[22,31]),
    (11,[26,31]),
    (4,[16,32]),
    (20,[1,33]),
    (8,[34]),
    (62,[0,34]),
    (1,[10,34]),
    (1,[7,34]),
    (2,[12,34]),
    (6,[34,35]),
    (49,[22,34]),
    (14,[1,36]),
    (33,[10,37]),
    (8,[20,38]),
    (1,[1,39]),
    (1,[14,40]),
    (1,[0,41]),
    (10,[14,42]),
    (6,[15,42]),
    (16,[20,43]),
    (70,[13,44]),
    (61,[20,44]),
    (52,[16,44]),
    (46,[3,44]),
    (23,[45]),
    (4,[10,45]),
    (93,[7,45]),
    (1,[2,45]),
    (32,[18,45]),
    (6,[12,45]),
    (15,[24,45]),
    (1,[35,45]),
    (16,[13,46]),
    (100,[10,46]),
    (9,[19,46]),
    (1,[4,46]),
    (30,[47]),
    (48,[14,47]),
    (55,[10,47]),
    (9,[2,47]),
    (1,[25,47]),
    (9,[16,47]),
    (1,[4,47]),
    (31,[28,47]),
    (36,[22,47]),
    (61,[0,48]),
    (11,[7,48]),
    (10,[2,48]),
    (23,[18,48]),
    (21,[11,48]),
    (54,[12,48]),
    (8,[24,48]),
    (2,[8,49]),
    (1,[5,50]),
    (4,[4,51]),
    (61,[1,51]),
    (1,[3,52]),
    (20,[24,53]),
    (35,[1,54]),
    (2,[5,55]),
    (4,[5,56]),
    (29,[1,57]),
    (40,[24,58]),
    (55,[15,58]),
    (2,[5,59]),
    (1,[5,60]),
    (2,[5,61])]⟩

theorem terminalRootmmpmp_checked : combinationRootmmpmp.check polynomialsRootmmpmp boxRootmmpmp = true := by decide +kernel

theorem caseRootmmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmpmp) : False :=
  Combination.false_of_check (boxRootmmpmp_sound S hp) (factorsRootmmpmp_sound S hp) terminalRootmmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
