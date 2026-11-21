module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmmmpp. -/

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

def pathRootmmmpp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) false,Bracket.fact (1,6,7) true,Bracket.fact (4,6,7) true]

def inputRootmmmpp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : inputRootmmmpp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmmpp : List SignStep := [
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
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,0,9) false),
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,2,7) true),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) true)]

def tableRootmmmpp : List SFact := conclusions (initial ++ pathRootmmmpp) traceRootmmmpp

theorem signsRootmmmpp_checked :
    replaySigns inputRootmmmpp (initial ++ pathRootmmmpp) traceRootmmmpp = some tableRootmmmpp := by decide +kernel

theorem signsRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : AllHold (SFact.Holds V) tableRootmmmpp :=
  S.stage_signs hp (inputRootmmmpp_sound S hp) signsRootmmmpp_checked

def seedsRootmmmpp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,7) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [6],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,4,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,7,8) false [6],(279/1000)),
   (.cost (0,8,9) true [6],(279/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,8) false [6],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [6],(279/1000)),
   (.cost (2,3,4) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,4,9) true [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,8,9) true [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,2,7) true .box,(813579/1000000)),
   (.cap (0,7,8) false .box,(80125707/89401000)),
   (.cap (0,8,9) true .box,(88440/89401)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,7,8) false .box,(58182949/74750000)),
   (.cap (2,3,9) true .box,(217171/250000)),
   (.cap (2,4,9) true .box,(237203/299000)),
   (.cap (2,8,9) true .box,(217171/250000)),
   (.cap (3,4,6) true .box,(13667949/18687500)),
   (.cap (3,4,9) true .box,(21038/37375))]

def ancestorsRootmmmpp : Array Endpoint := #[
   ]

theorem seedsRootmmmpp_checked :
    (seedsRootmmmpp.all (fun (b,v) => b.check inputRootmmmpp tableRootmmmpp ancestorsRootmmmpp v)) = true := by decide +kernel

def stepsRootmmmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,4,6) 7)) [52,36,38],⟨347,false,(136349/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,7,8⟩)) [7,2,0,12,44],⟨18,true,(26577/250000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6] false)) [42],⟨29,true,(81/250)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [4],⟨13,true,(279/1000)⟩⟩]

def recordsRootmmmpp : Array Endpoint := recordsThrough seedsRootmmmpp stepsRootmmmpp 4

theorem recordsRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : RecordsHold A recordsRootmmmpp := by
  have hsigns := signsRootmmmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmmpp_sound S hp) records_empty seedsRootmmmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmmmpp stepsRootmmmpp 4) :=
    S.run_area hsigns hbase (ss := (stepsRootmmmpp.drop 0).take 4) (by decide +kernel)
  exact h0

def factorsRootmmmpp : List PhysicalFactor := [
   ⟨.quadArea (0,8,7,1) false (.original (.scalar 45)) [6] 12 55 2 21,[((-25947/1000000),[]),((449/1000),[0,8]),((19992329/44700500),[0,10])]⟩,
   ⟨.quadArea (4,9,0,2) true (.original (.scalar 50)) [6] 10 29 4 56,[((-8649/1000000),[]),((449/1000),[1,13]),((12869/37375),[3,13]),((-12869/37375),[12])]⟩,
   ⟨.quadArea (8,9,0,2) false (.original (.scalar 46)) [6] 13 33 7 56,[((-25947/1000000),[]),((88440/89401),[1,11]),((-48298951/89401000),[1,13]),((48298951/89401000),[10,13]),((-48298951/89401000),[11,12])]⟩,
   ⟨.quadArea (7,1,2,8) true (.original (.scalar 48)) [6] 14 21 32 15,[((-8649/1000000),[]),((-58182949/74750000),[0,1]),((24620199/74750000),[0,8]),((449/1000),[0,10]),((24620199/74750000),[1,9]),((449/1000),[1,11])]⟩,
   ⟨.quadArea (2,8,9,1) false (.original (.scalar 51)) [6] 33 15 16 23,[((-8649/1000000),[]),((-217171/250000),[0,1]),((104921/250000),[0,10]),((449/1000),[0,12]),((104921/250000),[1,11]),((449/1000),[1,13])]⟩,
   ⟨.quadArea (4,6,2,3) true (.original (.scalar 52)) [7] 27 34 24 25,[((-8649/1000000),[]),((10554523/37375000),[1]),((449/1000),[1,2]),((-13667949/18687500),[1,7]),((-449/1000),[2,6]),((10554523/37375000),[3,7]),((-10554523/37375000),[6]),((449/1000),[7])]⟩,
   ⟨.endpoint (2,3,9) true 49,[((217171/250000),[]),((-1),[1,2]),(1,[1,13]),(1,[2,12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,7) true 54,[((-113651/250000),[]),(1,[2,3]),((-1),[2,8]),((-1),[3,9]),(1,[8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 47,[((237203/299000),[]),((-1),[0]),(1,[0,10]),((-1),[2,10]),(1,[11])]⟩,
   ⟨.endpoint (0,2,4) true 43,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,1,3) false 41,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 25,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,8) false 28,[((-93/1000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,4,6) true 27,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,6,7) false 30,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 31,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 35,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 34,[((721/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 37,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,7) false 36,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 39,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) true 38,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,4,7) false 17,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 18,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 21,[((-279/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 22,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 19,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 20,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 4,[((-279/1000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 6,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,7) false 9,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 8,[((-93/1000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 57,[((-279/1000),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,8,9) true 13,[((-279/1000),[]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (0,6,7) true 11,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) true 40,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (9,1,0,3,4) true true (.original (.scalar 53)),[((-1023/1000),[0]),((137573/299000),[0,3]),((21038/37375),[0,12]),((-1023/1000),[2,12]),((-137573/299000),[3,13]),((137573/299000),[12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (0,2,7,1) [5,6] false) true,[((-93/125),[]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,13]),((-1),[6,13]),((-1),[7]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.quadSupport (7,0,2,8) true (.original (.scalar 45)) [6] (.standard 0),[((79757019/223502500),[1,9]),((2697/5000),[1,11])]⟩,
   ⟨.quadSupport (8,9,0,2) true (.original (.scalar 51)) [6] (.opposite [] [6] (149/20)),[((13857/20000),[1,13]),((87917/500000),[10,13]),((-87917/500000),[11,12])]⟩]

def polynomialsRootmmmpp : List Polynomial := factorsRootmmmpp.map PhysicalFactor.polynomial

theorem factorsRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : ∀ p ∈ polynomialsRootmmmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmmmpp_sound S hp) (signsRootmmmpp_sound S hp) (recordsRootmmmpp_sound S hp)
  decide +kernel

def midRootmmmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmmmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(354823/500000)),((107053/500000),(864527/1000000)),((42203/200000),(54073/62500)),((317247/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmmmpp : List Cut := [
   ⟨31,11,true,(105749/1000000)⟩,
   ⟨36,12,true,(10571/100000)⟩,
   ⟨32,5,true,(105749/1000000)⟩,
   ⟨37,4,true,(10571/100000)⟩,
   ⟨30,9,true,(317247/1000000)⟩,
   ⟨16,6,false,(723949/1000000)⟩,
   ⟨28,7,true,(39591/200000)⟩,
   ⟨33,8,true,(42203/200000)⟩,
   ⟨46,11,false,(19209/40000)⟩,
   ⟨16,6,false,(28617/40000)⟩,
   ⟨28,7,true,(10379/50000)⟩,
   ⟨16,6,false,(177993/250000)⟩,
   ⟨28,7,true,(211479/1000000)⟩,
   ⟨16,6,false,(710573/1000000)⟩,
   ⟨28,7,true,(213059/1000000)⟩,
   ⟨16,6,false,(355003/500000)⟩,
   ⟨28,7,true,(213699/1000000)⟩,
   ⟨16,6,false,(44361/62500)⟩,
   ⟨28,7,true,(213959/1000000)⟩,
   ⟨16,6,false,(709683/1000000)⟩,
   ⟨28,7,true,(13379/62500)⟩,
   ⟨16,6,false,(354823/500000)⟩,
   ⟨28,7,true,(107053/500000)⟩]

theorem midRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : midRootmmmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmmmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmmmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootmmmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmpp) : boxRootmmmpp.Holds x := by
  have hb := midRootmmmpp_sound S hp
  have hf := factorsRootmmmpp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(354823/500000)),((107053/500000),(864527/1000000)),((42203/200000),(54073/62500)),((317247/1000000),(432719/500000)),((171363/250000),1),((105749/1000000),(19209/40000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmmmpp.drop 0).take 23) (by decide +kernel)
  exact b0

def combinationRootmmmpp : Combination := ⟨[.coordinate 7 false,.physical 42,.coordinate 0 true,.coordinate 12 false,.coordinate 1 true,.coordinate 13 false,.coordinate 2 true,.physical 43,.coordinate 6 true,.coordinate 8 false,.coordinate 7 true,.physical 41,.coordinate 9 true,.coordinate 10 true,.coordinate 6 false,.coordinate 10 false,.coordinate 3 true,.coordinate 12 true,.coordinate 9 false,.coordinate 0 false,.coordinate 8 true,.coordinate 3 false,.coordinate 11 true,.coordinate 1 false,.coordinate 2 false,.coordinate 13 true,.coordinate 11 false,.physical 9,.physical 35,.physical 10,.physical 31,.physical 38,.physical 11,.physical 13,.physical 6,.physical 8,.physical 24,.physical 18,.physical 12,.physical 30,.physical 19,.physical 17,.physical 7,.physical 21,.physical 29,.physical 26,.physical 23,.physical 39,.physical 16,.physical 28,.physical 20,.physical 27,.physical 22,.physical 14,.physical 25,.physical 34,.physical 15,.physical 40,.physical 33,.physical 45,.physical 0,.physical 1,.physical 48,.physical 2,.physical 49,.physical 3,.physical 4,.physical 5,.physical 47,.physical 44],
   [(10,[0,1]),
    (10,[2,2,3]),
    (63,[2,4,5]),
    (35,[2,3,6]),
    (4,[2,6,7]),
    (5,[2,8,9]),
    (50,[2,3,10]),
    (27,[2,10,11]),
    (13,[2,3,12]),
    (63,[2,3,13]),
    (22,[2,3,14]),
    (19,[2,11,14]),
    (13,[2,5,15]),
    (2,[4,5,6]),
    (86,[5,6,16]),
    (85,[3,6,10]),
    (23,[1,6,13]),
    (9,[6,17,18]),
    (28,[1,6,19]),
    (60,[5,6,14]),
    (22,[1,6,14]),
    (19,[6,15,15]),
    (4,[5,16,20]),
    (12,[5,12,16]),
    (4,[5,13,16]),
    (2,[5,16,21]),
    (4,[5,14,16]),
    (30,[0,5,16]),
    (1,[5,11,16]),
    (66,[8,13,18]),
    (36,[7,8,13]),
    (27,[8,19,22]),
    (17,[8,22,23]),
    (25,[8,21,22]),
    (19,[8,18,22]),
    (36,[8,15,22]),
    (74,[3,8,22]),
    (72,[8,18,19]),
    (6,[8,18,23]),
    (19,[8,18,24]),
    (4,[7,8,9]),
    (11,[1,7,8]),
    (1,[5,10,13]),
    (25,[10,15,24]),
    (16,[9,10,11]),
    (19,[10,15,18]),
    (34,[10,11,18]),
    (36,[10,15,15]),
    (37,[3,10,15]),
    (16,[7,10,15]),
    (1,[10,11,11]),
    (49,[20,22,23]),
    (51,[1,20,25]),
    (26,[15,19,20]),
    (3,[1,19,20]),
    (52,[0,1,20]),
    (5,[5,7,20]),
    (61,[1,13,19]),
    (3,[13,18,21]),
    (36,[5,13,14]),
    (3,[0,7,13]),
    (19,[11,13,18]),
    (19,[1,13,18]),
    (19,[7,13,15]),
    (8,[7,7,13]),
    (41,[7,11,13]),
    (1,[22,23,23]),
    (3,[21,22,23]),
    (84,[0,22,23]),
    (1,[18,22,23]),
    (53,[15,22,23]),
    (25,[1,22,23]),
    (4,[18,21,22]),
    (3,[17,19,23]),
    (6,[15,17,19]),
    (4,[11,17,18]),
    (42,[7,11,25]),
    (29,[15,19,23]),
    (5,[1,19,23]),
    (16,[1,14,19]),
    (17,[15,15,19]),
    (7,[5,23,24]),
    (1,[0,1,23]),
    (4,[7,7,23]),
    (4,[11,21,24]),
    (1,[0,1,21]),
    (4,[7,18,21]),
    (12,[11,14,18]),
    (6,[5,14,26]),
    (35,[0,5,15]),
    (46,[0,1,15]),
    (6,[0,7,11]),
    (40,[7,9,15]),
    (2,[1,11,18]),
    (4,[5,7,15]),
    (15,[5,11,15]),
    (45,[7,11,26]),
    (1,[7,11,27]),
    (15,[1,28,29]),
    (7,[7,11,29]),
    (4,[1,7,7]),
    (22,[30]),
    (8,[6,30]),
    (60,[8,30]),
    (14,[20,30]),
    (2,[12,30]),
    (34,[25,30]),
    (45,[19,30]),
    (48,[0,30]),
    (15,[15,30]),
    (15,[3,30]),
    (7,[27,30]),
    (5,[1,31]),
    (16,[2,32]),
    (3,[8,32]),
    (35,[20,32]),
    (8,[25,32]),
    (78,[0,32]),
    (39,[15,32]),
    (24,[28,32]),
    (8,[7,32]),
    (3,[11,32]),
    (3,[18,33]),
    (45,[7,33]),
    (2,[1,34]),
    (22,[1,35]),
    (8,[2,36]),
    (35,[6,36]),
    (10,[10,36]),
    (17,[15,36]),
    (18,[19,37]),
    (4,[9,37]),
    (16,[5,38]),
    (28,[5,39]),
    (4,[5,40]),
    (2,[13,41]),
    (100,[0,41]),
    (4,[11,41]),
    (2,[1,42]),
    (2,[43]),
    (9,[6,43]),
    (4,[21,43]),
    (3,[14,43]),
    (46,[0,43]),
    (4,[43,44]),
    (13,[28,43]),
    (51,[8,45]),
    (5,[8,46]),
    (40,[47]),
    (15,[16,47]),
    (38,[13,47]),
    (55,[17,47]),
    (68,[25,47]),
    (6,[24,47]),
    (48,[27,47]),
    (45,[29,47]),
    (13,[2,48]),
    (84,[6,48]),
    (55,[20,48]),
    (53,[12,48]),
    (88,[0,48]),
    (42,[26,48]),
    (9,[28,48]),
    (59,[49]),
    (33,[6,49]),
    (66,[20,49]),
    (36,[25,49]),
    (25,[21,49]),
    (19,[18,49]),
    (36,[15,49]),
    (74,[3,49]),
    (46,[44,49]),
    (27,[29,49]),
    (2,[19,50]),
    (29,[23,50]),
    (3,[15,50]),
    (3,[5,51]),
    (30,[52]),
    (25,[13,52]),
    (69,[25,52]),
    (9,[19,52]),
    (94,[24,52]),
    (1,[21,52]),
    (58,[5,53]),
    (4,[5,54]),
    (57,[19,55]),
    (2,[23,55]),
    (2,[9,55]),
    (19,[18,55]),
    (88,[10,56]),
    (88,[10,57]),
    (7,[22,58]),
    (26,[5,59]),
    (2,[1,60]),
    (11,[1,61]),
    (2,[1,62]),
    (18,[1,63]),
    (2,[1,64]),
    (5,[1,65]),
    (2,[1,66]),
    (19,[5,67]),
    (18,[2,68]),
    (81,[12,68]),
    (36,[13,68]),
    (2,[1,69])]⟩

theorem terminalRootmmmpp_checked : combinationRootmmmpp.check polynomialsRootmmmpp boxRootmmmpp = true := by decide +kernel

theorem caseRootmmmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmmpp) : False :=
  Combination.false_of_check (boxRootmmmpp_sound S hp) (factorsRootmmmpp_sound S hp) terminalRootmmmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
