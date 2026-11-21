module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmpp

/-! Exact signed and affine deductions for rootppmmmppp. -/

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

def pathRootppmmmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) true,Bracket.fact (6,8,9) true,Bracket.fact (2,4,6) true]

def inputRootppmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : inputRootppmmmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmppp) (by decide +kernel) hp))) (boxRootppmmmpp_sound S (scope_sound (earlier := pathRootppmmmpp) (later := pathRootppmmmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmppp : List SignStep := [
   .box (0,5,9) true (86223428643/1000000000000),
   .box (0,6,9) true (512905961/20000000000),
   .box (0,7,9) true (19384563091/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false)]

def tableRootppmmmppp : List SFact := conclusions (initial ++ pathRootppmmmppp) traceRootppmmmppp

theorem signsRootppmmmppp_checked :
    replaySigns inputRootppmmmppp (initial ++ pathRootppmmmppp) traceRootppmmmppp = some tableRootppmmmppp := by decide +kernel

theorem signsRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : AllHold (SFact.Holds V) tableRootppmmmppp :=
  S.stage_signs hp (inputRootppmmmppp_sound S hp) signsRootppmmmppp_checked

def seedsRootppmmmppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 2,(428087/1000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,8,9) true [6],(279/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,9) false .box,(3199456183/12500000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,8,9) true .box,(297352672153/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000))]

def ancestorsRootppmmmppp : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 121]

theorem seedsRootppmmmppp_checked :
    (seedsRootppmmmppp.all (fun (b,v) => b.check inputRootppmmmppp tableRootppmmmppp ancestorsRootppmmmppp v)) = true := by decide +kernel

theorem ancestorsRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : RecordsHold A ancestorsRootppmmmppp := by
  intro i hi
  have h : i < 3 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmppp) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmppp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmppp) (by decide +kernel) hp)) 121

def stepsRootppmmmppp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,6,9⟩)) [19,26,21,22,39],⟨236,true,(97907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,9⟩)) [28,2,18,6,37],⟨128,true,(70119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,6,9⟩)) [16,9,2,34,38],⟨68,true,(1041/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 6 8 9)) [16,7,34,0,17,6,38],⟨26,true,(58397/500000)⟩⟩]

def recordsRootppmmmppp : Array Endpoint := recordsThrough seedsRootppmmmppp stepsRootppmmmppp 4

theorem recordsRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : RecordsHold A recordsRootppmmmppp := by
  have hsigns := signsRootppmmmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmppp_sound S hp) (ancestorsRootppmmmppp_sound S hp) seedsRootppmmmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmppp stepsRootppmmmppp 4) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmppp.drop 0).take 4) (by decide +kernel)
  exact h0

def factorsRootppmmmppp : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.original (.contact 1)) [5,6] 10 4 0 1,[((-6874304810139/125000000000000),[]),((93/125),[0,1]),((-93/125),[1]),(1,[1,1])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 20,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 21,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 40,[((-97907/1000000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,6) true 22,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) true 27,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 28,[((-279/1000),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,5,7) false 23,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 24,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,8) false 25,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 26,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 29,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,7,8) true 32,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 30,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 31,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) true 33,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,7) true 12,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 41,[((-70119/500000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,5) false 11,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 13,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,7) false 14,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 15,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,8,9) true 18,[((-279/1000),[]),((-1),[0,10]),(1,[0,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (1,6,8) false 16,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 43,[((-58397/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,6,7) true 8,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,8) false 42,[((-1041/8000),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (6,8,9) true 34,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,8,3,1,0) true true (.original (.scalar 35)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((9671190683/12500000000),[1,11])]⟩,
   ⟨.pentagon (0,2,8,9,1) true true (.original (.scalar 36)),[((-9588043817/12500000000),[0,1]),((1023/1000),[1,13])]⟩,
   ⟨.relation (.quad (0,2,6,9) [5] false) true,[((-449/1000),[]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (0,2,7,9) [5] false) true,[((-449/1000),[]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,2,8,4) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,3]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,4,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[12])]⟩]

def polynomialsRootppmmmppp : List Polynomial := factorsRootppmmmppp.map PhysicalFactor.polynomial

theorem factorsRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : ∀ p ∈ polynomialsRootppmmmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmppp_sound S hp) (signsRootppmmmppp_sound S hp) (recordsRootppmmmppp_sound S hp)
  decide +kernel

def midRootppmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290939/1000000)),((417837/500000),1)]

def boxRootppmmmppp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(19661/25000)),((37733/200000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppmmmppp : List Cut := [
   ⟨4,12,false,(290629/1000000)⟩,
   ⟨7,8,true,(235303/1000000)⟩,
   ⟨6,6,false,(19661/25000)⟩]

theorem midRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : midRootppmmmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : boxRootppmmmppp.Holds x := by
  have hb := midRootppmmmppp_sound S hp
  have hf := factorsRootppmmmppp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(19661/25000)),((37733/200000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmppp.drop 0).take 3) (by decide +kernel)
  exact b0

def combinationRootppmmmppp : Combination := ⟨[.coordinate 1 false,.coordinate 13 false,.physical 34,.coordinate 0 true,.coordinate 4 true,.coordinate 8 false,.coordinate 5 true,.coordinate 10 false,.coordinate 6 true,.coordinate 8 true,.coordinate 4 false,.coordinate 12 true,.coordinate 9 false,.physical 33,.coordinate 12 false,.physical 35,.coordinate 1 true,.coordinate 2 true,.coordinate 3 true,.coordinate 9 true,.coordinate 11 true,.coordinate 6 false,.coordinate 7 false,.coordinate 0 false,.coordinate 7 true,.coordinate 2 false,.coordinate 10 true,.coordinate 11 false,.coordinate 3 false,.coordinate 5 false,.coordinate 13 true,.physical 26,.physical 29,.physical 3,.physical 8,.physical 19,.physical 4,.physical 24,.physical 23,.physical 27,.physical 10,.physical 20,.physical 28,.physical 11,.physical 16,.physical 5,.physical 14,.physical 13,.physical 18,.physical 22,.physical 30,.physical 12,.physical 7,.physical 15,.physical 21,.physical 25,.physical 17,.physical 32,.physical 6,.physical 31,.physical 9,.physical 0,.physical 38,.physical 39,.physical 40,.physical 41,.physical 1,.physical 2,.physical 36,.physical 37],
   [(187,[0,1]),
    (80,[1,2]),
    (51,[3,4,5]),
    (7,[3,6,7]),
    (48,[3,5,8]),
    (38,[3,9,10]),
    (119,[3,5,9]),
    (82,[2,3,11]),
    (4,[3,12,13]),
    (68,[3,14,15]),
    (24,[2,2,3]),
    (161,[5,15,16]),
    (54,[2,2,17]),
    (72,[7,18,18]),
    (1,[4,12,18]),
    (31,[1,4,18]),
    (264,[2,18,19]),
    (89,[1,18,20]),
    (37,[11,12,18]),
    (181,[1,18,21]),
    (141,[2,18,22]),
    (328,[12,12,18]),
    (215,[7,12,18]),
    (48,[1,12,18]),
    (26,[12,13,18]),
    (9,[1,7,18]),
    (144,[2,7,18]),
    (29,[4,8,23]),
    (5,[4,7,24]),
    (25,[4,9,25]),
    (208,[4,9,15]),
    (16,[1,4,26]),
    (4,[4,20,21]),
    (1,[4,20,27]),
    (20,[4,13,20]),
    (34,[4,11,23]),
    (26,[4,11,25]),
    (29,[4,7,23]),
    (28,[4,13,23]),
    (25,[0,1,4]),
    (46,[4,7,25]),
    (10,[4,13,25]),
    (70,[4,5,22]),
    (1,[0,6,8]),
    (1,[1,6,8]),
    (2,[0,6,24]),
    (281,[6,9,21]),
    (68,[6,7,9]),
    (7,[6,7,28]),
    (46,[6,7,21]),
    (24,[6,14,21]),
    (94,[6,13,21]),
    (7,[6,14,22]),
    (1,[6,7,27]),
    (13,[6,7,13]),
    (228,[8,8,23]),
    (200,[8,13,24]),
    (428,[2,8,24]),
    (599,[8,9,25]),
    (239,[1,8,26]),
    (748,[8,20,23]),
    (282,[8,20,28]),
    (149,[7,8,20]),
    (19,[8,20,27]),
    (231,[8,13,20]),
    (315,[7,8,23]),
    (316,[8,13,23]),
    (320,[0,1,8]),
    (135,[1,8,25]),
    (211,[8,10,12]),
    (69,[2,8,12]),
    (208,[7,9,24]),
    (15,[13,19,24]),
    (136,[13,20,24]),
    (650,[11,23,24]),
    (231,[0,11,24]),
    (181,[11,14,24]),
    (287,[7,23,24]),
    (39,[2,24,28]),
    (32,[7,12,24]),
    (149,[7,7,24]),
    (363,[7,13,24]),
    (219,[14,15,24]),
    (317,[2,13,24]),
    (203,[2,2,24]),
    (195,[9,9,15]),
    (68,[0,9,20]),
    (136,[1,9,20]),
    (114,[9,11,12]),
    (1000,[7,9,23]),
    (256,[9,15,23]),
    (165,[0,9,12]),
    (184,[9,15,28]),
    (32,[9,15,22]),
    (114,[1,5,9]),
    (122,[9,12,15]),
    (4,[1,9,15]),
    (5,[1,2,9]),
    (101,[1,19,26]),
    (32,[19,20,21]),
    (171,[2,11,19]),
    (69,[7,19,23]),
    (160,[0,7,19]),
    (65,[0,1,19]),
    (51,[5,13,19]),
    (144,[1,20,26]),
    (181,[1,11,26]),
    (7,[1,26,29]),
    (497,[1,22,26]),
    (42,[12,13,26]),
    (162,[1,7,26]),
    (177,[14,15,26]),
    (119,[13,15,26]),
    (72,[13,13,26]),
    (33,[20,20,21]),
    (7,[11,20,29]),
    (25,[11,20,21]),
    (497,[11,20,22]),
    (162,[7,11,20]),
    (235,[2,11,20]),
    (46,[7,20,30]),
    (127,[7,20,23]),
    (11,[0,20,25]),
    (1,[0,20,28]),
    (95,[0,7,20]),
    (252,[0,1,20]),
    (73,[0,13,20]),
    (107,[5,20,21]),
    (53,[7,20,22]),
    (119,[5,13,20]),
    (136,[12,13,20]),
    (7,[14,15,20]),
    (61,[11,23,25]),
    (17,[0,1,11]),
    (95,[7,11,25]),
    (17,[11,14,25]),
    (68,[11,13,25]),
    (22,[10,11,22]),
    (181,[1,11,21]),
    (263,[7,11,22]),
    (11,[1,13,30]),
    (24,[23,23,23]),
    (54,[23,23,25]),
    (122,[22,23,23]),
    (96,[0,1,23]),
    (81,[22,23,25]),
    (7,[10,15,23]),
    (52,[1,5,23]),
    (216,[7,7,23]),
    (259,[7,13,23]),
    (112,[0,0,1]),
    (42,[0,1,25]),
    (1,[0,1,28]),
    (182,[0,1,7]),
    (72,[0,2,7]),
    (69,[0,13,15]),
    (7,[2,7,25]),
    (2,[10,15,28]),
    (33,[12,15,28]),
    (78,[1,2,28]),
    (46,[1,10,21]),
    (36,[7,10,22]),
    (17,[1,7,10]),
    (4,[10,14,15]),
    (6,[1,21,29]),
    (226,[7,12,21]),
    (480,[12,13,21]),
    (80,[7,15,21]),
    (337,[14,15,21]),
    (94,[13,15,21]),
    (531,[5,7,22]),
    (218,[12,13,22]),
    (86,[2,7,22]),
    (81,[2,15,22]),
    (52,[12,13,14]),
    (119,[2,12,13]),
    (11,[7,15,27]),
    (133,[1,2,7]),
    (21,[2,14,15]),
    (453,[11,31]),
    (67,[22,31]),
    (11,[27,31]),
    (54,[13,31]),
    (1,[2,31]),
    (7,[2,32]),
    (11,[20,33]),
    (95,[7,34]),
    (52,[1,35]),
    (79,[3,36]),
    (68,[18,36]),
    (559,[24,36]),
    (4,[19,36]),
    (271,[26,36]),
    (17,[11,36]),
    (54,[10,36]),
    (312,[21,36]),
    (72,[2,36]),
    (191,[20,37]),
    (48,[7,37]),
    (68,[16,38]),
    (31,[4,38]),
    (48,[12,38]),
    (111,[7,38]),
    (187,[9,39]),
    (29,[21,39]),
    (5,[22,39]),
    (7,[7,39]),
    (1,[27,39]),
    (20,[13,39]),
    (7,[2,39]),
    (68,[9,40]),
    (1,[27,40]),
    (20,[13,40]),
    (119,[9,41]),
    (7,[22,41]),
    (7,[2,41]),
    (145,[15,42]),
    (265,[11,43]),
    (33,[1,43]),
    (7,[1,44]),
    (198,[1,45]),
    (35,[8,46]),
    (119,[13,46]),
    (119,[9,47]),
    (86,[10,47]),
    (62,[1,48]),
    (33,[15,49]),
    (318,[50]),
    (654,[18,50]),
    (89,[11,50]),
    (101,[30,50]),
    (435,[23,50]),
    (101,[0,50]),
    (161,[10,50]),
    (200,[21,50]),
    (428,[22,50]),
    (170,[5,50]),
    (328,[12,50]),
    (115,[7,50]),
    (136,[27,50]),
    (79,[4,51]),
    (228,[8,51]),
    (123,[23,51]),
    (278,[25,51]),
    (428,[22,51]),
    (8,[7,51]),
    (69,[27,51]),
    (79,[13,51]),
    (101,[24,52]),
    (136,[20,52]),
    (114,[5,52]),
    (119,[2,52]),
    (319,[9,53]),
    (2,[28,53]),
    (46,[7,53]),
    (24,[14,53]),
    (92,[13,53]),
    (7,[2,53]),
    (952,[8,54]),
    (76,[9,54]),
    (289,[23,54]),
    (42,[0,54]),
    (184,[28,54]),
    (32,[22,54]),
    (122,[12,54]),
    (133,[55]),
    (714,[16,55]),
    (7,[17,55]),
    (29,[4,55]),
    (228,[8,55]),
    (1000,[9,55]),
    (69,[19,55]),
    (869,[30,55]),
    (410,[28,55]),
    (7,[29,55]),
    (428,[22,55]),
    (167,[7,55]),
    (53,[27,55]),
    (337,[14,55]),
    (288,[56]),
    (26,[3,56]),
    (26,[18,56]),
    (200,[8,56]),
    (428,[24,56]),
    (170,[9,56]),
    (328,[19,56]),
    (376,[26,56]),
    (136,[20,56]),
    (88,[10,56]),
    (89,[14,56]),
    (409,[2,56]),
    (490,[57]),
    (801,[3,57]),
    (483,[16,57]),
    (7,[17,57]),
    (103,[18,57]),
    (33,[4,57]),
    (228,[8,57]),
    (101,[19,57]),
    (181,[11,57]),
    (7,[29,57]),
    (428,[22,57]),
    (19,[7,57]),
    (511,[9,58]),
    (333,[19,58]),
    (6,[10,58]),
    (428,[22,58]),
    (225,[7,58]),
    (92,[14,58]),
    (26,[13,58]),
    (62,[2,58]),
    (911,[1,59]),
    (38,[21,60]),
    (51,[15,61]),
    (55,[15,62]),
    (4,[15,63]),
    (78,[1,64]),
    (11,[1,65]),
    (42,[66]),
    (22,[4,66]),
    (265,[26,66]),
    (1,[28,66]),
    (304,[21,66]),
    (1,[27,66]),
    (33,[15,67]),
    (12,[1,68]),
    (37,[15,69])]⟩

theorem terminalRootppmmmppp_checked : combinationRootppmmmppp.check polynomialsRootppmmmppp boxRootppmmmppp = true := by decide +kernel

theorem caseRootppmmmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmppp) : False :=
  Combination.false_of_check (boxRootppmmmppp_sound S hp) (factorsRootppmmmppp_sound S hp) terminalRootppmmmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
