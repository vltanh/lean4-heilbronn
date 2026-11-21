module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmpm

/-! Exact signed and affine deductions for rootppmmmpmp. -/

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

def pathRootppmmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) true,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) true]

def inputRootppmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : inputRootppmmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmpmp) (by decide +kernel) hp))) (boxRootppmmmpm_sound S (scope_sound (earlier := pathRootppmmmpm) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmpmp : List SignStep := [
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false)]

def tableRootppmmmpmp : List SFact := conclusions (initial ++ pathRootppmmmpmp) traceRootppmmmpmp

theorem signsRootppmmmpmp_checked :
    replaySigns inputRootppmmmpmp (initial ++ pathRootppmmmpmp) traceRootppmmmpmp = some tableRootppmmmpmp := by decide +kernel

theorem signsRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : AllHold (SFact.Holds V) tableRootppmmmpmp :=
  S.stage_signs hp (inputRootppmmmpmp_sound S hp) signsRootppmmmpmp_checked

def seedsRootppmmmpmp : List (Seed × ℚ) := [
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 0,(60101/500000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 1,(18341/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000))]

def ancestorsRootppmmmpmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 127]

theorem seedsRootppmmmpmp_checked :
    (seedsRootppmmmpmp.all (fun (b,v) => b.check inputRootppmmmpmp tableRootppmmmpmp ancestorsRootppmmmpmp v)) = true := by decide +kernel

theorem ancestorsRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : RecordsHold A ancestorsRootppmmmpmp := by
  intro i hi
  have h : i < 2 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmpmp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmpmp) (by decide +kernel) hp)) 127

def stepsRootppmmmpmp : List AreaStep := [
   ]

def recordsRootppmmmpmp : Array Endpoint := recordsThrough seedsRootppmmmpmp stepsRootppmmmpmp 0

theorem recordsRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : RecordsHold A recordsRootppmmmpmp := by
  have hsigns := signsRootppmmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmpmp_sound S hp) (ancestorsRootppmmmpmp_sound S hp) seedsRootppmmmpmp_checked
  exact hbase

def factorsRootppmmmpmp : List PhysicalFactor := [
   ⟨.endpoint (2,3,8) false 10,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,8) false 12,[((-60101/500000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,4,6) true 11,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,8) false 17,[((-93/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,7,9) true 18,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 19,[((-18341/125000),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (2,5,7) false 13,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 14,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,8) false 15,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 16,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 20,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,7,8) true 23,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 21,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 22,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) true 24,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (4,6,8) true 25,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,9) false 26,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 3,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 4,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,9) true 5,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 9,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 6,[((-93/1000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,9) true 7,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,9) true 8,[((-93/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,8) true 1,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,1,9) false 0,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,6,7) true 2,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,8,9) false 27,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩]

def polynomialsRootppmmmpmp : List Polynomial := factorsRootppmmmpmp.map PhysicalFactor.polynomial

theorem factorsRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : ∀ p ∈ polynomialsRootppmmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmpmp_sound S hp) (signsRootppmmmpmp_sound S hp) (recordsRootppmmmpmp_sound S hp)
  decide +kernel

def midRootppmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(19661/25000)),((37733/200000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmmmpmp : List Cut := [
   ⟨4,8,true,(235303/1000000)⟩,
   ⟨2,6,false,(19661/25000)⟩]

theorem midRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : midRootppmmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : boxRootppmmmpmp.Holds x := by
  have hb := midRootppmmmpmp_sound S hp
  have hf := factorsRootppmmmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(19661/25000)),((37733/200000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmpmp.drop 0).take 2) (by decide +kernel)
  exact b0

def combinationRootppmmmpmp : Combination := ⟨[.coordinate 0 true,.physical 29,.coordinate 1 true,.coordinate 5 true,.coordinate 7 false,.physical 28,.coordinate 2 true,.coordinate 3 true,.coordinate 12 true,.coordinate 10 false,.coordinate 6 true,.physical 30,.coordinate 11 true,.coordinate 13 false,.coordinate 8 false,.coordinate 9 false,.coordinate 4 true,.coordinate 7 true,.coordinate 0 false,.coordinate 8 true,.coordinate 2 false,.coordinate 3 false,.coordinate 12 false,.coordinate 13 true,.coordinate 6 false,.coordinate 9 true,.coordinate 1 false,.coordinate 10 true,.coordinate 5 false,.coordinate 4 false,.coordinate 11 false,.physical 24,.physical 25,.physical 0,.physical 1,.physical 5,.physical 19,.physical 7,.physical 22,.physical 17,.physical 8,.physical 13,.physical 16,.physical 23,.physical 3,.physical 11,.physical 10,.physical 20,.physical 26,.physical 9,.physical 4,.physical 12,.physical 18,.physical 14,.physical 27,.physical 2,.physical 15,.physical 21,.physical 6],
   [(127,[0,1,1]),
    (2013,[2,3,4]),
    (510,[2,3,5]),
    (1369,[1,6,7]),
    (10,[6,8,9]),
    (105,[3,4,7]),
    (137,[7,10,11]),
    (10000,[7,12,13]),
    (3944,[7,8,13]),
    (1444,[4,7,14]),
    (543,[1,4,7]),
    (4317,[7,15,15]),
    (796,[5,7,13]),
    (2218,[1,7,13]),
    (62,[10,13,16]),
    (166,[16,17,18]),
    (582,[9,16,17]),
    (1354,[16,19,20]),
    (962,[11,16,19]),
    (183,[12,16,21]),
    (702,[4,12,16]),
    (99,[12,16,22]),
    (317,[5,12,16]),
    (283,[1,12,16]),
    (1,[8,16,18]),
    (30,[16,18,23]),
    (12,[5,16,18]),
    (54,[9,16,20]),
    (1063,[5,16,20]),
    (525,[1,16,20]),
    (22,[11,16,21]),
    (452,[15,16,24]),
    (1444,[4,14,16]),
    (62,[9,13,16]),
    (484,[1,11,16]),
    (2240,[3,19,24]),
    (941,[3,9,19]),
    (69,[3,13,19]),
    (7,[3,9,25]),
    (146,[3,12,24]),
    (35,[3,8,18]),
    (38,[3,8,26]),
    (117,[3,14,26]),
    (18,[3,13,26]),
    (1146,[3,5,24]),
    (1009,[1,3,24]),
    (881,[3,4,9]),
    (1014,[1,3,14]),
    (62,[3,5,15]),
    (500,[3,5,9]),
    (2489,[10,13,19]),
    (1973,[10,11,19]),
    (1964,[10,15,27]),
    (3723,[10,12,21]),
    (34,[10,12,28]),
    (155,[4,10,12]),
    (1545,[10,12,15]),
    (2391,[9,10,12]),
    (848,[10,12,13]),
    (5862,[5,10,12]),
    (3249,[1,10,12]),
    (1857,[8,10,13]),
    (1009,[10,18,18]),
    (210,[10,15,18]),
    (300,[10,15,20]),
    (345,[10,15,29]),
    (1259,[4,10,13]),
    (3711,[10,14,15]),
    (1562,[10,15,15]),
    (1545,[10,13,15]),
    (2391,[9,10,13]),
    (702,[10,11,13]),
    (693,[5,12,17]),
    (4011,[8,17,21]),
    (1469,[4,8,17]),
    (481,[8,15,17]),
    (3881,[8,9,17]),
    (4769,[8,13,17]),
    (702,[8,11,17]),
    (4545,[5,8,17]),
    (1604,[1,8,17]),
    (155,[4,9,17]),
    (1418,[4,5,17]),
    (1135,[5,14,17]),
    (510,[1,14,17]),
    (1545,[9,15,17]),
    (2391,[9,9,17]),
    (6034,[5,9,17]),
    (1141,[1,9,17]),
    (1707,[5,5,17]),
    (2263,[1,5,17]),
    (397,[11,19,27]),
    (1535,[12,19,26]),
    (492,[12,19,22]),
    (400,[12,13,19]),
    (2059,[8,15,19]),
    (713,[8,13,19]),
    (5864,[15,19,26]),
    (364,[11,19,20]),
    (135,[11,19,21]),
    (4680,[13,14,19]),
    (2031,[11,15,19]),
    (297,[1,15,19]),
    (2343,[9,13,19]),
    (986,[11,13,19]),
    (296,[11,11,19]),
    (364,[1,11,19]),
    (854,[8,18,25]),
    (252,[8,25,26]),
    (1064,[4,8,25]),
    (2621,[8,14,25]),
    (1482,[5,14,25]),
    (4440,[1,9,25]),
    (297,[5,11,25]),
    (1010,[8,11,27]),
    (4221,[11,23,27]),
    (4440,[15,18,27]),
    (4884,[11,18,27]),
    (964,[15,20,27]),
    (2205,[9,20,27]),
    (929,[11,20,27]),
    (1392,[15,21,27]),
    (1929,[4,11,27]),
    (1761,[5,15,27]),
    (4884,[5,11,27]),
    (1023,[8,12,18]),
    (262,[8,12,20]),
    (7076,[8,12,14]),
    (2964,[12,23,26]),
    (347,[12,18,26]),
    (6079,[12,18,21]),
    (1815,[12,26,26]),
    (729,[12,20,26]),
    (3735,[12,21,26]),
    (463,[12,26,28]),
    (2117,[4,12,26]),
    (557,[12,15,26]),
    (2205,[9,12,26]),
    (7,[12,15,29]),
    (283,[11,12,29]),
    (180,[11,12,24]),
    (779,[4,12,22]),
    (2679,[5,12,14]),
    (1944,[12,15,22]),
    (1878,[9,12,22]),
    (1256,[12,13,22]),
    (5261,[5,12,22]),
    (4780,[1,12,22]),
    (5815,[8,8,18]),
    (2100,[8,8,30]),
    (243,[8,23,24]),
    (1871,[5,8,23]),
    (1158,[1,8,23]),
    (4692,[8,18,21]),
    (4165,[8,14,18]),
    (3413,[8,9,18]),
    (5881,[5,8,18]),
    (628,[1,8,18]),
    (410,[1,8,20]),
    (1491,[8,24,30]),
    (610,[8,11,24]),
    (513,[8,9,30]),
    (2100,[8,9,13]),
    (3513,[8,13,30]),
    (3294,[5,8,30]),
    (2714,[18,20,23]),
    (339,[20,23,26]),
    (1289,[11,23,26]),
    (2757,[21,23,24]),
    (2404,[15,21,23]),
    (1158,[13,21,23]),
    (1247,[5,21,23]),
    (210,[4,23,24]),
    (4769,[13,23,24]),
    (4652,[5,23,24]),
    (1711,[1,23,24]),
    (5225,[9,14,23]),
    (677,[5,14,23]),
    (2714,[1,11,23]),
    (2714,[5,5,23]),
    (10,[18,18,18]),
    (116,[18,18,20]),
    (40,[14,18,18]),
    (3838,[18,20,26]),
    (297,[15,18,26]),
    (638,[18,20,21]),
    (272,[14,18,21]),
    (960,[15,18,21]),
    (321,[11,18,21]),
    (4757,[5,18,21]),
    (826,[14,18,29]),
    (40,[15,18,29]),
    (1111,[14,18,24]),
    (38,[9,14,18]),
    (2808,[5,14,18]),
    (2772,[9,13,18]),
    (4884,[1,9,18]),
    (116,[1,11,18]),
    (328,[1,5,18]),
    (929,[20,20,26]),
    (667,[15,20,26]),
    (1901,[15,21,26]),
    (836,[11,21,26]),
    (465,[1,26,28]),
    (1227,[4,11,26]),
    (4003,[13,14,26]),
    (276,[5,20,21]),
    (1233,[9,13,20]),
    (524,[15,21,29]),
    (731,[9,13,21]),
    (520,[4,5,29]),
    (41,[5,15,29]),
    (96,[9,14,28]),
    (3300,[1,4,24]),
    (2052,[13,14,24]),
    (5267,[9,15,24]),
    (4566,[5,15,24]),
    (1009,[5,11,24]),
    (1009,[1,11,24]),
    (3711,[4,14,14]),
    (1562,[4,14,15]),
    (798,[4,9,14]),
    (258,[4,11,14]),
    (4182,[4,5,15]),
    (1545,[9,13,15]),
    (2391,[9,9,13]),
    (4769,[9,13,13]),
    (2941,[5,9,13]),
    (980,[5,11,30]),
    (410,[5,11,13]),
    (2714,[1,1,13]),
    (2354,[13,31]),
    (1987,[1,31]),
    (14,[3,32]),
    (65,[25,32]),
    (536,[24,32]),
    (1725,[30,32]),
    (1100,[33]),
    (83,[16,33]),
    (499,[19,33]),
    (410,[8,33]),
    (5717,[23,33]),
    (3955,[18,33]),
    (929,[20,33]),
    (2205,[21,33]),
    (463,[28,33]),
    (137,[24,33]),
    (1929,[4,33]),
    (964,[15,33]),
    (2205,[9,33]),
    (980,[11,34]),
    (262,[11,35]),
    (649,[0,36]),
    (497,[2,36]),
    (410,[6,36]),
    (1146,[10,36]),
    (788,[25,36]),
    (6079,[12,36]),
    (5815,[8,36]),
    (3193,[4,36]),
    (677,[14,36]),
    (4884,[9,36]),
    (1158,[13,36]),
    (4757,[5,36]),
    (463,[6,37]),
    (137,[10,37]),
    (1036,[19,37]),
    (7,[25,37]),
    (881,[4,37]),
    (37,[22,37]),
    (500,[5,37]),
    (21,[18,38]),
    (1,[26,38]),
    (134,[19,39]),
    (1175,[4,39]),
    (50,[13,39]),
    (10,[5,39]),
    (465,[1,39]),
    (383,[16,40]),
    (1030,[5,40]),
    (1358,[1,40]),
    (610,[8,41]),
    (3921,[12,42]),
    (3300,[17,43]),
    (3488,[14,43]),
    (461,[8,44]),
    (2679,[5,45]),
    (297,[25,46]),
    (61,[29,46]),
    (276,[5,46]),
    (1,[16,47]),
    (461,[27,47]),
    (8143,[7,48]),
    (1400,[27,48]),
    (1270,[26,48]),
    (307,[29,48]),
    (62,[28,48]),
    (3300,[24,48]),
    (4614,[4,48]),
    (5193,[14,48]),
    (6175,[15,48]),
    (3193,[13,48]),
    (300,[11,48]),
    (1535,[1,48]),
    (702,[11,49]),
    (69,[3,50]),
    (400,[12,50]),
    (713,[8,50]),
    (1,[29,50]),
    (4680,[14,50]),
    (2377,[19,51]),
    (180,[12,51]),
    (137,[9,51]),
    (1146,[5,51]),
    (1009,[1,51]),
    (4350,[10,52]),
    (43,[4,52]),
    (2329,[15,52]),
    (102,[9,52]),
    (986,[13,52]),
    (659,[11,52]),
    (2538,[5,52]),
    (4158,[53]),
    (62,[3,53]),
    (3300,[10,53]),
    (4614,[17,53]),
    (1482,[19,53]),
    (4614,[25,53]),
    (5832,[27,53]),
    (3193,[23,53]),
    (2045,[18,53]),
    (1625,[26,53]),
    (276,[21,53]),
    (626,[29,53]),
    (62,[16,54]),
    (8029,[19,54]),
    (2100,[8,54]),
    (3903,[21,54]),
    (4769,[4,54]),
    (1545,[15,54]),
    (2391,[9,54]),
    (4769,[13,54]),
    (4652,[5,54]),
    (1711,[1,54]),
    (43,[3,55]),
    (3805,[19,55]),
    (4182,[25,55]),
    (3300,[24,55]),
    (1418,[4,55]),
    (2280,[9,55]),
    (1431,[5,55]),
    (1659,[1,55]),
    (4614,[4,56]),
    (40,[1,57]),
    (137,[24,58])]⟩

theorem terminalRootppmmmpmp_checked : combinationRootppmmmpmp.check polynomialsRootppmmmpmp boxRootppmmmpmp = true := by decide +kernel

theorem caseRootppmmmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmpmp) : False :=
  Combination.false_of_check (boxRootppmmmpmp_sound S hp) (factorsRootppmmmpmp_sound S hp) terminalRootppmmmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
