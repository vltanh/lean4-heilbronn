module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmpmpp. -/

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

def pathRootpmmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true]

def inputRootpmmpmpp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : inputRootpmmpmpp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmpmpp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨7,0,1,5,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmpp : List SFact := conclusions (initial ++ pathRootpmmpmpp) traceRootpmmpmpp

theorem signsRootpmmpmpp_checked :
    replaySigns inputRootpmmpmpp (initial ++ pathRootpmmpmpp) traceRootpmmpmpp = some tableRootpmmpmpp := by decide +kernel

theorem signsRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : AllHold (SFact.Holds V) tableRootpmmpmpp :=
  S.stage_signs hp (inputRootpmmpmpp_sound S hp) signsRootpmmpmpp_checked

def seedsRootpmmpmpp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,7,9) true [],(93/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,2,9) true .box,(897/1000))]

def ancestorsRootpmmpmpp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmpp_checked :
    (seedsRootpmmpmpp.all (fun (b,v) => b.check inputRootpmmpmpp tableRootpmmpmpp ancestorsRootpmmpmpp v)) = true := by decide +kernel

def stepsRootpmmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [21,2,8],⟨259,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 7)) [21,17,10],⟨27,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,10,23],⟨59,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,24,5,19,22],⟨79,true,(104241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,24],⟨259,false,(35053/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,25],⟨27,false,(699759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [11],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,25,27],⟨59,true,(13261/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,29,5,19,26],⟨79,true,(13267/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,29],⟨259,false,(87239/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,30],⟨27,false,(87233/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,30,32],⟨59,true,(106629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,33,5,19,31],⟨79,true,(106687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,33],⟨259,false,(697371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,34],⟨27,false,(697313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,34,36],⟨59,true,(53393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,37,5,19,35],⟨79,true,(106791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,37],⟨259,false,(348607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,38],⟨27,false,(697209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,38,40],⟨59,true,(1669/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,41,5,19,39],⟨79,true,(106819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,41],⟨259,false,(21787/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,42],⟨27,false,(697181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,42,44],⟨59,true,(13353/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,45,5,19,43],⟨79,true,(13353/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [21,2,45],⟨259,false,(87147/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [17,21,46],⟨27,false,(87147/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [5,7,2,46,48],⟨59,true,(53413/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,5,7⟩)) [17,49,5,19,47],⟨79,true,(53413/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [50,9,20],⟨69,true,(146413/500000)⟩⟩]

def recordsRootpmmpmpp : Array Endpoint := recordsThrough seedsRootpmmpmpp stepsRootpmmpmpp 30

theorem recordsRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : RecordsHold A recordsRootpmmpmpp := by
  have hsigns := signsRootpmmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpp_sound S hp) records_empty seedsRootpmmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpp stepsRootpmmpmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpp stepsRootpmmpmpp 30) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmpp.drop 24).take 6) (by decide +kernel)
  exact h1

def factorsRootpmmpmpp : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 28,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 14,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 15,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 17,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 16,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,2,4) true 11,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,3,6) false 12,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 13,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 3,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 5,[((-347/500),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) false 6,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 7,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,9) true 51,[((-146413/500000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (5,7,9) true 19,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 18,[((-279/1000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootpmmpmpp : List Polynomial := factorsRootpmmpmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : ∀ p ∈ polynomialsRootpmmpmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpp_sound S hp) (signsRootpmmpmpp_sound S hp) (recordsRootpmmpmpp_sound S hp)
  decide +kernel

def midRootpmmpmpp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmpmpp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((87097/500000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(432719/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)]

def cutsRootpmmpmpp : List Cut := [
   ⟨9,11,true,(105749/1000000)⟩,
   ⟨10,1,true,(347/500)⟩,
   ⟨13,12,true,(10571/100000)⟩,
   ⟨1,2,true,(40967/100000)⟩,
   ⟨1,10,true,(209123/250000)⟩,
   ⟨1,11,false,(287919/500000)⟩,
   ⟨0,3,true,(13337/31250)⟩,
   ⟨5,3,true,(131169/250000)⟩,
   ⟨11,5,true,(105749/1000000)⟩,
   ⟨14,4,true,(10571/100000)⟩,
   ⟨8,9,true,(317247/1000000)⟩,
   ⟨3,8,false,(672629/1000000)⟩,
   ⟨6,7,false,(19669/25000)⟩,
   ⟨15,4,true,(128809/1000000)⟩,
   ⟨12,4,true,(225913/1000000)⟩,
   ⟨12,5,false,(454067/1000000)⟩,
   ⟨17,8,true,(192117/1000000)⟩,
   ⟨2,6,false,(19661/25000)⟩,
   ⟨16,6,true,(7781/25000)⟩,
   ⟨4,4,false,(562503/1000000)⟩,
   ⟨18,6,true,(223183/500000)⟩,
   ⟨19,0,true,(347/500)⟩,
   ⟨20,2,true,(461749/1000000)⟩,
   ⟨5,3,true,(122447/200000)⟩,
   ⟨7,13,true,(83653/100000)⟩,
   ⟨12,5,false,(100467/250000)⟩,
   ⟨17,8,true,(214901/1000000)⟩]

theorem midRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : midRootpmmpmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpp) : boxRootpmmpmpp.Holds x := by
  have hb := midRootpmmpmpp_sound S hp
  have hf := factorsRootpmmpmpp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((87097/500000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(432719/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(65087/125000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpp.drop 0).take 27) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
