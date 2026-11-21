module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpppppp. -/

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

def pathRootpppppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) true,Bracket.fact (3,5,7) true]

def inputRootpppppp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : inputRootpppppp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpppppp : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 4 9 true ⟨(3,7,8),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,5,7⟩ (Bracket.fact (3,1,7) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨9,0,6,7,8⟩ (Bracket.fact (9,6,8) true),
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩]

def tableRootpppppp : List SFact := conclusions (initial ++ pathRootpppppp) traceRootpppppp

theorem signsRootpppppp_checked :
    replaySigns inputRootpppppp (initial ++ pathRootpppppp) traceRootpppppp = some tableRootpppppp := by decide +kernel

theorem signsRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : AllHold (SFact.Holds V) tableRootpppppp :=
  S.stage_signs hp (inputRootpppppp_sound S hp) signsRootpppppp_checked

def seedsRootpppppp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.floor (1,3,4) true,(103/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (2,3,5) true [6,7],(347/500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,8,9) true [6,7],(347/500)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,8,9) true .box,(88440/89401)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (2,3,5) true .box,(20257/25000)),
   (.cap (2,3,8) false .box,(37240871/74750000)),
   (.cap (2,3,9) true .box,(217171/250000)),
   (.cap (2,4,9) true .box,(237203/299000))]

def ancestorsRootpppppp : Array Endpoint := #[
   ]

theorem seedsRootpppppp_checked :
    (seedsRootpppppp.all (fun (b,v) => b.check inputRootpppppp tableRootpppppp ancestorsRootpppppp v)) = true := by decide +kernel

def stepsRootpppppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [34,14,18],⟨369,false,(170671/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [7,3,10,0,27],⟨129,true,(100879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [16,9,20,7,31],⟨138,true,(118027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [17,11,21,37,35],⟨139,true,(46591/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,8,9))) [19,28,29],⟨29,false,(715251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,8,9))) [33,34,19],⟨389,false,(67289/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [7,3,39,0,27],⟨129,true,(12617/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,9⟩)) [17,1,39,4,30],⟨39,true,(75547/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,8,9⟩)) [16,21,17,20,41],⟨234,true,(108771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [17,11,21,42,35],⟨139,true,(93189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 9)) [4,12,17,2,43,8,40],⟨135,true,(147521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,9⟩)) [17,46,13,45,30],⟨359,true,(93117/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,9⟩)) [44,47,13,21,34],⟨345,true,(97617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,7,9⟩)) [15,47,17,23,32],⟨379,true,(25257/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [17,26,18,49,36],⟨279,true,(6769/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [16,48,13,20,31],⟨358,true,(117229/1000000)⟩⟩]

def recordsRootpppppp : Array Endpoint := recordsThrough seedsRootpppppp stepsRootpppppp 16

theorem recordsRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : RecordsHold A recordsRootpppppp := by
  have hsigns := signsRootpppppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppppp_sound S hp) records_empty seedsRootpppppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppppp stepsRootpppppp 16) :=
    S.run_area hsigns hbase (ss := (stepsRootpppppp.drop 0).take 16) (by decide +kernel)
  exact h0

def factorsRootpppppp : List PhysicalFactor := [
   ⟨.endpoint (2,3,5) true 13,[((-347/500),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,7,9) true 50,[((-6769/62500),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,8,9) true 19,[((-347/500),[]),(1,[1,11]),((-1),[1,13]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (3,4,8) true 20,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 25,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,7) true 23,[((-93/1000),[]),((-1),[2,4]),(1,[2,8]),(1,[4,9]),(1,[5]),((-1),[5,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,5,8) true 51,[((-117229/1000000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 22,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 24,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 7,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 8,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 38,[((-118027/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,4,9) true 11,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (6,7,9) true 26,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpppppp : List Polynomial := factorsRootpppppp.map PhysicalFactor.polynomial

theorem factorsRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : ∀ p ∈ polynomialsRootpppppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppppp_sound S hp) (signsRootpppppp_sound S hp) (recordsRootpppppp_sound S hp)
  decide +kernel

def midRootpppppp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpppppp : Box := [((522713/1000000),(873739/1000000)),((416203/1000000),(322587/500000)),((18911/40000),(879759/1000000)),((93/250),(842277/1000000)),((106439/1000000),(54037/125000)),((144147/1000000),(117089/200000)),((11593/50000),(2057/2500)),((87097/500000),(717317/1000000)),((11539/50000),(2057/2500)),((114639/500000),(717317/1000000)),((228747/250000),1),((354929/1000000),(157181/250000)),((10571/100000),(240923/1000000)),((854381/1000000),1)]

def cutsRootpppppp : List Cut := [
   ⟨13,11,true,(105749/1000000)⟩,
   ⟨15,12,true,(10571/100000)⟩,
   ⟨2,1,false,(322587/500000)⟩,
   ⟨2,10,true,(228747/250000)⟩,
   ⟨2,11,true,(354929/1000000)⟩,
   ⟨2,12,false,(240923/1000000)⟩,
   ⟨2,13,true,(854381/1000000)⟩,
   ⟨9,2,true,(433439/1000000)⟩,
   ⟨3,3,false,(842277/1000000)⟩,
   ⟨11,2,true,(435159/1000000)⟩,
   ⟨12,0,false,(873739/1000000)⟩,
   ⟨14,5,true,(144147/1000000)⟩,
   ⟨6,2,true,(18911/40000)⟩,
   ⟨16,4,true,(106439/1000000)⟩,
   ⟨10,4,false,(54037/125000)⟩,
   ⟨10,5,false,(117089/200000)⟩,
   ⟨8,6,false,(2057/2500)⟩,
   ⟨4,8,false,(2057/2500)⟩,
   ⟨1,8,true,(225491/1000000)⟩,
   ⟨7,7,false,(717317/1000000)⟩,
   ⟨17,8,true,(11539/50000)⟩,
   ⟨5,9,false,(717317/1000000)⟩]

theorem midRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : midRootpppppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppppp) : boxRootpppppp.Holds x := by
  have hb := midRootpppppp_sound S hp
  have hf := factorsRootpppppp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(873739/1000000)),((416203/1000000),(322587/500000)),((18911/40000),(879759/1000000)),((93/250),(842277/1000000)),((106439/1000000),(54037/125000)),((144147/1000000),(117089/200000)),((11593/50000),(2057/2500)),((87097/500000),(717317/1000000)),((11539/50000),(2057/2500)),((114639/500000),(717317/1000000)),((228747/250000),1),((354929/1000000),(157181/250000)),((10571/100000),(240923/1000000)),((854381/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppppp.drop 0).take 22) (by decide +kernel)
  exact b0

theorem terminalRootpppppp_checked : emptyBox polynomialsRootpppppp[0]! boxRootpppppp = true := by decide +kernel

theorem caseRootpppppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppppp) : False :=
  by
  apply emptyBox_sound terminalRootpppppp_checked (boxRootpppppp_sound S hp)
  apply factorsRootpppppp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpppppp) (n := 0) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
