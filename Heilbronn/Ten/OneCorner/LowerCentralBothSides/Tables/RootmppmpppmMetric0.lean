module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmppp

/-! Exact signed and affine deductions for rootmppmpppm. -/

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

def pathRootmppmpppmMetric0 : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) true,Bracket.fact (0,5,9) true,Bracket.fact (1,3,7) false]

def inputRootmppmpppmMetric0 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(723949/1000000)),((37733/200000),(34613/50000)),((3556/15625),(857179/1000000)),((6571/20000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : inputRootmppmpppmMetric0.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))) (boxRootmppmppp_sound S (scope_sound (earlier := pathRootmppmppp) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  exact b₀

def traceRootmppmpppmMetric0 : List SignStep := [
   .box (0,6,9) true (4501615327/50000000000),
   .box (1,3,5) false (6593347799/100000000000),
   .box (1,4,5) false (-70853802893/1000000000000),
   .box (2,3,5) true (-8622956999/100000000000),
   .box (2,4,5) true (39123546893/1000000000000),
   .box (3,5,9) false (-1654243659/100000000000),
   .box (4,5,8) true (-34039741711/1000000000000),
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(1,2,8),[6],7,Bracket.fact (8,1,7) false⟩ true (167209533/250000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (292599481/500000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,2,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) true),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,7) true)]

def tableRootmppmpppmMetric0 : List SFact := conclusions (initial ++ pathRootmppmpppmMetric0) traceRootmppmpppmMetric0

theorem signsRootmppmpppmMetric0_checked :
    replaySigns inputRootmppmpppmMetric0 (initial ++ pathRootmppmpppmMetric0) traceRootmppmpppmMetric0 = some tableRootmppmpppmMetric0 := by decide +kernel

theorem signsRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : AllHold (SFact.Holds V) tableRootmppmpppmMetric0 :=
  S.stage_signs hp (inputRootmppmpppmMetric0_sound S hp) signsRootmppmpppmMetric0_checked

def seedsRootmppmpppmMetric0 : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(142141957/500000000)),
   (.cost (0,2,9) true [5,6],(347/500)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(5547794107/12500000000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,9) true .box,(292599481/500000000))]

def ancestorsRootmppmpppmMetric0 : Array Endpoint := #[
   ]

theorem seedsRootmppmpppmMetric0_checked :
    (seedsRootmppmpppmMetric0.all (fun (b,v) => b.check inputRootmppmpppmMetric0 tableRootmppmpppmMetric0 ancestorsRootmppmpppmMetric0 v)) = true := by decide +kernel

def stepsRootmppmpppmMetric0 : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [11,0,7,3,16],⟨26,true,(11677/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 4)) [0,13,6,4,2,10,14],⟨167,true,(127929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [10,17,4],⟨27,true,(11651/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [10,7,18],⟨127,true,(313929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [20,1,8,0,15],⟨17,true,(298557/1000000)⟩⟩]

def recordsRootmppmpppmMetric0 : Array Endpoint := recordsThrough seedsRootmppmpppmMetric0 stepsRootmppmpppmMetric0 5

theorem recordsRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : RecordsHold A recordsRootmppmpppmMetric0 := by
  have hsigns := signsRootmppmpppmMetric0_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpppmMetric0_sound S hp) records_empty seedsRootmppmpppmMetric0_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpppmMetric0 stepsRootmppmpppmMetric0 5) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpppmMetric0.drop 0).take 5) (by decide +kernel)
  exact h0

def factorsRootmppmpppmMetric0 : List PhysicalFactor := [
   ⟨.endpoint (2,5,9) false 9,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,6,9) false 11,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,5,6) true 12,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,3) true 5,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,7) false 8,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (0,2,7) true 19,[((-11651/31250),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 17,[((-11677/62500),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,7) false 21,[((-298557/1000000),[]),(1,[0,8])]⟩,
   ⟨.relation (.quad (1,2,7,9) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootmppmpppmMetric0 : List Polynomial := factorsRootmppmpppmMetric0.map PhysicalFactor.polynomial

theorem factorsRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : ∀ p ∈ polynomialsRootmppmpppmMetric0, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpppmMetric0_sound S hp) (signsRootmppmpppmMetric0_sound S hp) (recordsRootmppmpppmMetric0_sound S hp)
  decide +kernel

def midRootmppmpppmMetric0 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((40967/100000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(562503/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(723949/1000000)),((37733/200000),(34613/50000)),((3556/15625),(857179/1000000)),((6571/20000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootmppmpppmMetric0 : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(138901/250000)),((105749/1000000),(599997/1000000)),((134643/500000),(43523/62500)),((53111/250000),(680781/1000000)),((94307/250000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootmppmpppmMetric0 : List Cut := [
   ⟨3,2,true,(306047/500000)⟩,
   ⟨6,7,true,(53111/250000)⟩,
   ⟨5,9,true,(211971/500000)⟩,
   ⟨7,8,true,(339361/1000000)⟩,
   ⟨1,6,false,(43523/62500)⟩,
   ⟨2,7,false,(680781/1000000)⟩,
   ⟨4,9,false,(19669/25000)⟩,
   ⟨0,4,false,(138901/250000)⟩,
   ⟨8,8,true,(94307/250000)⟩]

theorem midRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : midRootmppmpppmMetric0.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpppmMetric0))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpppmMetric0_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpppmMetric0) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpppmMetric0_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpppmMetric0) : boxRootmppmpppmMetric0.Holds x := by
  have hb := midRootmppmpppmMetric0_sound S hp
  have hf := factorsRootmppmpppmMetric0_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((409631/1000000),(10993/12500)),((10571/100000),(138901/250000)),((105749/1000000),(599997/1000000)),((134643/500000),(43523/62500)),((53111/250000),(680781/1000000)),((94307/250000),(857179/1000000)),((211971/500000),(19669/25000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpppmMetric0.drop 0).take 9) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
