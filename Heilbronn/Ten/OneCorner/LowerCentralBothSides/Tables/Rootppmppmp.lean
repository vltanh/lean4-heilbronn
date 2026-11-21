module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppm

/-! Exact signed and affine deductions for rootppmppmp. -/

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

def pathRootppmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) false,Bracket.fact (4,5,7) true]

def inputRootppmppmp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((150451/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((273539/1000000),(857179/1000000)),((12133/25000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : inputRootppmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmp) (by decide +kernel) hp))) (boxRootppmppm_sound S (scope_sound (earlier := pathRootppmppm) (later := pathRootppmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmppmp : List SignStep := [
   .box (1,4,5) false (-13433603567/1000000000000),
   .box (3,5,9) false (22539958821/1000000000000),
   .box (4,5,8) true (16162033429/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (151134733553/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRootppmppmp : List SFact := conclusions (initial ++ pathRootppmppmp) traceRootppmppmp

theorem signsRootppmppmp_checked :
    replaySigns inputRootppmppmp (initial ++ pathRootppmppmp) traceRootppmppmp = some tableRootppmppmp := by decide +kernel

theorem signsRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : AllHold (SFact.Holds V) tableRootppmppmp :=
  S.stage_signs hp (inputRootppmppmp_sound S hp) signsRootppmppmp_checked

def seedsRootppmppmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,4) true [7],(279/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cap (0,2,4) true .box,(874923/1000000)),
   (.cap (1,3,4) true .box,(151134733553/250000000000))]

def ancestorsRootppmppmp : Array Endpoint := #[
   ]

theorem seedsRootppmppmp_checked :
    (seedsRootppmppmp.all (fun (b,v) => b.check inputRootppmppmp tableRootppmppmp ancestorsRootppmppmp v)) = true := by decide +kernel

def stepsRootppmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [9,1,3],⟨245,false,(688923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,2,10],⟨37,true,(124177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,12,4],⟨34,true,(310177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [6],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,13,10],⟨37,true,(128973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,15,4],⟨34,true,(314973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,16,10],⟨37,true,(129711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,17,4],⟨34,true,(315711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,18,10],⟨37,true,(4057/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,19,4],⟨34,true,(19739/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,20,10],⟨37,true,(129841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,21,4],⟨34,true,(315841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,22,10],⟨37,true,(32461/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [8,23,4],⟨34,true,(78961/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [8,0,7,24,10],⟨37,true,(25969/200000)⟩⟩]

def recordsRootppmppmp : Array Endpoint := recordsThrough seedsRootppmppmp stepsRootppmppmp 15

theorem recordsRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : RecordsHold A recordsRootppmppmp := by
  have hsigns := signsRootppmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppmp_sound S hp) records_empty seedsRootppmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmppmp stepsRootppmppmp 15) :=
    S.run_area hsigns hbase (ss := (stepsRootppmppmp.drop 0).take 15) (by decide +kernel)
  exact h0

def factorsRootppmppmp : List PhysicalFactor := [
   ⟨.endpoint (1,3,7) true 7,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,4,7) false 4,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,5,6) true 5,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩]

def polynomialsRootppmppmp : List Polynomial := factorsRootppmppmp.map PhysicalFactor.polynomial

theorem factorsRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : ∀ p ∈ polynomialsRootppmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppmp_sound S hp) (signsRootppmppmp_sound S hp) (recordsRootppmppmp_sound S hp)
  decide +kernel

def midRootppmppmp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((150451/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((273539/1000000),(857179/1000000)),((12133/25000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

def boxRootppmppmp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

def cutsRootppmppmp : List Cut := [
   ⟨0,9,true,(487309/1000000)⟩,
   ⟨2,4,true,(155543/1000000)⟩,
   ⟨1,8,true,(68713/250000)⟩]

theorem midRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : midRootppmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmp) : boxRootppmppmp.Holds x := by
  have hb := midRootppmppmp_sound S hp
  have hf := factorsRootppmppmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((155543/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((68713/250000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppmp.drop 0).take 3) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
