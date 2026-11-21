module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmm

/-! Exact signed and affine deductions for rootppmmmmmp. -/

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

def pathRootppmmmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true]

def inputRootppmmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((39313/100000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : inputRootppmmmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmp) (by decide +kernel) hp))) (boxRootppmmmmm_sound S (scope_sound (earlier := pathRootppmmmmm) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmp : List SignStep := [
   .box (0,6,9) true (7988672699/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true)]

def tableRootppmmmmmp : List SFact := conclusions (initial ++ pathRootppmmmmmp) traceRootppmmmmmp

theorem signsRootppmmmmmp_checked :
    replaySigns inputRootppmmmmmp (initial ++ pathRootppmmmmmp) traceRootppmmmmmp = some tableRootppmmmmmp := by decide +kernel

theorem signsRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : AllHold (SFact.Holds V) tableRootppmmmmmp :=
  S.stage_signs hp (inputRootppmmmmmp_sound S hp) signsRootppmmmmmp_checked

def seedsRootppmmmmmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,2,7) true,(28367841103/250000000000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 1,(60101/500000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000))]

def ancestorsRootppmmmmmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 137]

theorem seedsRootppmmmmmp_checked :
    (seedsRootppmmmmmp.all (fun (b,v) => b.check inputRootppmmmmmp tableRootppmmmmmp ancestorsRootppmmmmmp v)) = true := by decide +kernel

theorem ancestorsRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : RecordsHold A ancestorsRootppmmmmmp := by
  intro i hi
  have h : i < 2 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmp) (by decide +kernel) hp)) 137

def stepsRootppmmmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [10,7,4],⟨17,false,(284107/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [1,6,9,0,2,5,11],⟨79,true,(110967/1000000)⟩⟩]

def recordsRootppmmmmmp : Array Endpoint := recordsThrough seedsRootppmmmmmp stepsRootppmmmmmp 2

theorem recordsRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : RecordsHold A recordsRootppmmmmmp := by
  have hsigns := signsRootppmmmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmp_sound S hp) (ancestorsRootppmmmmmp_sound S hp) seedsRootppmmmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmp stepsRootppmmmmmp 2) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmp.drop 0).take 2) (by decide +kernel)
  exact h0

def factorsRootppmmmmmp : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) true 9,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 8,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,3,6) true 3,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩]

def polynomialsRootppmmmmmp : List Polynomial := factorsRootppmmmmmp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : ∀ p ∈ polynomialsRootppmmmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmp_sound S hp) (signsRootppmmmmmp_sound S hp) (recordsRootppmmmmmp_sound S hp)
  decide +kernel

def midRootppmmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((39313/100000),(171459/200000)),((37733/200000),(430813/500000)),((227517/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmmmmmp : List Cut := [
   ⟨1,6,true,(415543/1000000)⟩,
   ⟨0,8,true,(235303/1000000)⟩,
   ⟨2,7,true,(247581/1000000)⟩]

theorem midRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : midRootppmmmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmp) : boxRootppmmmmmp.Holds x := by
  have hb := midRootppmmmmmp_sound S hp
  have hf := factorsRootppmmmmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmp.drop 0).take 3) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
