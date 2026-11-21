module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootppmppm. -/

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

def pathRootppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) false]

def inputRootppmppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : inputRootppmppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmppm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (157/250) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRootppmppm : List SFact := conclusions (initial ++ pathRootppmppm) traceRootppmppm

theorem signsRootppmppm_checked :
    replaySigns inputRootppmppm (initial ++ pathRootppmppm) traceRootppmppm = some tableRootppmppm := by decide +kernel

theorem signsRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : AllHold (SFact.Holds V) tableRootppmppm :=
  S.stage_signs hp (inputRootppmppm_sound S hp) signsRootppmppm_checked

def seedsRootppmppm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000))]

def ancestorsRootppmppm : Array Endpoint := #[
   ]

theorem seedsRootppmppm_checked :
    (seedsRootppmppm.all (fun (b,v) => b.check inputRootppmppm tableRootppmppm ancestorsRootppmppm v)) = true := by decide +kernel

def stepsRootppmppm : List AreaStep := [
   ]

def recordsRootppmppm : Array Endpoint := recordsThrough seedsRootppmppm stepsRootppmppm 0

theorem recordsRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : RecordsHold A recordsRootppmppm := by
  have hsigns := signsRootppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppm_sound S hp) records_empty seedsRootppmppm_checked
  exact hbase

def factorsRootppmppm : List PhysicalFactor := [
   ⟨.endpoint (1,3,7) true 11,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 9,[((-279/1000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 10,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 12,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,7) true 4,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 3,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,4,7) false 6,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 8,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) true 7,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,3,4) [5,6,7] false) true,[((-2/91),[]),(1,[1,2]),((-1),[2,3])]⟩]

def polynomialsRootppmppm : List Polynomial := factorsRootppmppm.map PhysicalFactor.polynomial

theorem factorsRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : ∀ p ∈ polynomialsRootppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppm_sound S hp) (signsRootppmppm_sound S hp) (recordsRootppmppm_sound S hp)
  decide +kernel

def midRootppmppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootppmppm : Box := [((522713/1000000),(874923/1000000)),((416203/1000000),(874923/1000000)),((93/250),(874923/1000000)),((93/250),(212451/250000)),((150451/1000000),(621837/1000000)),((106291/1000000),(595923/1000000)),((11593/50000),(86563/100000)),((63777/200000),(781923/1000000)),((273539/1000000),(54073/62500)),((12133/25000),(432719/500000)),((171363/250000),1),((106291/1000000),(157181/250000)),((106291/1000000),(65087/125000)),((32071/40000),1)]

def cutsRootppmppm : List Cut := [
   ⟨5,11,true,(105749/1000000)⟩,
   ⟨9,12,true,(10571/100000)⟩,
   ⟨6,5,true,(105749/1000000)⟩,
   ⟨10,4,true,(10571/100000)⟩,
   ⟨7,7,true,(317247/1000000)⟩,
   ⟨4,9,true,(317247/1000000)⟩,
   ⟨0,9,true,(12133/25000)⟩,
   ⟨12,4,true,(67967/500000)⟩,
   ⟨8,8,true,(273539/1000000)⟩,
   ⟨1,5,false,(15019/25000)⟩,
   ⟨2,7,false,(19669/25000)⟩,
   ⟨11,4,true,(35221/250000)⟩,
   ⟨15,3,false,(427229/500000)⟩,
   ⟨3,0,false,(875793/1000000)⟩,
   ⟨12,4,true,(14937/100000)⟩,
   ⟨1,5,false,(29963/50000)⟩,
   ⟨2,7,false,(786227/1000000)⟩,
   ⟨14,2,false,(875793/1000000)⟩,
   ⟨13,1,false,(875793/1000000)⟩,
   ⟨15,3,false,(850699/1000000)⟩,
   ⟨5,11,true,(106189/1000000)⟩,
   ⟨9,12,true,(106189/1000000)⟩,
   ⟨3,0,false,(437543/500000)⟩,
   ⟨6,5,true,(106189/1000000)⟩,
   ⟨7,7,true,(39821/125000)⟩,
   ⟨12,4,true,(149601/1000000)⟩,
   ⟨1,5,false,(298263/500000)⟩,
   ⟨2,7,false,(782699/1000000)⟩,
   ⟨14,2,false,(437543/500000)⟩,
   ⟨13,1,false,(437543/500000)⟩,
   ⟨15,3,false,(849971/1000000)⟩,
   ⟨5,11,true,(4251/40000)⟩,
   ⟨9,12,true,(4251/40000)⟩,
   ⟨3,0,false,(874949/1000000)⟩,
   ⟨6,5,true,(4251/40000)⟩,
   ⟨7,7,true,(12753/40000)⟩,
   ⟨12,4,true,(150301/1000000)⟩,
   ⟨1,5,false,(119207/200000)⟩,
   ⟨2,7,false,(195517/250000)⟩,
   ⟨14,2,false,(874949/1000000)⟩,
   ⟨13,1,false,(874949/1000000)⟩,
   ⟨15,3,false,(84983/100000)⟩,
   ⟨5,11,true,(106291/1000000)⟩,
   ⟨9,12,true,(106291/1000000)⟩,
   ⟨3,0,false,(874923/1000000)⟩,
   ⟨6,5,true,(106291/1000000)⟩,
   ⟨7,7,true,(2551/8000)⟩,
   ⟨12,4,true,(150427/1000000)⟩,
   ⟨1,5,false,(29797/50000)⟩,
   ⟨2,7,false,(390973/500000)⟩,
   ⟨14,2,false,(874923/1000000)⟩,
   ⟨13,1,false,(874923/1000000)⟩,
   ⟨15,3,false,(212451/250000)⟩,
   ⟨7,7,true,(63777/200000)⟩,
   ⟨12,4,true,(150451/1000000)⟩,
   ⟨1,5,false,(595923/1000000)⟩,
   ⟨2,7,false,(781923/1000000)⟩]

theorem midRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : midRootppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppm) : boxRootppmppm.Holds x := by
  have hb := midRootppmppm_sound S hp
  have hf := factorsRootppmppm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(437543/500000)),((416203/1000000),(437543/500000)),((93/250),(437543/500000)),((93/250),(849971/1000000)),((149601/1000000),(621837/1000000)),((106189/1000000),(298263/500000)),((11593/50000),(86563/100000)),((39821/125000),(782699/1000000)),((273539/1000000),(54073/62500)),((12133/25000),(432719/500000)),((171363/250000),1),((4251/40000),(157181/250000)),((106189/1000000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((522713/1000000),(874923/1000000)),((416203/1000000),(874923/1000000)),((93/250),(874923/1000000)),((93/250),(212451/250000)),((150451/1000000),(621837/1000000)),((106291/1000000),(595923/1000000)),((11593/50000),(86563/100000)),((63777/200000),(781923/1000000)),((273539/1000000),(54073/62500)),((12133/25000),(432719/500000)),((171363/250000),1),((106291/1000000),(157181/250000)),((106291/1000000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmppm.drop 32).take 25) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
