module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootppmmppm. -/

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

def pathRootppmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) true,Bracket.fact (6,7,9) true,Bracket.fact (6,7,8) false]

def inputRootppmmppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : inputRootppmmppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmmppm : List SignStep := [
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨8,2,5,6,7⟩ (Bracket.fact (8,5,7) false)]

def tableRootppmmppm : List SFact := conclusions (initial ++ pathRootppmmppm) traceRootppmmppm

theorem signsRootppmmppm_checked :
    replaySigns inputRootppmmppm (initial ++ pathRootppmmppm) traceRootppmmppm = some tableRootppmmppm := by decide +kernel

theorem signsRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : AllHold (SFact.Holds V) tableRootppmmppm :=
  S.stage_signs hp (inputRootppmmppm_sound S hp) signsRootppmmppm_checked

def seedsRootppmmppm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,5,8) true [6],(279/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,3,5) false .box,(237203/299000)),
   (.cap (3,5,9) false .box,(71824/89401))]

def ancestorsRootppmmppm : Array Endpoint := #[
   ]

theorem seedsRootppmmppm_checked :
    (seedsRootppmmppm.all (fun (b,v) => b.check inputRootppmmppm tableRootppmmppm ancestorsRootppmmppm v)) = true := by decide +kernel

def stepsRootppmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [21,13,8],⟨127,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [23,16,18],⟨369,false,(38587/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [5,10,7,8,24],⟨136,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,3,6,2,20],⟨235,true,(9621/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [27,26,16,5,22],⟨236,true,(1173/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [14,19,15,17,25],⟨279,true,(29637/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 6 9)) [28,12,15,8,14,10,24],⟨369,true,(23043/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [14,16,27,30,23],⟨236,true,(47067/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 6 9)) [31,12,15,8,14,10,24],⟨369,true,(115253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [14,16,27,32,23],⟨236,true,(94139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 6 9)) [33,12,15,8,14,10,25],⟨127,true,(132729/1000000)⟩⟩]

def recordsRootppmmppm : Array Endpoint := recordsThrough seedsRootppmmppm stepsRootppmmppm 11

theorem recordsRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : RecordsHold A recordsRootppmmppm := by
  have hsigns := signsRootppmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmppm_sound S hp) records_empty seedsRootppmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmppm stepsRootppmmppm 11) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmppm.drop 0).take 11) (by decide +kernel)
  exact h0

def factorsRootppmmppm : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 14,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) true 29,[((-29637/250000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 15,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (1,2,3) true 5,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,7) false 8,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,5,8) true 9,[((-279/1000),[]),((-1),[0,4]),(1,[0,10]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,6,8) true 11,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (6,7,9) true 19,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootppmmppm : List Polynomial := factorsRootppmmppm.map PhysicalFactor.polynomial

theorem factorsRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : ∀ p ∈ polynomialsRootppmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmppm_sound S hp) (signsRootppmmppm_sound S hp) (recordsRootppmmppm_sound S hp)
  decide +kernel

def midRootppmmppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootppmmppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((433439/1000000),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(574223/1000000)),((50403/200000),(86563/100000)),((87097/500000),(1447/2000)),((259381/1000000),(54073/62500)),((114639/500000),(19669/25000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(290939/1000000)),((32071/40000),1)]

def cutsRootppmmppm : List Cut := [
   ⟨7,11,true,(105749/1000000)⟩,
   ⟨9,12,true,(10571/100000)⟩,
   ⟨0,12,false,(290939/1000000)⟩,
   ⟨3,2,true,(433439/1000000)⟩,
   ⟨8,5,true,(105749/1000000)⟩,
   ⟨10,4,true,(10571/100000)⟩,
   ⟨1,8,true,(19213/100000)⟩,
   ⟨4,9,false,(19669/25000)⟩,
   ⟨6,7,false,(145711/200000)⟩,
   ⟨11,8,true,(250901/1000000)⟩,
   ⟨5,5,false,(574223/1000000)⟩,
   ⟨2,6,true,(250057/1000000)⟩,
   ⟨1,8,true,(259381/1000000)⟩,
   ⟨6,7,false,(723987/1000000)⟩,
   ⟨2,6,true,(125913/500000)⟩,
   ⟨6,7,false,(723543/1000000)⟩,
   ⟨2,6,true,(125999/500000)⟩,
   ⟨6,7,false,(1447/2000)⟩,
   ⟨2,6,true,(50403/200000)⟩]

theorem midRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : midRootppmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmppm) : boxRootppmmppm.Holds x := by
  have hb := midRootppmmppm_sound S hp
  have hf := factorsRootppmmppm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((433439/1000000),(879759/1000000)),((93/250),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(574223/1000000)),((50403/200000),(86563/100000)),((87097/500000),(1447/2000)),((259381/1000000),(54073/62500)),((114639/500000),(19669/25000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(290939/1000000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmppm.drop 0).take 19) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
