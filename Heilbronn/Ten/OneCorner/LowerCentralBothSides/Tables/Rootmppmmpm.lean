module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmmpm. -/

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

def pathRootmppmmpm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false]

def inputRootmppmmpm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : inputRootmppmmpm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmmpm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,9) true)]

def tableRootmppmmpm : List SFact := conclusions (initial ++ pathRootmppmmpm) traceRootmppmmpm

theorem signsRootmppmmpm_checked :
    replaySigns inputRootmppmmpm (initial ++ pathRootmppmmpm) traceRootmppmmpm = some tableRootmppmmpm := by decide +kernel

theorem signsRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : AllHold (SFact.Holds V) tableRootmppmmpm :=
  S.stage_signs hp (inputRootmppmmpm_sound S hp) signsRootmppmmpm_checked

def seedsRootmppmmpm : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,5,9) false [6],(279/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000))]

def ancestorsRootmppmmpm : Array Endpoint := #[
   ]

theorem seedsRootmppmmpm_checked :
    (seedsRootmppmmpm.all (fun (b,v) => b.check inputRootmppmmpm tableRootmppmmpm ancestorsRootmppmmpm v)) = true := by decide +kernel

def stepsRootmppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.anchorQuad true)) [7],⟨234,false,(153/500)⟩⟩]

def recordsRootmppmmpm : Array Endpoint := recordsThrough seedsRootmppmmpm stepsRootmppmmpm 1

theorem recordsRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : RecordsHold A recordsRootmppmmpm := by
  have hsigns := signsRootmppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmpm_sound S hp) records_empty seedsRootmppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmpm stepsRootmppmmpm 1) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmmpm.drop 0).take 1) (by decide +kernel)
  exact h0

def factorsRootmppmmpm : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 17,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 11,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,7) false 12,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,9) false 13,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,6,9) false 14,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (4,6,7) false 15,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,4) true 7,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,3,7) true 8,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,6) false 9,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,8) true 10,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,7) true 4,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 1,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) false 6,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 16,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩]

def polynomialsRootmppmmpm : List Polynomial := factorsRootmppmmpm.map PhysicalFactor.polynomial

theorem factorsRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : ∀ p ∈ polynomialsRootmppmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmpm_sound S hp) (signsRootmppmmpm_sound S hp) (recordsRootmppmmpm_sound S hp)
  decide +kernel

def midRootmppmmpm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmmpm : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(33283/62500)),((153897/1000000),(304617/500000)),((317131/1000000),(723949/1000000)),((87097/500000),(330747/500000)),((103657/500000),(741487/1000000)),((505413/1000000),(432719/500000)),((690737/1000000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmppmmpm : List Cut := [
   ⟨11,11,true,(105749/1000000)⟩,
   ⟨13,12,true,(10571/100000)⟩,
   ⟨0,3,true,(380947/1000000)⟩,
   ⟨6,3,true,(131169/250000)⟩,
   ⟨12,5,true,(105749/1000000)⟩,
   ⟨14,4,true,(10571/100000)⟩,
   ⟨15,6,true,(317131/1000000)⟩,
   ⟨8,7,false,(778403/1000000)⟩,
   ⟨10,9,true,(317247/1000000)⟩,
   ⟨4,6,false,(723949/1000000)⟩,
   ⟨9,7,false,(707149/1000000)⟩,
   ⟨5,8,false,(741487/1000000)⟩,
   ⟨7,9,true,(503961/1000000)⟩,
   ⟨16,5,true,(153897/1000000)⟩,
   ⟨3,4,false,(54523/100000)⟩,
   ⟨2,4,false,(33283/62500)⟩,
   ⟨18,1,true,(131169/250000)⟩,
   ⟨19,0,true,(131169/250000)⟩,
   ⟨1,10,true,(687521/1000000)⟩,
   ⟨6,3,true,(526003/1000000)⟩,
   ⟨8,7,false,(330747/500000)⟩,
   ⟨17,8,true,(103657/500000)⟩,
   ⟨7,9,true,(126117/250000)⟩,
   ⟨18,1,true,(526003/1000000)⟩,
   ⟨19,0,true,(526003/1000000)⟩,
   ⟨1,10,true,(688689/1000000)⟩,
   ⟨6,3,true,(105379/200000)⟩,
   ⟨7,9,true,(504811/1000000)⟩,
   ⟨18,1,true,(105379/200000)⟩,
   ⟨19,0,true,(105379/200000)⟩,
   ⟨1,10,true,(344737/500000)⟩,
   ⟨6,3,true,(131873/250000)⟩,
   ⟨7,9,true,(252521/500000)⟩,
   ⟨18,1,true,(131873/250000)⟩,
   ⟨19,0,true,(131873/250000)⟩,
   ⟨1,10,true,(689999/1000000)⟩,
   ⟨6,3,true,(52789/100000)⟩,
   ⟨7,9,true,(126299/250000)⟩,
   ⟨18,1,true,(52789/100000)⟩,
   ⟨19,0,true,(52789/100000)⟩,
   ⟨1,10,true,(690349/1000000)⟩,
   ⟨6,3,true,(105631/200000)⟩,
   ⟨7,9,true,(505299/1000000)⟩,
   ⟨18,1,true,(105631/200000)⟩,
   ⟨19,0,true,(105631/200000)⟩,
   ⟨1,10,true,(345291/500000)⟩,
   ⟨6,3,true,(528331/1000000)⟩,
   ⟨7,9,true,(63171/125000)⟩,
   ⟨18,1,true,(528331/1000000)⟩,
   ⟨19,0,true,(528331/1000000)⟩,
   ⟨1,10,true,(690737/1000000)⟩,
   ⟨6,3,true,(8257/15625)⟩,
   ⟨7,9,true,(505413/1000000)⟩,
   ⟨18,1,true,(8257/15625)⟩,
   ⟨19,0,true,(8257/15625)⟩]

theorem midRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : midRootmppmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpm) : boxRootmppmmpm.Holds x := by
  have hb := midRootmppmmpm_sound S hp
  have hf := factorsRootmppmmpm_sound S hp
  have b0 : Box.Holds [((105379/200000),(10997/12500)),((105379/200000),(879439/1000000)),((93/250),(879759/1000000)),((131873/250000),(10993/12500)),((10571/100000),(33283/62500)),((153897/1000000),(304617/500000)),((317131/1000000),(723949/1000000)),((87097/500000),(330747/500000)),((103657/500000),(741487/1000000)),((504811/1000000),(432719/500000)),((344737/500000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((93/250),(879759/1000000)),((8257/15625),(10993/12500)),((10571/100000),(33283/62500)),((153897/1000000),(304617/500000)),((317131/1000000),(723949/1000000)),((87097/500000),(330747/500000)),((103657/500000),(741487/1000000)),((505413/1000000),(432719/500000)),((690737/1000000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmmpm.drop 32).take 23) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
