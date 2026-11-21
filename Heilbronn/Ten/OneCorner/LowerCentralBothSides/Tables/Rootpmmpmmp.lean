module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmmpmmp. -/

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

def pathRootpmmpmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true]

def inputRootpmmpmmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : inputRootpmmpmmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmmpmmp : List SignStep := [
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,5,9),[],3,Bracket.fact (5,9,3) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨9,1,2,6,7⟩ (Bracket.fact (9,6,7) false)]

def tableRootpmmpmmp : List SFact := conclusions (initial ++ pathRootpmmpmmp) traceRootpmmpmmp

theorem signsRootpmmpmmp_checked :
    replaySigns inputRootpmmpmmp (initial ++ pathRootpmmpmmp) traceRootpmmpmmp = some tableRootpmmpmmp := by decide +kernel

theorem signsRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : AllHold (SFact.Holds V) tableRootpmmpmmp :=
  S.stage_signs hp (inputRootpmmpmmp_sound S hp) signsRootpmmpmmp_checked

def seedsRootpmmpmmp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(103/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(103/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,3,5) false .box,(237203/299000))]

def ancestorsRootpmmpmmp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmmp_checked :
    (seedsRootpmmpmmp.all (fun (b,v) => b.check inputRootpmmpmmp tableRootpmmpmmp ancestorsRootpmmpmmp v)) = true := by decide +kernel

def stepsRootpmmpmmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [8,14,10,11,24],⟨139,true,(103989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [8,3,9,2,23],⟨235,true,(112463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [18,26,22,8,19,13,25],⟨279,true,(104449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [8,20,17,16,11,28,24],⟨379,true,(757/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [8,22,27,16,9,29,25],⟨279,true,(105633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [27,3,6],⟨23,true,(298463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [8,3,9,31,23],⟨235,true,(14339/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [8,20,17,16,11,30,24],⟨379,true,(94761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [8,22,32,16,9,33,25],⟨279,true,(13239/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [32,3,6],⟨23,true,(37589/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [8,3,9,35,23],⟨235,true,(28743/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [8,20,17,16,11,34,24],⟨379,true,(94793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [8,22,36,16,9,37,25],⟨279,true,(105947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [36,3,6],⟨23,true,(75243/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [8,3,9,39,23],⟨235,true,(57501/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [8,20,17,16,11,38,24],⟨379,true,(94797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [8,22,40,16,9,41,25],⟨279,true,(105951/1000000)⟩⟩]

def recordsRootpmmpmmp : Array Endpoint := recordsThrough seedsRootpmmpmmp stepsRootpmmpmmp 17

theorem recordsRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : RecordsHold A recordsRootpmmpmmp := by
  have hsigns := signsRootpmmpmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmp_sound S hp) records_empty seedsRootpmmpmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmp stepsRootpmmpmmp 17) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmp.drop 0).take 17) (by decide +kernel)
  exact h0

def factorsRootpmmpmmp : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 42,[((-105951/1000000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (1,2,3) true 8,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,6) false 12,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,7,8) true 15,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,7) true 4,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 5,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) false 6,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 1,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 0,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 7,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) false 22,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 21,[((-93/1000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpmmpmmp : List Polynomial := factorsRootpmmpmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : ∀ p ∈ polynomialsRootpmmpmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmp_sound S hp) (signsRootpmmpmmp_sound S hp) (recordsRootpmmpmmp_sound S hp)
  decide +kernel

def midRootpmmpmmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmmpmmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(86563/100000)),((87097/500000),(19669/25000)),((174723/1000000),(580837/1000000)),((317247/1000000),(742899/1000000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootpmmpmmp : List Cut := [
   ⟨5,11,true,(105749/1000000)⟩,
   ⟨8,12,true,(10571/100000)⟩,
   ⟨1,2,true,(433439/1000000)⟩,
   ⟨6,5,true,(105749/1000000)⟩,
   ⟨9,4,true,(10571/100000)⟩,
   ⟨4,9,true,(317247/1000000)⟩,
   ⟨0,8,false,(329839/500000)⟩,
   ⟨2,7,false,(19669/25000)⟩,
   ⟨10,4,true,(128809/1000000)⟩,
   ⟨7,4,true,(225913/1000000)⟩,
   ⟨7,5,false,(454067/1000000)⟩,
   ⟨11,8,false,(580837/1000000)⟩,
   ⟨3,9,false,(742899/1000000)⟩,
   ⟨12,6,true,(23837/100000)⟩,
   ⟨13,2,true,(461749/1000000)⟩,
   ⟨14,6,true,(244699/1000000)⟩,
   ⟨15,6,true,(269511/1000000)⟩]

theorem midRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : midRootpmmpmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmp) : boxRootpmmpmmp.Holds x := by
  have hb := midRootpmmpmmp_sound S hp
  have hf := factorsRootpmmpmmp_sound S hp
  have b0 : Box.Holds [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((93/250),(10993/12500)),((225913/1000000),(621837/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(86563/100000)),((87097/500000),(19669/25000)),((174723/1000000),(580837/1000000)),((317247/1000000),(742899/1000000)),((171363/250000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmp.drop 0).take 17) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
