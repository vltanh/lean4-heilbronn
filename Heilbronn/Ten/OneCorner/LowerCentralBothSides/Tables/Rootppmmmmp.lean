module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootppmmmmp. -/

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

def pathRootppmmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) true]

def inputRootppmmmmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : inputRootppmmmmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootppmmmmp : List SignStep := [
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,3,6) false),
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,7,8) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨3,1,5,6,7⟩ (Bracket.fact (3,5,7) false)]

def tableRootppmmmmp : List SFact := conclusions (initial ++ pathRootppmmmmp) traceRootppmmmmp

theorem signsRootppmmmmp_checked :
    replaySigns inputRootppmmmmp (initial ++ pathRootppmmmmp) traceRootppmmmmp = some tableRootppmmmmp := by decide +kernel

theorem signsRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : AllHold (SFact.Holds V) tableRootppmmmmp :=
  S.stage_signs hp (inputRootppmmmmp_sound S hp) signsRootppmmmmp_checked

def seedsRootppmmmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,5) false [6,7],(347/500)),
   (.cost (1,3,6) false [7],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [6,7],(347/500)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,9) false [6,7],(347/500)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cap (0,1,8) false .box,(897/1000)),
   (.cap (0,2,3) true .box,(804609/1000000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,3,5) false .box,(237203/299000)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (4,5,9) false .box,(1603296057/2235025000))]

def ancestorsRootppmmmmp : Array Endpoint := #[
   ]

theorem seedsRootppmmmmp_checked :
    (seedsRootppmmmmp.all (fun (b,v) => b.check inputRootppmmmmp tableRootppmmmmp ancestorsRootppmmmmp v)) = true := by decide +kernel

def stepsRootppmmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [19,0,7,6,31],⟨128,true,(112463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [19,1,12,4,32],⟨38,true,(72817/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [25,15,27,14,35],⟨139,true,(102029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 8)) [1,21,12,5,37,8,30],⟨235,true,(6281/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,8⟩)) [7,17,36,10,34],⟨126,true,(30227/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,8⟩)) [19,9,39,12,32],⟨358,true,(21143/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,8⟩)) [41,10,26,12,33],⟨368,true,(70421/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [39,17,9,22,8,42,32],⟨568,true,(99579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [42,34,17],⟨136,false,(13987/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [44,28,16],⟨137,false,(9337/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,6,7⟩)) [26,11,28,9,44],⟨357,true,(130819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,7,9⟩)) [46,38,27,11,33],⟨379,true,(98181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,6,7,8⟩)) [28,12,42,11,44],⟨378,true,(34693/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [39,18,9,24,8,47,32],⟨579,true,(23789/250000)⟩⟩]

def recordsRootppmmmmp : Array Endpoint := recordsThrough seedsRootppmmmmp stepsRootppmmmmp 14

theorem recordsRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : RecordsHold A recordsRootppmmmmp := by
  have hsigns := signsRootppmmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmp_sound S hp) records_empty seedsRootppmmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmp stepsRootppmmmmp 14) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmp.drop 0).take 14) (by decide +kernel)
  exact h0

def factorsRootppmmmmp : List PhysicalFactor := [
   ⟨.endpoint (1,3,7) false 45,[((9337/25000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,9) true 20,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) true 24,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 21,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,9) true 23,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 48,[((-34693/250000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,7) false 46,[((-130819/1000000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,9) false 27,[((-347/500),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) false 26,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 42,[((-70421/500000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) false 29,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,3) true 7,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,6) true 40,[((-30227/250000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 11,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 12,[((-347/500),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 9,[((-347/500),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 10,[((-279/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 14,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 13,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,8) true 6,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (5,7,9) true 49,[((-23789/250000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,8) false 43,[((-99579/1000000),[]),((-1),[4,7]),(1,[4,11]),(1,[5,6]),((-1),[5,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩]

def polynomialsRootppmmmmp : List Polynomial := factorsRootppmmmmp.map PhysicalFactor.polynomial

theorem factorsRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : ∀ p ∈ polynomialsRootppmmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmp_sound S hp) (signsRootppmmmmp_sound S hp) (recordsRootppmmmmp_sound S hp)
  decide +kernel

def midRootppmmmmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootppmmmmp : Box := [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(144257/200000)),((24347/62500),(19669/25000)),((171363/250000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)]

def cutsRootppmmmmp : List Cut := [
   ⟨19,11,true,(105749/1000000)⟩,
   ⟨21,12,true,(10571/100000)⟩,
   ⟨1,12,false,(290939/1000000)⟩,
   ⟨11,2,true,(433439/1000000)⟩,
   ⟨14,2,true,(95379/125000)⟩,
   ⟨14,11,false,(1161/6250)⟩,
   ⟨20,5,true,(105749/1000000)⟩,
   ⟨22,4,true,(10571/100000)⟩,
   ⟨9,6,false,(834293/1000000)⟩,
   ⟨18,7,false,(13174/15625)⟩,
   ⟨5,8,false,(418939/500000)⟩,
   ⟨13,9,false,(19669/25000)⟩,
   ⟨7,5,false,(111983/500000)⟩,
   ⟨7,12,false,(133277/500000)⟩,
   ⟨7,13,true,(881783/1000000)⟩,
   ⟨15,0,true,(668183/1000000)⟩,
   ⟨15,5,false,(1161/6250)⟩,
   ⟨24,7,true,(108549/500000)⟩,
   ⟨23,8,true,(106059/500000)⟩,
   ⟨16,7,false,(15019/25000)⟩,
   ⟨6,8,false,(166651/200000)⟩,
   ⟨25,0,true,(95379/125000)⟩,
   ⟨19,1,true,(100129/200000)⟩,
   ⟨17,3,true,(62271/125000)⟩,
   ⟨17,13,true,(179453/200000)⟩,
   ⟨3,4,false,(99871/200000)⟩,
   ⟨9,6,false,(204509/250000)⟩,
   ⟨12,6,true,(8279/31250)⟩,
   ⟨5,8,false,(820711/1000000)⟩,
   ⟨4,6,true,(169933/500000)⟩,
   ⟨2,8,true,(257997/1000000)⟩,
   ⟨8,6,false,(183727/250000)⟩,
   ⟨0,9,true,(24347/62500)⟩,
   ⟨10,8,false,(144257/200000)⟩]

theorem midRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : midRootppmmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmp) : boxRootppmmmmp.Holds x := by
  have hb := midRootppmmmmp_sound S hp
  have hf := factorsRootppmmmmp_sound S hp
  have b0 : Box.Holds [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(820711/1000000)),((114639/500000),(19669/25000)),((171363/250000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((95379/125000),(10997/12500)),((100129/200000),(879439/1000000)),((95379/125000),(879759/1000000)),((62271/125000),(10993/12500)),((10571/100000),(99871/200000)),((105749/1000000),(1161/6250)),((169933/500000),(183727/250000)),((108549/500000),(15019/25000)),((257997/1000000),(144257/200000)),((24347/62500),(19669/25000)),((171363/250000),1),((105749/1000000),(1161/6250)),((10571/100000),(133277/500000)),((179453/200000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmp.drop 32).take 2) (by decide +kernel)
  exact b1

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
