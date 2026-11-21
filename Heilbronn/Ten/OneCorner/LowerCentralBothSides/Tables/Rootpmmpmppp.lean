module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpp

/-! Exact signed and affine deductions for rootpmmpmppp. -/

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

def pathRootpmmpmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) true]

def inputRootpmmpmppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((37733/200000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : inputRootpmmpmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppp) (by decide +kernel) hp))) (boxRootpmmpmpp_sound S (scope_sound (earlier := pathRootpmmpmpp) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmppp : List SignStep := [
   .box (0,5,9) true (-2973699437/500000000000),
   .box (0,6,9) true (-752963343/50000000000),
   .box (1,3,5) false (-161490115747/1000000000000),
   .box (1,4,5) false (-12399140651/50000000000),
   .box (1,5,8) true (86526871309/1000000000000),
   .box (2,3,5) true (-93077802253/1000000000000),
   .box (2,4,5) true (-4931913149/50000000000),
   .box (2,4,7) true (983206133/20000000000),
   .box (3,5,9) false (-39314608627/200000000000),
   .box (4,5,8) true (-48013169923/500000000000),
   .box (4,7,8) true (724897677/31250000000),
   .box (5,8,9) true (16172479649/1000000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,2,8),[7],6,Bracket.fact (8,1,6) false⟩ true (167209533/250000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,1,2,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,0,8) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (216212017/312500000) .box]

def tableRootpmmpmppp : List SFact := conclusions (initial ++ pathRootpmmpmppp) traceRootpmmpmppp

theorem signsRootpmmpmppp_checked :
    replaySigns inputRootpmmpmppp (initial ++ pathRootpmmpmppp) traceRootpmmpmppp = some tableRootpmmpmppp := by decide +kernel

theorem signsRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : AllHold (SFact.Holds V) tableRootpmmpmppp :=
  S.stage_signs hp (inputRootpmmpmppp_sound S hp) signsRootpmmpmppp_checked

def seedsRootpmmpmppp : List (Seed × ℚ) := [
   (.floor (0,1,7) false,(74570647/500000000)),
   (.floor (0,1,8) false,(72565681/125000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.floor (1,3,4) true,(24048122447/200000000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,9) true [6],(279/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(167209533/250000000))]

def ancestorsRootpmmpmppp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmppp_checked :
    (seedsRootpmmpmppp.all (fun (b,v) => b.check inputRootpmmpmppp tableRootpmmpmppp ancestorsRootpmmpmppp v)) = true := by decide +kernel

def stepsRootpmmpmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [15,0,6],⟨16,true,(335141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [28,3,4],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [29,22,3],⟨59,false,(507439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,6⟩)) [8,13,9,12,30],⟨146,true,(22299/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,7,8⟩)) [7,17,10,14,32],⟨137,true,(33823/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,9⟩)) [21,3,22,2,29],⟨245,true,(249673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [18,9,20,7,31],⟨236,true,(111637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [18,11,19,8,30],⟨248,true,(27899/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,6,9⟩)) [22,5,3,25,35],⟨256,true,(51133/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [33,40,16,2,1,20,31],⟨68,true,(177307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [41,3,5],⟨26,true,(144133/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [24,36,16],⟨148,true,(59499/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [7],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [8],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [8,17,10,44,32],⟨147,true,(17233/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,42,17,43,11,6,27],⟨278,true,(100083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [48,10,17],⟨128,true,(286083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [18,49,19,8,30],⟨248,true,(112567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,42,17,43,49,6,27],⟨278,true,(20207/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [33,50,16,2,1,20,31],⟨68,true,(177677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [51,10,17],⟨128,true,(57407/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [18,53,19,8,30],⟨248,true,(112697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,52,17,43,53,6,27],⟨278,true,(25303/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [33,54,16,2,1,20,31],⟨68,true,(177727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [55,10,17],⟨128,true,(71803/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [18,57,19,8,30],⟨248,true,(56361/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,56,17,43,57,6,27],⟨278,true,(101243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [33,58,16,2,1,20,31],⟨68,true,(22217/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [59,10,17],⟨128,true,(287243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [18,61,19,8,30],⟨248,true,(56363/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,60,17,43,61,6,27],⟨278,true,(1582/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 8)) [33,62,16,2,1,20,31],⟨68,true,(88869/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [63,10,17],⟨128,true,(17953/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 8)) [10,64,17,43,65,6,27],⟨278,true,(101249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [66,10,17],⟨128,true,(287249/1000000)⟩⟩]

def recordsRootpmmpmppp : Array Endpoint := recordsThrough seedsRootpmmpmppp stepsRootpmmpmppp 35

theorem recordsRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : RecordsHold A recordsRootpmmpmppp := by
  have hsigns := signsRootpmmpmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmppp_sound S hp) records_empty seedsRootpmmpmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmppp stepsRootpmmpmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmppp stepsRootpmmpmppp 35) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmppp.drop 24).take 11) (by decide +kernel)
  exact h1

def factorsRootpmmpmppp : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 23,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 22,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,2,3) true 7,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,4,7) false 47,[((-17233/125000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,7,8) true 17,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,6) true 43,[((-144133/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 4,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) true 26,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,2,8,6) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩]

def polynomialsRootpmmpmppp : List Polynomial := factorsRootpmmpmppp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : ∀ p ∈ polynomialsRootpmmpmppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmppp_sound S hp) (signsRootpmmpmppp_sound S hp) (recordsRootpmmpmppp_sound S hp)
  decide +kernel

def midRootpmmpmppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((37733/200000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmppp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((7549/20000),(19669/25000)),((124261/500000),(325967/500000)),((317247/1000000),(177809/250000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootpmmpmppp : List Cut := [
   ⟨2,2,true,(306047/500000)⟩,
   ⟨5,7,true,(327783/1000000)⟩,
   ⟨3,9,false,(814961/1000000)⟩,
   ⟨0,8,false,(325967/500000)⟩,
   ⟨7,8,true,(11729/50000)⟩,
   ⟨4,9,false,(357733/500000)⟩,
   ⟨1,4,false,(138901/250000)⟩,
   ⟨8,7,true,(7549/20000)⟩,
   ⟨6,5,false,(197899/500000)⟩,
   ⟨7,8,true,(123977/500000)⟩,
   ⟨4,9,false,(355701/500000)⟩,
   ⟨7,8,true,(497/2000)⟩,
   ⟨4,9,false,(177809/250000)⟩,
   ⟨7,8,true,(124261/500000)⟩]

theorem midRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : midRootpmmpmppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppp) : boxRootpmmpmppp.Holds x := by
  have hb := midRootpmmpmppp_sound S hp
  have hf := factorsRootpmmpmppp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((7549/20000),(19669/25000)),((124261/500000),(325967/500000)),((317247/1000000),(177809/250000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmppp.drop 0).take 14) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
