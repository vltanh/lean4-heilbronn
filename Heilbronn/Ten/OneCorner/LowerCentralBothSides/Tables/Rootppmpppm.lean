module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppp

/-! Exact signed and affine deductions for rootppmpppm. -/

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

def pathRootppmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false]

def inputRootppmpppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((3022/15625),(668101/1000000)),((515021/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : inputRootppmpppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppm) (by decide +kernel) hp))) (boxRootppmppp_sound S (scope_sound (earlier := pathRootppmppp) (later := pathRootppmpppm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppm : List SignStep := [
   .box (0,3,7) true (72746867659/1000000000000),
   .box (0,7,8) false (21511450313/500000000000),
   .box (1,4,5) false (-733380253/100000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppm : List SFact := conclusions (initial ++ pathRootppmpppm) traceRootppmpppm

theorem signsRootppmpppm_checked :
    replaySigns inputRootppmpppm (initial ++ pathRootppmpppm) traceRootppmpppm = some tableRootppmpppm := by decide +kernel

theorem signsRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : AllHold (SFact.Holds V) tableRootppmpppm :=
  S.stage_signs hp (inputRootppmpppm_sound S hp) signsRootppmpppm_checked

def seedsRootppmpppm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,4) false .box,(120890021/156250000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(20706097/25000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,5) false .box,(77401085063/100000000000))]

def ancestorsRootppmpppm : Array Endpoint := #[
   ]

theorem seedsRootppmpppm_checked :
    (seedsRootppmpppm.all (fun (b,v) => b.check inputRootppmpppm tableRootppmpppm ancestorsRootppmpppm v)) = true := by decide +kernel

def stepsRootppmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [15,7,1],⟨14,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [28,4,6],⟨245,false,(693439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [29,4,9],⟨257,false,(572613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [32,14,15],⟨347,false,(423169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,34,15,0,32],⟨17,true,(124631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,5⟩)) [10,4,11,3,26],⟨245,true,(110997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,7⟩)) [10,7,15,3,27],⟨247,true,(110997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 6)) [6,13,22,0,8,12,33],⟨46,true,(54081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,38],⟨14,true,(310631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [40,19,23],⟨249,true,(296997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [26],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [12],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,42,15,0,32],⟨17,true,(64031/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,46],⟨14,true,(157031/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,47,15,0,32],⟨17,true,(64293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,48],⟨14,true,(157293/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,49,15,0,32],⟨17,true,(64333/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,50],⟨14,true,(157333/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [51],⟨12,true,(157333/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,51,15,0,32],⟨17,true,(64339/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [52,23,3,17,51,19,31],⟨79,true,(7211/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,53],⟨14,true,(157339/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [23,7,54],⟨49,true,(4709/15625)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [55],⟨12,true,(157339/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [10,2,16,57,44],⟨129,true,(93323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [14,55,15,0,32],⟨17,true,(3217/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [0,22,12,8,55,20,30],⟨156,true,(125971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 2 4 9)) [43,8,56,18,5,22,28],⟨569,true,(104079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [57,23,3,17,55,19,31],⟨79,true,(115379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [15,7,59],⟨14,true,(7867/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [20,13,60],⟨135,true,(311971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [20,21,61],⟨359,true,(290079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [63],⟨12,true,(7867/25000)⟩⟩]

def recordsRootppmpppm : Array Endpoint := recordsThrough seedsRootppmpppm stepsRootppmpppm 33

theorem recordsRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : RecordsHold A recordsRootppmpppm := by
  have hsigns := signsRootppmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppm_sound S hp) records_empty seedsRootppmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppm stepsRootppmpppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppm stepsRootppmpppm 33) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppm.drop 24).take 9) (by decide +kernel)
  exact h1

def factorsRootppmpppm : List PhysicalFactor := [
   ⟨.endpoint (1,3,7) true 14,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 64,[((-311971/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) true 7,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,5,6) true 8,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (7,8,9) false 25,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (5,7,9) true 24,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootppmpppm : List Polynomial := factorsRootppmpppm.map PhysicalFactor.polynomial

theorem factorsRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : ∀ p ∈ polynomialsRootppmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppm_sound S hp) (signsRootppmpppm_sound S hp) (recordsRootppmpppm_sound S hp)
  decide +kernel

def midRootppmpppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((14937/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((3022/15625),(668101/1000000)),((515021/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((154401/1000000),(617011/1000000)),((105749/1000000),(567789/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((53563/250000),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmpppm : List Cut := [
   ⟨0,9,true,(516843/1000000)⟩,
   ⟨3,4,true,(154401/1000000)⟩,
   ⟨2,8,false,(332807/500000)⟩,
   ⟨4,8,true,(100059/500000)⟩,
   ⟨1,5,false,(567789/1000000)⟩,
   ⟨5,8,true,(53563/250000)⟩,
   ⟨0,9,true,(32327/62500)⟩]

theorem midRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : midRootppmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppm) : boxRootppmpppm.Holds x := by
  have hb := midRootppmpppm_sound S hp
  have hf := factorsRootppmpppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((154401/1000000),(617011/1000000)),((105749/1000000),(567789/1000000)),((134643/500000),(171459/200000)),((317247/1000000),(19669/25000)),((53563/250000),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppm.drop 0).take 7) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
