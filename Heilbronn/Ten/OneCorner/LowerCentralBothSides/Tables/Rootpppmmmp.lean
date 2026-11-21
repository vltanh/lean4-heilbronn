module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmm

/-! Exact signed and affine deductions for rootpppmmmp. -/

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

def pathRootpppmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true]

def inputRootpppmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((66169/500000),(617011/1000000)),((105749/1000000),(599997/1000000)),((468331/1000000),(171459/200000)),((37733/200000),(18267/25000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : inputRootpppmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmp) (by decide +kernel) hp))) (boxRootpppmmm_sound S (scope_sound (earlier := pathRootpppmmm) (later := pathRootpppmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmp : List SignStep := [
   .box (0,5,9) true (63971101371/1000000000000),
   .box (0,6,9) true (-89394365787/500000000000),
   .box (0,7,9) true (44670426899/500000000000),
   .box (1,4,5) false (350921987/500000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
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
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,5,8⟩ (Bracket.fact (7,5,8) true),
   .plucker ⟨9,0,3,6,7⟩ (Bracket.fact (9,3,7) false),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (33578953231/50000000000) .box,
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,4,7) true)]

def tableRootpppmmmp : List SFact := conclusions (initial ++ pathRootpppmmmp) traceRootpppmmmp

theorem signsRootpppmmmp_checked :
    replaySigns inputRootpppmmmp (initial ++ pathRootpppmmmp) traceRootpppmmmp = some tableRootpppmmmp := by decide +kernel

theorem signsRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : AllHold (SFact.Holds V) tableRootpppmmmp :=
  S.stage_signs hp (inputRootpppmmmp_sound S hp) signsRootpppmmmp_checked

def seedsRootpppmmmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.floor (0,2,9) true,(43712853429/125000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,5,9) false [7],(279/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (2,3,5) true .box,(22800158343/31250000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,6,9) true .box,(8341912693/12500000000))]

def ancestorsRootpppmmmp : Array Endpoint := #[
   ]

theorem seedsRootpppmmmp_checked :
    (seedsRootpppmmmp.all (fun (b,v) => b.check inputRootpppmmmp tableRootpppmmmp ancestorsRootpppmmmp v)) = true := by decide +kernel

def stepsRootpppmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [23,2,5],⟨245,false,(693439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [27,10,13],⟨369,false,(121171/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,18,26],⟨369,true,(15503/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,3,5,9⟩)) [10,20,13,16,31],⟨256,true,(107067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [12,1,8,4,24],⟨129,true,(101037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,9,15,34,28],⟨139,true,(95561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,32,29],⟨379,true,(28499/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [10,33,16],⟨235,true,(293067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [27,10,32],⟨269,false,(31983/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [36,17,21],⟨359,true,(74999/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,39,26],⟨369,true,(1267/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [12,1,35,4,24],⟨129,true,(101969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,9,15,41,28],⟨139,true,(95673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,40,38],⟨379,true,(119321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [27,10,40],⟨269,false,(79623/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [43,17,21],⟨359,true,(305321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [12,7,37,41,25],⟨259,true,(107331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [37,13,10,46,27],⟨256,true,(13387/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,45,26],⟨369,true,(127379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [12,1,42,4,24],⟨129,true,(10201/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,9,15,49,28],⟨139,true,(95677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,48,44],⟨379,true,(119921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [0,14,50,3,1,11,24],⟨127,true,(105929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [10,47,16],⟨235,true,(36637/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [27,10,48],⟨269,false,(127261/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [51,17,21],⟨359,true,(305921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [12,7,53,49,25],⟨259,true,(26837/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [53,13,10,56,27],⟨256,true,(107107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,55,26],⟨369,true,(3983/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [12,1,50,4,24],⟨129,true,(25503/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,58,54],⟨379,true,(6003/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [10,57,16],⟨235,true,(293107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [27,10,58],⟨269,false,(159057/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [60,17,21],⟨359,true,(15303/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [12,7,61,59,25],⟨259,true,(2147/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [61,13,10,64,27],⟨256,true,(107111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,63,26],⟨369,true,(127473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,66,62],⟨379,true,(60039/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [10,65,16],⟨235,true,(293111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [67,17,21],⟨359,true,(153039/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [68,13,10,64,27],⟨256,true,(13389/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [12,16,10,69,26],⟨369,true,(31869/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [10,70,16],⟨235,true,(36639/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [27,10,71],⟨269,false,(39763/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,2,3,6,7⟩)) [12,22,14,71,73],⟨379,true,(60041/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [74,17,21],⟨359,true,(153041/500000)⟩⟩]

def recordsRootpppmmmp : Array Endpoint := recordsThrough seedsRootpppmmmp stepsRootpppmmmp 46

theorem recordsRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : RecordsHold A recordsRootpppmmmp := by
  have hsigns := signsRootpppmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmp_sound S hp) records_empty seedsRootpppmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmp stepsRootpppmmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmp stepsRootpppmmmp 46) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmmp.drop 24).take 22) (by decide +kernel)
  exact h1

def factorsRootpppmmmp : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 12,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,6,9) true 13,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 19,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 16,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,2,7) true 3,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,4,5) false 5,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,5,7) true 6,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,7,9) true 21,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpppmmmp : List Polynomial := factorsRootpppmmmp.map PhysicalFactor.polynomial

theorem factorsRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : ∀ p ∈ polynomialsRootpppmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmp_sound S hp) (signsRootpppmmmp_sound S hp) (recordsRootpppmmmp_sound S hp)
  decide +kernel

def midRootpppmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((66169/500000),(617011/1000000)),((105749/1000000),(599997/1000000)),((468331/1000000),(171459/200000)),((37733/200000),(18267/25000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

def boxRootpppmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootpppmmmp : List Cut := [
   ⟨0,12,false,(290629/1000000)⟩,
   ⟨4,9,true,(317247/1000000)⟩,
   ⟨2,8,false,(31977/50000)⟩,
   ⟨2,11,false,(26693/50000)⟩,
   ⟨1,6,true,(468941/1000000)⟩,
   ⟨3,7,false,(363281/500000)⟩,
   ⟨5,4,true,(66231/500000)⟩,
   ⟨7,8,true,(213817/1000000)⟩,
   ⟨2,11,false,(6561/12500)⟩,
   ⟨1,6,true,(470229/1000000)⟩,
   ⟨3,7,false,(36327/50000)⟩,
   ⟨6,4,true,(16753/125000)⟩,
   ⟨7,8,true,(214057/1000000)⟩,
   ⟨2,11,false,(131193/250000)⟩,
   ⟨3,7,false,(90783/125000)⟩,
   ⟨6,4,true,(134053/1000000)⟩,
   ⟨1,6,true,(470323/1000000)⟩]

theorem midRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : midRootpppmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmp) : boxRootpppmmmp.Holds x := by
  have hb := midRootpppmmmp_sound S hp
  have hf := factorsRootpppmmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((134053/1000000),(617011/1000000)),((105749/1000000),(599997/1000000)),((470323/1000000),(171459/200000)),((37733/200000),(90783/125000)),((214057/1000000),(31977/50000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(131193/250000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmp.drop 0).take 17) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
