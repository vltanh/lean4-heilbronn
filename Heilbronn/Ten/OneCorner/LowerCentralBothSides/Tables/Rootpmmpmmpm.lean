module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmp

/-! Exact signed and affine deductions for rootpmmpmmpm. -/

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

def pathRootpmmpmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) false]

def inputRootpmmpmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(742899/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : inputRootpmmpmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpm) (by decide +kernel) hp))) (boxRootpmmpmmp_sound S (scope_sound (earlier := pathRootpmmpmmp) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpm : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (1,3,5) false (-16566575503/500000000000),
   .box (1,4,5) false (-134250851597/1000000000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (653334353661/1000000000000) .box,
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmmpmmpm : List SFact := conclusions (initial ++ pathRootpmmpmmpm) traceRootpmmpmmpm

theorem signsRootpmmpmmpm_checked :
    replaySigns inputRootpmmpmmpm (initial ++ pathRootpmmpmmpm) traceRootpmmpmmpm = some tableRootpmmpmmpm := by decide +kernel

theorem signsRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : AllHold (SFact.Holds V) tableRootpmmpmmpm :=
  S.stage_signs hp (inputRootpmmpmmpm_sound S hp) signsRootpmmpmmpm_checked

def seedsRootpmmpmmpm : List (Seed × ℚ) := [
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,3) true [5],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.floor (1,4,8) false,(5780684349/31250000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,8) true [7],(279/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,9) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000))]

def ancestorsRootpmmpmmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmpmmpm_checked :
    (seedsRootpmmpmmpm.all (fun (b,v) => b.check inputRootpmmpmmpm tableRootpmmpmmpm ancestorsRootpmmpmmpm v)) = true := by decide +kernel

def stepsRootpmmpmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [18,0,4],⟨16,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [31,2,3],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [32,22,12],⟨126,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [37,15,29],⟨179,false,(74379/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,14,10,11,33],⟨139,true,(22307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [5,18,8,12,40],⟨137,true,(105499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,8,9⟩)) [13,17,14,16,36],⟨189,true,(102739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,2,7,1,30],⟨235,true,(29239/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [25,42,29,5,26,43,35],⟨279,true,(109463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 8 9)) [16,24,44,45,17,23,32],⟨589,true,(137187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,47,19,26,9,29,37],⟨278,true,(97937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [5,28,21,20,11,46,33],⟨379,true,(20221/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [5,29,45,20,7,49,35],⟨279,true,(109587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [45,2,3],⟨23,true,(75739/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [32,8,43],⟨237,false,(681261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [48,8,19],⟨128,true,(283937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [50,8,20],⟨129,true,(295587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [5],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,14,54,11,33],⟨139,true,(113803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,2,7,51,30],⟨235,true,(29959/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [21,14,27,6,55],⟨249,true,(4741/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [25,56,29,5,26,43,35],⟨279,true,(13717/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 8 9)) [16,24,44,57,17,23,32],⟨589,true,(34381/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,60,19,26,53,29,37],⟨278,true,(12369/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [5,28,21,20,11,59,33],⟨379,true,(50571/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [5,29,57,20,7,62,35],⟨279,true,(109937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [57,2,3],⟨23,true,(76459/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [61,8,19],⟨128,true,(35619/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,2,7,64,30],⟨235,true,(60091/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 8 9)) [16,24,44,66,17,23,32],⟨589,true,(34391/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,67,19,26,65,29,37],⟨278,true,(49577/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [5,28,21,20,11,63,33],⟨379,true,(10117/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [5,29,66,20,7,69,35],⟨279,true,(54991/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [66,2,3],⟨23,true,(153091/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [68,8,19],⟨128,true,(142577/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [70,8,20],⟨129,true,(147991/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [5,14,73,11,33],⟨139,true,(113857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,2,7,71,30],⟨235,true,(3757/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 8 9)) [16,24,44,75,17,23,32],⟨589,true,(137569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 9)) [5,29,24,15,74,25,34],⟨357,true,(78343/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,76,19,26,72,29,37],⟨278,true,(49597/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [5,28,21,20,11,70,33],⟨379,true,(12647/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [5,29,75,20,7,79,35],⟨279,true,(27497/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [75,2,3],⟨23,true,(19139/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [78,8,19],⟨128,true,(142597/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [77,35,15],⟨137,false,(20973/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,5⟩)) [5,2,7,81,30],⟨235,true,(120229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 7 9)) [15,24,29,5,20,84,37],⟨237,true,(106821/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,76,19,26,82,29,37],⟨278,true,(49601/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [5,28,21,20,11,80,33],⟨379,true,(101177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [5,29,84,20,7,87,35],⟨279,true,(109989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [86,8,19],⟨128,true,(142601/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [88,8,20],⟨129,true,(295989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 2 7 8)) [8,76,19,26,89,29,37],⟨278,true,(24801/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [91,8,19],⟨128,true,(71301/250000)⟩⟩]

def recordsRootpmmpmmpm : Array Endpoint := recordsThrough seedsRootpmmpmmpm stepsRootpmmpmmpm 55

theorem recordsRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : RecordsHold A recordsRootpmmpmmpm := by
  have hsigns := signsRootpmmpmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpm_sound S hp) records_empty seedsRootpmmpmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpm stepsRootpmmpmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmpm stepsRootpmmpmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmpm stepsRootpmmpmmpm 55) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmpm.drop 48).take 7) (by decide +kernel)
  exact h2

def factorsRootpmmpmmpm : List PhysicalFactor := [
   ⟨.endpoint (1,7,8) true 19,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,3,5) false 3,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,6) false 38,[((-144079/500000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) false 29,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩]

def polynomialsRootpmmpmmpm : List Polynomial := factorsRootpmmpmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : ∀ p ∈ polynomialsRootpmmpmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmpm_sound S hp) (signsRootpmmpmmpm_sound S hp) (recordsRootpmmpmmpm_sound S hp)
  decide +kernel

def midRootpmmpmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(742899/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((327541/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(571181/1000000)),((317247/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmpm : List Cut := [
   ⟨2,6,true,(327541/1000000)⟩,
   ⟨1,5,false,(449821/1000000)⟩,
   ⟨3,8,false,(571181/1000000)⟩,
   ⟨0,9,false,(735289/1000000)⟩]

theorem midRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : midRootpmmpmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpm) : boxRootpmmpmmpm.Holds x := by
  have hb := midRootpmmpmmpm_sound S hp
  have hf := factorsRootpmmpmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((327541/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(571181/1000000)),((317247/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmpm.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
