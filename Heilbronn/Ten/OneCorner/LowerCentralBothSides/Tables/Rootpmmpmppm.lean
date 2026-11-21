module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpp

/-! Exact signed and affine deductions for rootpmmpmppm. -/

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

def pathRootpmmpmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) false]

def inputRootpmmpmppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((37733/200000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : inputRootpmmpmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppm) (by decide +kernel) hp))) (boxRootpmmpmpp_sound S (scope_sound (earlier := pathRootpmmpmpp) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmppm : List SignStep := [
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
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨7,0,2,5,6⟩ (Bracket.fact (7,5,6) true),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmppm : List SFact := conclusions (initial ++ pathRootpmmpmppm) traceRootpmmpmppm

theorem signsRootpmmpmppm_checked :
    replaySigns inputRootpmmpmppm (initial ++ pathRootpmmpmppm) traceRootpmmpmppm = some tableRootpmmpmppm := by decide +kernel

theorem signsRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : AllHold (SFact.Holds V) tableRootpmmpmppm :=
  S.stage_signs hp (inputRootpmmpmppm_sound S hp) signsRootpmmpmppm_checked

def seedsRootpmmpmppm : List (Seed × ℚ) := [
   (.floor (0,1,7) false,(74570647/500000000)),
   (.floor (0,2,3) true,(160226903/500000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.floor (1,2,3) true,(489749412811/1000000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.floor (1,3,4) true,(24048122447/200000000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296623849103/1000000000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,4,8) false .box,(187051352197/200000000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (2,4,5) true .box,(163381600467/250000000000)),
   (.cap (2,4,9) true .box,(77373/100000))]

def ancestorsRootpmmpmppm : Array Endpoint := #[
   ]

theorem seedsRootpmmpmppm_checked :
    (seedsRootpmmpmppm.all (fun (b,v) => b.check inputRootpmmpmppm tableRootpmmpmppm ancestorsRootpmmpmppm v)) = true := by decide +kernel

def stepsRootpmmpmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [24,3,7],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [27,20,13],⟨127,false,(399199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [2,7,3,6,24],⟨45,true,(55311/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [14,4,15,2,24],⟨248,true,(12239/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [16,3,18,1,25],⟨235,true,(13303/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [17,5,19,2,29],⟨26,true,(166833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [2,12,33,0,4,11,26],⟨127,true,(93871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [2,23,32,20,3,22,28],⟨79,true,(25547/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [20,36,13],⟨129,true,(279871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [9],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [17,38,19,9,29],⟨126,true,(1829/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [15,10,21,8,39],⟨138,true,(185389/1000000)⟩⟩]

def recordsRootpmmpmppm : Array Endpoint := recordsThrough seedsRootpmmpmppm stepsRootpmmpmppm 12

theorem recordsRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : RecordsHold A recordsRootpmmpmppm := by
  have hsigns := signsRootpmmpmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmppm_sound S hp) records_empty seedsRootpmmpmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmppm stepsRootpmmpmppm 12) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmppm.drop 0).take 12) (by decide +kernel)
  exact h0

def factorsRootpmmpmppm : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 20,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 18,[((-279/1000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,4,7) false 11,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,7,8) false 12,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,2,6) true 35,[((-166833/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 7,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) true 23,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootpmmpmppm : List Polynomial := factorsRootpmmpmppm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : ∀ p ∈ polynomialsRootpmmpmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmppm_sound S hp) (signsRootpmmpmppm_sound S hp) (recordsRootpmmpmppm_sound S hp)
  decide +kernel

def midRootpmmpmppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(562503/1000000)),((105749/1000000),(100467/250000)),((223183/500000),(19661/25000)),((37733/200000),(19669/25000)),((214901/1000000),(672629/1000000)),((317247/1000000),(86261/100000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmppm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((189703/1000000),(19669/25000)),((27259/125000),(126829/200000)),((14369/40000),(430359/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootpmmpmppm : List Cut := [
   ⟨4,7,true,(189703/1000000)⟩,
   ⟨0,8,false,(325967/500000)⟩,
   ⟨6,8,true,(216669/1000000)⟩,
   ⟨3,9,true,(69343/200000)⟩,
   ⟨1,4,false,(138901/250000)⟩,
   ⟨0,8,false,(7993/12500)⟩,
   ⟨5,5,false,(197899/500000)⟩,
   ⟨6,8,true,(43383/200000)⟩,
   ⟨3,9,true,(355501/1000000)⟩,
   ⟨2,9,false,(172339/200000)⟩,
   ⟨0,8,false,(127143/200000)⟩,
   ⟨6,8,true,(108739/500000)⟩,
   ⟨3,9,true,(358121/1000000)⟩,
   ⟨2,9,false,(13452/15625)⟩,
   ⟨0,8,false,(158651/250000)⟩,
   ⟨6,8,true,(4359/20000)⟩,
   ⟨3,9,true,(179451/500000)⟩,
   ⟨2,9,false,(860777/1000000)⟩,
   ⟨0,8,false,(634273/1000000)⟩,
   ⟨6,8,true,(218043/1000000)⟩,
   ⟨3,9,true,(71827/200000)⟩,
   ⟨2,9,false,(860731/1000000)⟩,
   ⟨0,8,false,(25367/40000)⟩,
   ⟨6,8,true,(27259/125000)⟩,
   ⟨3,9,true,(89801/250000)⟩,
   ⟨2,9,false,(430359/500000)⟩,
   ⟨0,8,false,(126829/200000)⟩,
   ⟨3,9,true,(14369/40000)⟩]

theorem midRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : midRootpmmpmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppm) : boxRootpmmpmppm.Holds x := by
  have hb := midRootpmmpmppm_sound S hp
  have hf := factorsRootpmmpmppm_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((189703/1000000),(19669/25000)),((27259/125000),(126829/200000)),((14369/40000),(430359/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmppm.drop 0).take 28) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
