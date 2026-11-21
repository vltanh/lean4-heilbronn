module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmp

/-! Exact signed and affine deductions for rootppppmppmpp. -/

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

def pathRootppppmppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true]

def inputRootppppmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : inputRootppppmppmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmpp) (by decide +kernel) hp))) (boxRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmpp : List SignStep := [
   .box (0,6,9) true (-8780217649/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmpp : List SFact := conclusions (initial ++ pathRootppppmppmpp) traceRootppppmppmpp

theorem signsRootppppmppmpp_checked :
    replaySigns inputRootppppmppmpp (initial ++ pathRootppppmppmpp) traceRootppppmppmpp = some tableRootppppmppmpp := by decide +kernel

theorem signsRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : AllHold (SFact.Holds V) tableRootppppmppmpp :=
  S.stage_signs hp (inputRootppppmppmpp_sound S hp) signsRootppppmppmpp_checked

def seedsRootppppmppmpp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨17,true,(83653/500000)⟩ 0,(83653/500000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨157,true,(98697/1000000)⟩ 1,(98697/1000000)),
   (.ancestor ⟨179,true,(12059/125000)⟩ 2,(12059/125000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(131193/1000000)⟩ 3,(131193/1000000)),
   (.ancestor ⟨378,true,(1257/12500)⟩ 4,(1257/12500)),
   (.ancestor ⟨456,true,(157137/500000)⟩ 5,(157137/500000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨567,true,(64137/500000)⟩ 6,(64137/500000)),
   (.ancestor ⟨578,true,(24297/200000)⟩ 7,(24297/200000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.ancestor ⟨16,false,(752601/1000000)⟩ 8,(752601/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,5) true .box,(7008411/12500000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 9,(721/1000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 10,(674361/1000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,5,8) false .box,(109424222409/200000000000)),
   (.cap (2,6,8) false .box,(50235176559/125000000000)),
   (.cap (3,4,5) true .box,(91063329603/125000000000)),
   (.cap (4,5,6) true .box,(649928426979/1000000000000)),
   (.cap (4,6,9) false .box,(12555084591/20000000000))]

def ancestorsRootppppmppmpp : Array Endpoint := #[
   recordAt recordsRootppppmppmp 52,
   recordAt recordsRootppppmppmp 67,
   recordAt recordsRootppppmppmp 53,
   recordAt recordsRootppppmppmp 27,
   recordAt recordsRootppppmppmp 30,
   recordAt recordsRootppppmppmp 74,
   recordAt recordsRootppppmppmp 73,
   recordAt recordsRootppppmppmp 51,
   recordAt recordsRootppppmppmp 36,
   recordAt recordsRootppppmppmp 40,
   recordAt recordsRootppppmppmp 43]

theorem seedsRootppppmppmpp_checked :
    (seedsRootppppmppmpp.all (fun (b,v) => b.check inputRootppppmppmpp tableRootppppmppmpp ancestorsRootppppmppmpp v)) = true := by decide +kernel

theorem ancestorsRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : RecordsHold A ancestorsRootppppmppmpp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 52
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 67
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 53
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 27
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 30
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 74
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 73
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 51
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 36
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsRootppppmppmp_sound S (scope_sound (earlier := pathRootppppmppmp) (later := pathRootppppmppmpp) (by decide +kernel) hp)) 43

def stepsRootppppmppmpp : List AreaStep := [
   ⟨.ordinary (.bary ⟨(3,4,5),7,0,3,true⟩) [32,18,15,13,25,26],⟨37,false,(8911/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,8,true⟩) [33,21,19,18,29,30,31],⟨278,false,(570741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 3 7)) [0,12,6,2,1,10,35],⟨126,true,(51433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [34,23,20,19,4,37,5],⟨127,true,(5471/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [28,14,11,10,38,6,8],⟨167,true,(49911/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [19,7,39],⟨146,true,(142911/500000)⟩⟩]

def recordsRootppppmppmpp : Array Endpoint := recordsThrough seedsRootppppmppmpp stepsRootppppmppmpp 6

theorem recordsRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : RecordsHold A recordsRootppppmppmpp := by
  have hsigns := signsRootppppmppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmpp_sound S hp) (ancestorsRootppppmppmpp_sound S hp) seedsRootppppmppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmpp stepsRootppppmppmpp 6) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmpp.drop 0).take 6) (by decide +kernel)
  exact h0

def factorsRootppppmppmpp : List PhysicalFactor := [
   ⟨.endpoint (0,3,5) true 3,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩]

def polynomialsRootppppmppmpp : List Polynomial := factorsRootppppmppmpp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : ∀ p ∈ polynomialsRootppppmppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmpp_sound S hp) (signsRootppppmppmpp_sound S hp) (recordsRootppppmppmpp_sound S hp)
  decide +kernel

def midRootppppmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmppmpp : List Cut := [
   ⟨0,5,true,(33081/250000)⟩]

theorem midRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : midRootppppmppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmpp) : boxRootppppmppmpp.Holds x := by
  have hb := midRootppppmppmpp_sound S hp
  have hf := factorsRootppppmppmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((33081/250000),(599997/1000000)),((369507/1000000),(171459/200000)),((37733/200000),(63941/100000)),((6701/25000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmpp.drop 0).take 1) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
