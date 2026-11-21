module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpmp

/-! Exact signed and affine deductions for rootppppmpmpp. -/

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

def pathRootppppmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (0,3,5) true]

def inputRootppppmpmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(547193/1000000)),((105749/1000000),(599997/1000000)),((68043/250000),(171459/200000)),((37733/200000),(722957/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : inputRootppppmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmpp) (by decide +kernel) hp))) (boxRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmpp : List SignStep := [
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (51750549807/1000000000000),
   .box (3,5,9) false (-1514848947/250000000000),
   .box (4,5,8) true (10464586279/500000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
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
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,1,4,5,6⟩ (Bracket.fact (7,4,5) true)]

def tableRootppppmpmpp : List SFact := conclusions (initial ++ pathRootppppmpmpp) traceRootppppmpmpp

theorem signsRootppppmpmpp_checked :
    replaySigns inputRootppppmpmpp (initial ++ pathRootppppmpmpp) traceRootppppmpmpp = some tableRootppppmpmpp := by decide +kernel

theorem signsRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : AllHold (SFact.Holds V) tableRootppppmpmpp :=
  S.stage_signs hp (inputRootppppmpmpp_sound S hp) signsRootppppmpmpp_checked

def seedsRootppppmpmpp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨34,true,(7867/25000)⟩ 0,(7867/25000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨127,true,(155847/500000)⟩ 1,(155847/500000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨156,true,(98991/1000000)⟩ 2,(98991/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨368,true,(100829/1000000)⟩ 3,(100829/1000000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.ancestor ⟨16,false,(133633/200000)⟩ 4,(133633/200000)),
   (.ancestor ⟨37,false,(675179/1000000)⟩ 5,(675179/1000000)),
   (.ancestor ⟨47,false,(568139/1000000)⟩ 6,(568139/1000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 7,(721/1000)),
   (.ancestor ⟨127,false,(72099/100000)⟩ 8,(72099/100000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨136,false,(500791/1000000)⟩ 9,(500791/1000000)),
   (.ancestor ⟨279,false,(349517/500000)⟩ 10,(349517/500000)),
   (.cap (3,4,5) true .box,(91063329603/125000000000)),
   (.ancestor ⟨346,false,(269827/500000)⟩ 11,(269827/500000))]

def ancestorsRootppppmpmpp : Array Endpoint := #[
   recordAt recordsRootppppmpmp 86,
   recordAt recordsRootppppmpmp 99,
   recordAt recordsRootppppmpmp 68,
   recordAt recordsRootppppmpmp 59,
   recordAt recordsRootppppmpmp 76,
   recordAt recordsRootppppmpmp 51,
   recordAt recordsRootppppmpmp 63,
   recordAt recordsRootppppmpmp 42,
   recordAt recordsRootppppmpmp 64,
   recordAt recordsRootppppmpmp 69,
   recordAt recordsRootppppmpmp 65,
   recordAt recordsRootppppmpmp 60]

theorem seedsRootppppmpmpp_checked :
    (seedsRootppppmpmpp.all (fun (b,v) => b.check inputRootppppmpmpp tableRootppppmpmpp ancestorsRootppppmpmpp v)) = true := by decide +kernel

theorem ancestorsRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : RecordsHold A ancestorsRootppppmpmpp := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 86
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 99
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 68
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 59
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 76
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 51
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 63
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 42
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 64
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 69
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 65
  · exact S.area_record (recordsRootppppmpmp_sound S (scope_sound (earlier := pathRootppppmpmp) (later := pathRootppppmpmpp) (by decide +kernel) hp)) 60

def stepsRootppppmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [13,2,5],⟨16,true,(284991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,4,false⟩) [22,13,5,2,3,10,16],⟨345,true,(142143/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,1,true⟩) [31,21,19,17,0,1,32],⟨17,true,(134657/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 6)) [33,8,18,6,16,7,25],⟨456,true,(60747/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [27,17,12,11,13,18,35],⟨567,true,(12283/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [14,15,36],⟨257,true,(35533/125000)⟩⟩]

def recordsRootppppmpmpp : Array Endpoint := recordsThrough seedsRootppppmpmpp stepsRootppppmpmpp 6

theorem recordsRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : RecordsHold A recordsRootppppmpmpp := by
  have hsigns := signsRootppppmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmpp_sound S hp) (ancestorsRootppppmpmpp_sound S hp) seedsRootppppmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmpp stepsRootppppmpmpp 6) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmpmpp.drop 0).take 6) (by decide +kernel)
  exact h0

def factorsRootppppmpmpp : List PhysicalFactor := [
   ⟨.endpoint (2,5,7) false 37,[((-35533/125000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,3,5) true 4,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,6) false 32,[((-284991/1000000),[]),(1,[0,6])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,5,6) [7] true (.standard 0),(3,4,6),(3,4,5),(3,5,6),true,true,true,(2697/5000),16,30⟩,[((33106660643763/125000000000000),[]),((-58513329603/125000000000),[2,3]),((-651/2500),[2,4]),((91063329603/125000000000),[2,6]),((279/1000),[3,5]),((23638329603/125000000000),[3,7]),((-279/1000),[4]),((2697/5000),[4,7]),((651/2500),[5]),((-2697/5000),[5,6]),((-23638329603/125000000000),[6]),((-91063329603/125000000000),[7])]⟩]

def polynomialsRootppppmpmpp : List Polynomial := factorsRootppppmpmpp.map PhysicalFactor.polynomial

theorem factorsRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : ∀ p ∈ polynomialsRootppppmpmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmpmpp_sound S hp) (signsRootppppmpmpp_sound S hp) (recordsRootppppmpmpp_sound S hp)
  decide +kernel

def midRootppppmpmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(547193/1000000)),((105749/1000000),(599997/1000000)),((68043/250000),(171459/200000)),((37733/200000),(722957/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmpmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmpmpp : List Cut := [
   ⟨2,6,true,(323941/1000000)⟩,
   ⟨1,5,true,(33081/250000)⟩,
   ⟨0,4,false,(109297/200000)⟩,
   ⟨3,7,false,(718627/1000000)⟩]

theorem midRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : midRootppppmpmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmpmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmpmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmpp) : boxRootppppmpmpp.Holds x := by
  have hb := midRootppppmpmpp_sound S hp
  have hf := factorsRootppppmpmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmpmpp.drop 0).take 4) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
