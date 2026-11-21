module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmp

/-! Exact signed and affine deductions for rootpmmppmpp. -/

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

def pathRootpmmppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true]

def inputRootpmmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : inputRootpmmppmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpp) (by decide +kernel) hp))) (boxRootpmmppmp_sound S (scope_sound (earlier := pathRootpmmppmp) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpp : List SignStep := [
   .box (0,6,9) true (10903188821/250000000000),
   .box (1,4,5) false (-626641397/500000000000),
   .box (2,3,5) true (18212510793/200000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,2,7,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box]

def tableRootpmmppmpp : List SFact := conclusions (initial ++ pathRootpmmppmpp) traceRootpmmppmpp

theorem signsRootpmmppmpp_checked :
    replaySigns inputRootpmmppmpp (initial ++ pathRootpmmppmpp) traceRootpmmppmpp = some tableRootpmmppmpp := by decide +kernel

theorem signsRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : AllHold (SFact.Holds V) tableRootpmmppmpp :=
  S.stage_signs hp (inputRootpmmppmpp_sound S hp) signsRootpmmppmpp_checked

def seedsRootpmmppmpp : List (Seed × ℚ) := [
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (0,7,8) false [5],(279/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 1,(18341/125000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootpmmppmpp : Array Endpoint := #[
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 127]

theorem seedsRootpmmppmpp_checked :
    (seedsRootpmmppmpp.all (fun (b,v) => b.check inputRootpmmppmpp tableRootpmmppmpp ancestorsRootpmmppmpp v)) = true := by decide +kernel

theorem ancestorsRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : RecordsHold A ancestorsRootpmmppmpp := by
  intro i hi
  have h : i < 2 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpp) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpp) (by decide +kernel) hp)) 127

def stepsRootpmmppmpp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,6,8⟩)) [16,10,7,22,26],⟨269,true,(100697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [22,6,12,13,10,14,27],⟨168,true,(103003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 3 4 9)) [0,23,17,5,2,20,25],⟨478,true,(102201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [18,8,29],⟨138,true,(289003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [30,9,11],⟨148,true,(288201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [13,28,19],⟨239,true,(286697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [24],⟨69,true,(171651/500000)⟩⟩]

def recordsRootpmmppmpp : Array Endpoint := recordsThrough seedsRootpmmppmpp stepsRootpmmppmpp 7

theorem recordsRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : RecordsHold A recordsRootpmmppmpp := by
  have hsigns := signsRootpmmppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpp_sound S hp) (ancestorsRootpmmppmpp_sound S hp) seedsRootpmmppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmpp stepsRootpmmppmpp 7) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmpp.drop 0).take 7) (by decide +kernel)
  exact h0

def factorsRootpmmppmpp : List PhysicalFactor := [
   ⟨.endpoint (2,7,9) false 15,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,7,8) true 20,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 21,[((-279/1000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,8) false 31,[((-289003/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 1,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,5,7) true 3,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 4,[((-279/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩]

def polynomialsRootpmmppmpp : List Polynomial := factorsRootpmmppmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : ∀ p ∈ polynomialsRootpmmppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmpp_sound S hp) (signsRootpmmppmpp_sound S hp) (recordsRootpmmppmpp_sound S hp)
  decide +kernel

def midRootpmmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((68241/500000),(617011/1000000)),((143771/1000000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(3291/5000)),((89367/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmpp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmpp : List Cut := [
   ⟨2,11,false,(303219/500000)⟩,
   ⟨3,11,false,(590757/1000000)⟩,
   ⟨1,8,false,(31977/50000)⟩,
   ⟨1,11,false,(26693/50000)⟩,
   ⟨6,9,true,(73601/200000)⟩,
   ⟨0,8,false,(315207/500000)⟩,
   ⟨5,4,true,(140047/1000000)⟩,
   ⟨4,5,true,(145097/1000000)⟩,
   ⟨7,6,true,(26827/62500)⟩,
   ⟨8,7,false,(389799/500000)⟩,
   ⟨9,11,false,(119091/250000)⟩,
   ⟨5,4,true,(17543/125000)⟩,
   ⟨4,5,true,(145207/1000000)⟩,
   ⟨5,4,true,(140369/1000000)⟩,
   ⟨4,5,true,(145217/1000000)⟩]

theorem midRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : midRootpmmppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpp) : boxRootpmmppmpp.Holds x := by
  have hb := midRootpmmppmpp_sound S hp
  have hf := factorsRootpmmppmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((140369/1000000),(617011/1000000)),((145217/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(389799/500000)),((3022/15625),(315207/500000)),((73601/200000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmpp.drop 0).take 15) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
