module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmm

/-! Exact signed and affine deductions for rootppppmmm. -/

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

def pathRootppppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false]

def inputRootppppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(735119/1000000)),((7967/31250),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(598679/1000000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : inputRootppppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmm) (by decide +kernel) hp))) (boxRootppppmm_sound S (scope_sound (earlier := pathRootppppmm) (later := pathRootppppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmm : List SignStep := [
   .box (0,5,9) true (86223428643/1000000000000),
   .box (0,6,9) true (-11160522023/1000000000000),
   .box (0,7,9) true (1981136923/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-1020085319/200000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (155344511157/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨7,0,2,6,8⟩ (Bracket.fact (7,6,8) true),
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppppmmm : List SFact := conclusions (initial ++ pathRootppppmmm) traceRootppppmmm

theorem signsRootppppmmm_checked :
    replaySigns inputRootppppmmm (initial ++ pathRootppppmmm) traceRootppppmmm = some tableRootppppmmm := by decide +kernel

theorem signsRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : AllHold (SFact.Holds V) tableRootppppmmm :=
  S.stage_signs hp (inputRootppppmmm_sound S hp) signsRootppppmmm_checked

def seedsRootppppmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,4) true [7],(279/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,5) true [6],(279/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000))]

def ancestorsRootppppmmm : Array Endpoint := #[
   ]

theorem seedsRootppppmmm_checked :
    (seedsRootppppmmm.all (fun (b,v) => b.check inputRootppppmmm tableRootppppmmm ancestorsRootppppmmm v)) = true := by decide +kernel

def stepsRootppppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [36,18,31],⟨279,false,(167671/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [10,4,15,0,33],⟨129,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [19,16,28,39,37],⟨139,true,(95779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [5,14,24,1,9,10,35],⟨136,true,(176777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 6 7)) [2,22,9,11,3,21,34],⟨167,true,(99047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [10],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [17],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [10,4,40,0,33],⟨129,true,(103737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [10,16,45,13,44],⟨139,true,(106817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [17,12,21,10,44],⟨236,true,(1961/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,47,25],⟨369,false,(31909/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [10,4,46,0,33],⟨129,true,(53619/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [10,16,49,13,44],⟨139,true,(107401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [10,4,50,0,33],⟨129,true,(107423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [10,16,51,13,44],⟨139,true,(13429/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [10,4,52,0,33],⟨129,true,(107433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [10,16,53,13,44],⟨139,true,(107433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [10,32,54,26,53,30,36],⟨178,true,(12333/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [30,14,55],⟨138,true,(35583/125000)⟩⟩]

def recordsRootppppmmm : Array Endpoint := recordsThrough seedsRootppppmmm stepsRootppppmmm 19

theorem recordsRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : RecordsHold A recordsRootppppmmm := by
  have hsigns := signsRootppppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmm_sound S hp) records_empty seedsRootppppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmm stepsRootppppmmm 19) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmm.drop 0).take 19) (by decide +kernel)
  exact h0

def factorsRootppppmmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 19,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,4,7) false 22,[((-93/1000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (2,4,5) true 20,[((-279/1000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,4,6) true 21,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) true 27,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 23,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (3,5,6) true 29,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,3) true 10,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,8) false 56,[((-35583/125000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 41,[((-176777/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,2,7) true 6,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,1,7) false 3,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 7,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 8,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩]

def polynomialsRootppppmmm : List Polynomial := factorsRootppppmmm.map PhysicalFactor.polynomial

theorem factorsRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : ∀ p ∈ polynomialsRootppppmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmm_sound S hp) (signsRootppppmmm_sound S hp) (recordsRootppppmmm_sound S hp)
  decide +kernel

def midRootppppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(735119/1000000)),((7967/31250),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(598679/1000000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

def boxRootppppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((54359/500000),(260307/500000)),((37183/250000),(599997/1000000)),((317131/1000000),(19661/25000)),((37733/200000),(702983/1000000)),((237917/500000),(857179/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(74387/125000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmm : List Cut := [
   ⟨0,12,false,(290629/1000000)⟩,
   ⟨7,2,true,(87171/200000)⟩,
   ⟨8,11,false,(74387/125000)⟩,
   ⟨12,6,true,(317131/1000000)⟩,
   ⟨10,9,true,(317247/1000000)⟩,
   ⟨11,8,true,(317131/1000000)⟩,
   ⟨4,8,true,(225701/500000)⟩,
   ⟨6,7,false,(182781/250000)⟩,
   ⟨1,8,true,(237917/500000)⟩,
   ⟨2,4,false,(15011/25000)⟩,
   ⟨5,4,false,(521829/1000000)⟩,
   ⟨3,6,false,(19661/25000)⟩,
   ⟨9,7,false,(702983/1000000)⟩,
   ⟨13,5,true,(147619/1000000)⟩,
   ⟨14,4,true,(27151/250000)⟩,
   ⟨5,4,false,(130161/250000)⟩,
   ⟨13,5,true,(14869/100000)⟩,
   ⟨14,4,true,(54359/500000)⟩,
   ⟨5,4,false,(260307/500000)⟩,
   ⟨13,5,true,(37183/250000)⟩]

theorem midRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : midRootppppmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmm) : boxRootppppmmm.Holds x := by
  have hb := midRootppppmmm_sound S hp
  have hf := factorsRootppppmmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((54359/500000),(260307/500000)),((37183/250000),(599997/1000000)),((317131/1000000),(19661/25000)),((37733/200000),(702983/1000000)),((237917/500000),(857179/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(74387/125000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmm.drop 0).take 20) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
