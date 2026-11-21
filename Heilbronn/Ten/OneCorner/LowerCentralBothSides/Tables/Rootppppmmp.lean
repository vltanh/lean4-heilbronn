module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmm

/-! Exact signed and affine deductions for rootppppmmp. -/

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

def pathRootppppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true]

def inputRootppppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(735119/1000000)),((7967/31250),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(598679/1000000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : inputRootppppmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmp) (by decide +kernel) hp))) (boxRootppppmm_sound S (scope_sound (earlier := pathRootppppmm) (later := pathRootppppmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmp : List SignStep := [
   .box (0,5,9) true (86223428643/1000000000000),
   .box (0,6,9) true (-11160522023/1000000000000),
   .box (0,7,9) true (1981136923/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (-1020085319/200000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false)]

def tableRootppppmmp : List SFact := conclusions (initial ++ pathRootppppmmp) traceRootppppmmp

theorem signsRootppppmmp_checked :
    replaySigns inputRootppppmmp (initial ++ pathRootppppmmp) traceRootppppmmp = some tableRootppppmmp := by decide +kernel

theorem signsRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : AllHold (SFact.Holds V) tableRootppppmmp :=
  S.stage_signs hp (inputRootppppmmp_sound S hp) signsRootppppmmp_checked

def seedsRootppppmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(43712853429/125000000000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000))]

def ancestorsRootppppmmp : Array Endpoint := #[
   ]

theorem seedsRootppppmmp_checked :
    (seedsRootppppmmp.all (fun (b,v) => b.check inputRootppppmmp tableRootppppmmp ancestorsRootppppmmp v)) = true := by decide +kernel

def stepsRootppppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [25,10,14],⟨369,false,(167671/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [26,13,19],⟨279,false,(58773/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [4,1,6,0,22],⟨129,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [11,0,4,2,23],⟨128,true,(116957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,8,9⟩)) [11,3,12,2,23],⟨289,true,(25091/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,7,16,29,26],⟨139,true,(95779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [4],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [4,1,32,0,22],⟨129,true,(103737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,7,16,34,26],⟨139,true,(19177/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [15,35,21,4,31,5,24],⟨279,true,(109981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [4,1,35,0,22],⟨129,true,(103771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,4,7,9⟩)) [9,36,12,13,26],⟨237,true,(100553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,7,16,37,26],⟨139,true,(95889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 7)) [4,20,38,8,5,14,27],⟨127,true,(1923/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [4,21,39,15,37,18,25],⟨178,true,(48507/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [18,5,41],⟨138,true,(141507/500000)⟩⟩]

def recordsRootppppmmp : Array Endpoint := recordsThrough seedsRootppppmmp stepsRootppppmmp 16

theorem recordsRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : RecordsHold A recordsRootppppmmp := by
  have hsigns := signsRootppppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmp_sound S hp) records_empty seedsRootppppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmp stepsRootppppmmp 16) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmp.drop 0).take 16) (by decide +kernel)
  exact h0

def factorsRootppppmmp : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 12,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,4,7) true 13,[((-93/1000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,7,9) true 36,[((-109981/1000000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,5,6) true 17,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,3) true 4,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,3,8) false 42,[((-141507/500000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (7,8,9) false 21,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,9) true 20,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩]

def polynomialsRootppppmmp : List Polynomial := factorsRootppppmmp.map PhysicalFactor.polynomial

theorem factorsRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : ∀ p ∈ polynomialsRootppppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmp_sound S hp) (signsRootppppmmp_sound S hp) (recordsRootppppmmp_sound S hp)
  decide +kernel

def midRootppppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((433439/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(735119/1000000)),((7967/31250),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(598679/1000000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

def boxRootppppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmp : List Cut := [
   ⟨0,12,false,(290629/1000000)⟩,
   ⟨4,2,true,(87171/200000)⟩,
   ⟨5,11,false,(298373/500000)⟩,
   ⟨2,8,true,(31953/125000)⟩,
   ⟨3,7,false,(182781/250000)⟩,
   ⟨7,8,true,(130907/500000)⟩,
   ⟨6,8,true,(273781/1000000)⟩,
   ⟨1,8,false,(19661/25000)⟩]

theorem midRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : midRootppppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmp) : boxRootppppmmp.Holds x := by
  have hb := midRootppppmmp_sound S hp
  have hf := factorsRootppppmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((273781/1000000),(19661/25000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(298373/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmp.drop 0).take 8) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
