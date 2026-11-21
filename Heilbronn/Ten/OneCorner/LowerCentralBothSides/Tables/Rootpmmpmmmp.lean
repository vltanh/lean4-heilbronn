module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmm

/-! Exact signed and affine deductions for rootpmmpmmmp. -/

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

def pathRootpmmpmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true]

def inputRootpmmpmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : inputRootpmmpmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmp) (by decide +kernel) hp))) (boxRootpmmpmmm_sound S (scope_sound (earlier := pathRootpmmpmmm) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmp : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (1,3,5) false (-16566575503/500000000000),
   .box (1,4,5) false (-134250851597/1000000000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,3,7,9⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmp : List SFact := conclusions (initial ++ pathRootpmmpmmmp) traceRootpmmpmmmp

theorem signsRootpmmpmmmp_checked :
    replaySigns inputRootpmmpmmmp (initial ++ pathRootpmmpmmmp) traceRootpmmpmmmp = some tableRootpmmpmmmp := by decide +kernel

theorem signsRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : AllHold (SFact.Holds V) tableRootpmmpmmmp :=
  S.stage_signs hp (inputRootpmmpmmmp_sound S hp) signsRootpmmpmmmp_checked

def seedsRootpmmpmmmp : List (Seed × ℚ) := [
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000))]

def ancestorsRootpmmpmmmp : Array Endpoint := #[
   ]

theorem seedsRootpmmpmmmp_checked :
    (seedsRootpmmpmmmp.all (fun (b,v) => b.check inputRootpmmpmmmp tableRootpmmpmmmp ancestorsRootpmmpmmmp v)) = true := by decide +kernel

def stepsRootpmmpmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [5,3,1],⟨12,true,(305327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [17,3,4],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [20,7,10],⟨478,false,(16433/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [21,11,16],⟨157,false,(74379/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [12,8,14,6,19],⟨249,true,(53303/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 1 2 4)) [22,15,2,9,0,13,18],⟨69,true,(18589/100000)⟩⟩]

def recordsRootpmmpmmmp : Array Endpoint := recordsThrough seedsRootpmmpmmmp stepsRootpmmpmmmp 6

theorem recordsRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : RecordsHold A recordsRootpmmpmmmp := by
  have hsigns := signsRootpmmpmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmp_sound S hp) records_empty seedsRootpmmpmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmp stepsRootpmmpmmmp 6) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmp.drop 0).take 6) (by decide +kernel)
  exact h0

def factorsRootpmmpmmmp : List PhysicalFactor := [
   ⟨.endpoint (1,7,8) false 10,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,3,5) false 4,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) false 16,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩]

def polynomialsRootpmmpmmmp : List Polynomial := factorsRootpmmpmmmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : ∀ p ∈ polynomialsRootpmmpmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmp_sound S hp) (signsRootpmmpmmmp_sound S hp) (recordsRootpmmpmmmp_sound S hp)
  decide +kernel

def midRootpmmpmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((269511/1000000),(171459/200000)),((37733/200000),(19669/25000)),((3022/15625),(580837/1000000)),((317247/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmp : List Cut := [
   ⟨1,5,false,(449821/1000000)⟩,
   ⟨2,8,false,(571181/1000000)⟩,
   ⟨0,9,true,(320061/1000000)⟩,
   ⟨4,6,true,(40587/125000)⟩,
   ⟨2,8,false,(284283/500000)⟩,
   ⟨0,9,true,(80403/250000)⟩,
   ⟨3,7,false,(78289/100000)⟩,
   ⟨2,8,false,(4537/8000)⟩,
   ⟨0,9,true,(161233/500000)⟩,
   ⟨2,8,false,(566331/1000000)⟩,
   ⟨0,9,true,(322937/1000000)⟩,
   ⟨2,8,false,(565893/1000000)⟩,
   ⟨0,9,true,(323197/1000000)⟩,
   ⟨2,8,false,(141413/250000)⟩,
   ⟨0,9,true,(16167/50000)⟩,
   ⟨2,8,false,(565519/1000000)⟩,
   ⟨0,9,true,(161709/500000)⟩,
   ⟨2,8,false,(282723/500000)⟩,
   ⟨0,9,true,(161731/500000)⟩]

theorem midRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : midRootpmmpmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmp) : boxRootpmmpmmmp.Holds x := by
  have hb := midRootpmmpmmmp_sound S hp
  have hf := factorsRootpmmpmmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((40587/125000),(171459/200000)),((37733/200000),(78289/100000)),((3022/15625),(282723/500000)),((161731/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmp.drop 0).take 19) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
