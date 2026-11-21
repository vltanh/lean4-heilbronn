module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmm

/-! Exact signed and affine deductions for rootpppmmmm. -/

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

def pathRootpppmmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) false]

def inputRootpppmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((66169/500000),(617011/1000000)),((105749/1000000),(599997/1000000)),((468331/1000000),(171459/200000)),((37733/200000),(18267/25000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

theorem inputRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : inputRootpppmmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmm) (by decide +kernel) hp))) (boxRootpppmmm_sound S (scope_sound (earlier := pathRootpppmmm) (later := pathRootpppmmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmm : List SignStep := [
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
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,2,7,9⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,7,8,9⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨9,0,3,6,7⟩ (Bracket.fact (9,3,7) false)]

def tableRootpppmmmm : List SFact := conclusions (initial ++ pathRootpppmmmm) traceRootpppmmmm

theorem signsRootpppmmmm_checked :
    replaySigns inputRootpppmmmm (initial ++ pathRootpppmmmm) traceRootpppmmmm = some tableRootpppmmmm := by decide +kernel

theorem signsRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : AllHold (SFact.Holds V) tableRootpppmmmm :=
  S.stage_signs hp (inputRootpppmmmm_sound S hp) signsRootpppmmmm_checked

def seedsRootpppmmmm : List (Seed × ℚ) := [
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,6) false [5,7],(347/500)),
   (.cost (0,4,7) false [5],(279/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.floor (0,8,9) true,(43300213013/100000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,4,6) false .box,(19672243749/25000000000)),
   (.cap (1,6,9) true .box,(503254055297/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootpppmmmm : Array Endpoint := #[
   ]

theorem seedsRootpppmmmm_checked :
    (seedsRootpppmmmm.all (fun (b,v) => b.check inputRootpppmmmm tableRootpppmmmm ancestorsRootpppmmmm v)) = true := by decide +kernel

def stepsRootpppmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [26,19,7],⟨47,false,(60089/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [3,7,4,6,29],⟨56,true,(30451/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,4,6⟩)) [20,1,11,8,27],⟨49,true,(29087/200000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,3,4) [5,6,7] false)) [25],⟨23,true,(160799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,9⟩)) [31,30,3,8,26],⟨59,true,(104533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [24,32,9,12,8,13,28],⟨68,true,(139801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [6,33,21],⟨79,true,(290533/1000000)⟩⟩]

def recordsRootpppmmmm : Array Endpoint := recordsThrough seedsRootpppmmmm stepsRootpppmmmm 7

theorem recordsRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : RecordsHold A recordsRootpppmmmm := by
  have hsigns := signsRootpppmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmm_sound S hp) records_empty seedsRootpppmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmm stepsRootpppmmmm 7) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmm.drop 0).take 7) (by decide +kernel)
  exact h0

def factorsRootpppmmmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,9) true 14,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 12,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,6,8) false 15,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 16,[((-279/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,5,6) true 17,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 18,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) false 19,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,5) false 10,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 11,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,2,8) true 2,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,4,7) false 5,[((-279/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,5) false 3,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,4,6) false 4,[((-347/500),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,7) false 0,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,7,9) true 35,[((-290533/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) false 6,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 30,[((-30451/250000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 7,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,8) false 34,[((-139801/1000000),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,6,9) true 8,[((-347/500),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,7,8) true 22,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 23,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 24,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.relation (.quad (2,3,4,5) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,3]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.relation (.quad (2,6,9,5) [7] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,13]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (2,8,6,9) [7] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩]

def polynomialsRootpppmmmm : List Polynomial := factorsRootpppmmmm.map PhysicalFactor.polynomial

theorem factorsRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : ∀ p ∈ polynomialsRootpppmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmm_sound S hp) (signsRootpppmmmm_sound S hp) (recordsRootpppmmmm_sound S hp)
  decide +kernel

def midRootpppmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((66169/500000),(617011/1000000)),((105749/1000000),(599997/1000000)),((468331/1000000),(171459/200000)),((37733/200000),(18267/25000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(279103/500000)),((10571/100000),(290939/1000000)),((417837/500000),1)]

def boxRootpppmmmm : Box := [((528203/1000000),(428763/500000)),((35591/50000),(991/1250)),((132359/250000),(879759/1000000)),((46647/125000),(758457/1000000)),((79217/500000),(522239/1000000)),((35069/200000),(37309/62500)),((96793/125000),(790149/1000000)),((185239/500000),(218791/500000)),((97361/250000),(800027/1000000)),((295959/1000000),(693801/1000000)),((41061/50000),1),((23461/200000),(283633/1000000)),((10571/100000),(25323/100000)),((927879/1000000),1)]

def cutsRootpppmmmm : List Cut := [
   ⟨0,12,false,(290629/1000000)⟩,
   ⟨13,8,true,(317131/1000000)⟩,
   ⟨3,6,true,(468941/1000000)⟩,
   ⟨4,7,false,(363281/500000)⟩,
   ⟨21,9,false,(411547/500000)⟩,
   ⟨11,4,true,(66231/500000)⟩,
   ⟨15,5,true,(75199/500000)⟩,
   ⟨19,6,true,(713943/1000000)⟩,
   ⟨14,8,true,(319197/1000000)⟩,
   ⟨18,7,true,(215299/1000000)⟩,
   ⟨10,8,true,(38019/100000)⟩,
   ⟨12,3,false,(758457/1000000)⟩,
   ⟨12,6,true,(96793/125000)⟩,
   ⟨12,7,false,(218791/500000)⟩,
   ⟨16,5,true,(35069/200000)⟩,
   ⟨6,8,false,(104399/125000)⟩,
   ⟨20,8,false,(101473/125000)⟩,
   ⟨20,11,false,(179833/500000)⟩,
   ⟨23,4,false,(612619/1000000)⟩,
   ⟨24,4,false,(152799/250000)⟩,
   ⟨25,1,false,(991/1250)⟩,
   ⟨9,11,true,(23461/200000)⟩,
   ⟨8,0,false,(428763/500000)⟩,
   ⟨7,4,false,(522239/1000000)⟩,
   ⟨7,5,false,(37309/62500)⟩,
   ⟨2,7,true,(57927/250000)⟩,
   ⟨2,10,true,(726401/1000000)⟩,
   ⟨5,2,true,(132359/250000)⟩,
   ⟨5,10,true,(41061/50000)⟩,
   ⟨1,1,true,(35591/50000)⟩,
   ⟨1,6,false,(790149/1000000)⟩,
   ⟨1,7,true,(185239/500000)⟩,
   ⟨17,9,true,(295959/1000000)⟩,
   ⟨3,12,false,(25323/100000)⟩,
   ⟨21,8,false,(800027/1000000)⟩,
   ⟨21,9,false,(693801/1000000)⟩,
   ⟨22,11,false,(283633/1000000)⟩,
   ⟨11,4,true,(79217/500000)⟩,
   ⟨19,13,true,(927879/1000000)⟩,
   ⟨10,8,true,(97361/250000)⟩]

theorem midRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : midRootpppmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : boxRootpppmmmm.Holds x := by
  have hb := midRootpppmmmm_sound S hp
  have hf := factorsRootpppmmmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(428763/500000)),((35591/50000),(991/1250)),((132359/250000),(879759/1000000)),((46647/125000),(758457/1000000)),((66231/500000),(522239/1000000)),((35069/200000),(37309/62500)),((96793/125000),(790149/1000000)),((185239/500000),(218791/500000)),((38019/100000),(101473/125000)),((271159/1000000),(411547/500000)),((41061/50000),1),((23461/200000),(179833/500000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(428763/500000)),((35591/50000),(991/1250)),((132359/250000),(879759/1000000)),((46647/125000),(758457/1000000)),((79217/500000),(522239/1000000)),((35069/200000),(37309/62500)),((96793/125000),(790149/1000000)),((185239/500000),(218791/500000)),((97361/250000),(800027/1000000)),((295959/1000000),(693801/1000000)),((41061/50000),1),((23461/200000),(283633/1000000)),((10571/100000),(25323/100000)),((927879/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmm.drop 32).take 8) (by decide +kernel)
  exact b1

theorem terminalRootpppmmmm_checked : emptyBox polynomialsRootpppmmmm[12]! boxRootpppmmmm = true := by decide +kernel

theorem caseRootpppmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmm) : False :=
  by
  apply emptyBox_sound terminalRootpppmmmm_checked (boxRootpppmmmm_sound S hp)
  apply factorsRootpppmmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpppmmmm) (n := 12) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
