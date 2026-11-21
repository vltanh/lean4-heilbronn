module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmpmm

/-! Exact signed and affine deductions for rootpmmpmmpmmm. -/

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

def pathRootpmmpmmpmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) true,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,6) false]

def inputRootpmmpmmpmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : inputRootpmmpmmpmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))) (boxRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmpmmm : List SignStep := [
   .box (0,5,9) true (804337597/50000000000),
   .box (0,6,9) true (-3998209733/250000000000),
   .box (1,3,5) false (-18689575503/500000000000),
   .box (1,4,5) false (-135835356893/1000000000000),
   .box (3,5,9) false (-149704411089/1000000000000),
   .box (3,7,9) false (3230013343/40000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (78810715911/1000000000000),
   .extreme 8 3 true ⟨(0,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .extreme 9 1 true ⟨(3,6,7),[],1,Bracket.fact (7,3,1) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (646641822871/1000000000000) .box,
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨5,1,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmmpmmpmmm : List SFact := conclusions (initial ++ pathRootpmmpmmpmmm) traceRootpmmpmmpmmm

theorem signsRootpmmpmmpmmm_checked :
    replaySigns inputRootpmmpmmpmmm (initial ++ pathRootpmmpmmpmmm) traceRootpmmpmmpmmm = some tableRootpmmpmmpmmm := by decide +kernel

theorem signsRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : AllHold (SFact.Holds V) tableRootpmmpmmpmmm :=
  S.stage_signs hp (inputRootpmmpmmpmmm_sound S hp) signsRootpmmpmmpmmm_checked

def seedsRootpmmpmmpmmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.ancestor ⟨126,true,(64659/200000)⟩ 1,(64659/200000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(33609/100000)⟩ 2,(33609/100000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [7],(279/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(64659/200000)⟩ 4,(64659/200000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨249,true,(4741/31250)⟩ 5,(4741/31250)),
   (.cost (2,5,7) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 6,(123477/1000000)),
   (.ancestor ⟨278,true,(15009/100000)⟩ 7,(15009/100000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 8,(59437/500000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨17,false,(411079/1000000)⟩ 9,(411079/1000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,5) false .box,(774010774087/1000000000000)),
   (.cap (1,5,8) true .box,(44618076571/62500000000))]

def ancestorsRootpmmpmmpmmm : Array Endpoint := #[
   ⟨49,true,(7339/40000)⟩,
   ⟨126,true,(64659/200000)⟩,
   ⟨128,true,(33609/100000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨237,true,(64659/200000)⟩,
   ⟨249,true,(4741/31250)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨278,true,(15009/100000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨17,false,(411079/1000000)⟩]

theorem seedsRootpmmpmmpmmm_checked :
    (seedsRootpmmpmmpmmm.all (fun (b,v) => b.check inputRootpmmpmmpmmm tableRootpmmpmmpmmm ancestorsRootpmmpmmpmmm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue0 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue1 :
    recordAt recordsRootpmmpmmpmm 121 = (⟨126,true,(64659/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue2 :
    recordAt recordsRootpmmpmmpmm 122 = (⟨128,true,(33609/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue4 :
    recordAt recordsRootpmmpmmpmm 123 = (⟨237,true,(64659/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue5 :
    recordAt recordsRootpmmpmmpmm 29 = (⟨249,true,(4741/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue6 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue7 :
    recordAt recordsRootpmmpmmpmm 120 = (⟨278,true,(15009/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue8 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmpmmmValue9 :
    recordAt recordsRootpmmpmmpmm 77 = (⟨17,false,(411079/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : RecordsHold A ancestorsRootpmmpmmpmmm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 123)
  · change (⟨126,true,(64659/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue1 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 121)
  · change (⟨128,true,(33609/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue2 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 122)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 137)
  · change (⟨237,true,(64659/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue4 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 123)
  · change (⟨249,true,(4741/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue5 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 29)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 132)
  · change (⟨278,true,(15009/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue7 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 120)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 140)
  · change (⟨17,false,(411079/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmpmmmValue9 ▸ (S.area_record (recordsRootpmmpmmpmm_sound S (scope_sound (earlier := pathRootpmmpmmpmm) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp)) 77)

def stepsRootpmmpmmpmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [32,17,4],⟨26,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [17,0,6,4,32],⟨136,true,(146911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [19,1,33],⟨38,true,(367/1000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [1],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [36,17,40,7,42,1],⟨26,true,(65679/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [6,32,42],⟨13,true,(122861/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,6))) [7,39,42],⟨16,true,(537/1250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [8,42,29],⟨27,true,(375921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [9,42,30],⟨28,true,(15033/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [9,33,42],⟨18,true,(61009/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [33,42,30],⟨128,false,(1893/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [34,42,31],⟨129,false,(586137/1000000)⟩⟩,
   ⟨.support (.quad (1,2,8,3) [6,7] true (.standard 1)) [6,49],⟨138,true,(199209/1000000)⟩⟩,
   ⟨.support (.pentagon (0,7,3,8,2) false) [46,33],⟨78,true,(221583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [32,17,4,43,44,6],⟨136,true,(157261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,0,1,true⟩) [49,23,15,8,42,48],⟨17,true,(200211/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [1,14,17,54,4,8,39],⟨137,true,(156221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 7 9)) [21,10,28,6,22,55,37],⟨279,true,(491/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [56,8,16],⟨129,true,(247/800)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [57,34,42],⟨19,true,(123311/1000000)⟩⟩]

def recordsRootpmmpmmpmmm : Array Endpoint := recordsThrough seedsRootpmmpmmpmmm stepsRootpmmpmmpmmm 20

theorem recordsRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : RecordsHold A recordsRootpmmpmmpmmm := by
  have hsigns := signsRootpmmpmmpmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmpmmm_sound S hp) (ancestorsRootpmmpmmpmmm_sound S hp) seedsRootpmmpmmpmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmpmmm stepsRootpmmpmmpmmm 20) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmpmmm.drop 0).take 20) (by decide +kernel)
  exact h0

def factorsRootpmmpmmpmmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,8,1),7,4,9,false⟩,30,15,54,52,5,27,11⟩,[((-16970919/500000000),[]),((221583/1000000),[0,3]),((-221583/1000000),[0,12]),((-10997/12500),[3,9]),((200211/1000000),[3,11]),((182483/500000),[3,13]),((10997/12500),[8]),((-10997/12500),[8,13]),((10997/12500),[9,12]),((-200211/1000000),[10]),((200211/1000000),[10,13]),((-200211/1000000),[11,12]),((-182483/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,0,3,true⟩,32,17,4,43,0,1,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,6]),((-773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,1,3,true⟩,32,17,4,43,44,6,0⟩,[((587694375201/1000000000000),[0]),((93/1000),[0,1]),((-773694375201/1000000000000),[0,6]),((-93/1000),[1,2]),((773694375201/1000000000000),[2,6]),((-773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,4,9,false⟩,32,17,4,43,5,20,25⟩,[((-352509841893693/1000000000000000),[]),((-93/1000),[1]),((93/1000),[1,13]),((65679/200000),[2,3]),((-65679/200000),[2,12]),((-773694375201/1000000000000),[3,7]),((259299375201/1000000000000),[3,13]),((773694375201/1000000000000),[6]),((-773694375201/1000000000000),[6,13]),((773694375201/1000000000000),[7,12]),((-259299375201/1000000000000),[12]),((65679/200000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,36,17,53,7,42,0,1⟩,[((-93/1000),[0,1]),((-64659/200000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,1,true⟩,36,18,55,8,0,42,44⟩,[((-93/1000),[0]),((-156221/1000000),[0,1]),((219939895383/250000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,1,2,false⟩,36,18,55,8,0,0,6⟩,[((-93/1000),[0]),((-196689895383/250000000000),[0,1]),((219939895383/250000000000),[0,8]),((-93/1000),[1,2]),((219939895383/250000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,8),7,0,1,true⟩,49,23,15,8,0,42,48⟩,[((-93/1000),[0,1]),((1893/3125),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(1,2,8),7,1,3,true⟩,49,23,15,8,0,6,51⟩,[((5247/12500),[0]),((93/1000),[0,1]),((-1893/3125),[0,8]),((93/1000),[0,10]),((-93/1000),[1,2]),((1893/3125),[2,8]),((-93/1000),[2,10]),((-1893/3125),[9]),((93/1000),[11])]⟩,
   ⟨.endpoint (0,1,7) false 29,[((411079/1000000),[]),((-1),[0,8])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 19,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,7) false 21,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (3,4,8) true 24,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 25,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,6,8) true 26,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,7) true 8,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 9,[((-33609/100000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 57,[((-247/800),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 7,[((-64659/200000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,9) true 10,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 53,[((-157261/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 11,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 15,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,5,7) true 12,[((-93/1000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,9) true 13,[((-279/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,2,3) true 1,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 46,[((-375921/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 47,[((-15033/100000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 2,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 43,[((-65679/200000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 41,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 3,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) false 4,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,2) false 42,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 54,[((-200211/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 58,[((-123311/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 45,[((-537/1250),[]),(1,[0,6])]⟩,
   ⟨.endpoint (5,7,9) false 28,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,5,2,6) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,6]),((-1),[1,5]),(1,[1,7])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),35,1⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,1,5,2) [7] true (.standard 0),(1,2,8),(1,5,8),(2,5,8),true,true,false,(2697/5000),9,38⟩,[((-1499568935474739/6250000000000000),[]),((-10905576571/62500000000),[0,1]),((-33609/100000),[0,4]),((31911201571/62500000000),[0,10]),((-2697/5000),[1,5]),((44618076571/62500000000),[1,11]),((-20331/100000),[4,11]),((20331/100000),[5,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.standard 0),(1,2,9),(1,2,6),(1,6,9),true,true,true,(2697/5000),50,7⟩,[((-37899032283/200000000000),[]),((-23127/62500),[0,1]),((46737/1000000),[0,6]),((64659/200000),[0,12]),((586137/1000000),[1,7]),((-43221/200000),[1,13]),((2697/5000),[6,13]),((-2697/5000),[7,12])]⟩]

def polynomialsRootpmmpmmpmmm : List Polynomial := factorsRootpmmpmmpmmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : ∀ p ∈ polynomialsRootpmmpmmpmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmpmmm_sound S hp) (signsRootpmmpmmpmmm_sound S hp) (recordsRootpmmpmmpmmm_sound S hp)
  decide +kernel

def midRootpmmpmmpmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((84371/200000),(171459/200000)),((2819/12500),(738899/1000000)),((3022/15625),(561747/1000000)),((327399/1000000),(735289/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmpmmm : Box := [((838793/1000000),(846971/1000000)),((824267/1000000),(846971/1000000)),((838793/1000000),(846971/1000000)),((81133/100000),(846971/1000000)),((574363/1000000),(599141/1000000)),((342/3125),(138683/1000000)),((72849/125000),(170429/200000)),((396909/1000000),(126227/200000)),((163549/500000),(350761/1000000)),((556883/1000000),(588947/1000000)),((198247/200000),1),((252737/1000000),(342461/1000000)),((245053/1000000),(280501/1000000)),((31019/31250),1)]

def cutsRootpmmpmmpmmm : List Cut := [
   ⟨29,11,true,(85469/500000)⟩,
   ⟨27,1,true,(197213/250000)⟩,
   ⟨27,2,true,(789139/1000000)⟩,
   ⟨35,0,true,(789139/1000000)⟩,
   ⟨32,11,false,(512759/1000000)⟩,
   ⟨37,12,true,(35041/250000)⟩,
   ⟨12,1,false,(868797/1000000)⟩,
   ⟨12,10,true,(935589/1000000)⟩,
   ⟨12,11,false,(43931/100000)⟩,
   ⟨18,11,true,(23821/125000)⟩,
   ⟨19,12,true,(159103/1000000)⟩,
   ⟨14,3,false,(876297/1000000)⟩,
   ⟨21,13,true,(909341/1000000)⟩,
   ⟨23,0,false,(108791/125000)⟩,
   ⟨23,3,true,(600151/1000000)⟩,
   ⟨23,12,false,(435249/1000000)⟩,
   ⟨23,13,true,(933551/1000000)⟩,
   ⟨30,5,true,(26761/250000)⟩,
   ⟨26,5,false,(89409/200000)⟩,
   ⟨26,12,true,(54573/250000)⟩,
   ⟨31,7,true,(94497/250000)⟩,
   ⟨38,6,true,(493607/1000000)⟩,
   ⟨28,9,true,(432691/1000000)⟩,
   ⟨36,8,true,(5751/25000)⟩,
   ⟨9,8,false,(520921/1000000)⟩,
   ⟨22,7,false,(721153/1000000)⟩,
   ⟨33,4,true,(28423/125000)⟩,
   ⟨39,8,false,(229587/500000)⟩,
   ⟨24,9,false,(678177/1000000)⟩,
   ⟨34,6,true,(1673/3125)⟩,
   ⟨34,7,false,(661213/1000000)⟩,
   ⟨42,2,false,(108791/125000)⟩,
   ⟨40,3,false,(868797/1000000)⟩,
   ⟨44,2,true,(10301/12500)⟩,
   ⟨44,10,true,(951893/1000000)⟩,
   ⟨10,0,true,(10301/12500)⟩,
   ⟨0,9,false,(337361/500000)⟩,
   ⟨4,7,true,(389947/1000000)⟩,
   ⟨5,8,true,(245789/1000000)⟩,
   ⟨6,8,true,(248683/1000000)⟩,
   ⟨6,9,true,(454831/1000000)⟩,
   ⟨7,8,true,(267249/1000000)⟩,
   ⟨8,9,false,(671447/1000000)⟩,
   ⟨27,1,true,(3987/5000)⟩,
   ⟨12,1,false,(215797/250000)⟩,
   ⟨12,11,false,(12853/31250)⟩,
   ⟨18,11,true,(200353/1000000)⟩,
   ⟨15,12,false,(194853/500000)⟩,
   ⟨21,13,true,(472141/500000)⟩,
   ⟨23,0,false,(171407/200000)⟩,
   ⟨23,3,true,(746941/1000000)⟩,
   ⟨23,12,false,(85037/250000)⟩,
   ⟨23,13,true,(39013/40000)⟩,
   ⟨30,5,true,(5387/50000)⟩,
   ⟨26,5,false,(322959/1000000)⟩,
   ⟨26,12,true,(237953/1000000)⟩,
   ⟨20,6,true,(34369/62500)⟩,
   ⟨17,9,true,(466171/1000000)⟩,
   ⟨33,4,true,(28831/125000)⟩,
   ⟨39,4,true,(78503/200000)⟩,
   ⟨39,8,false,(84217/200000)⟩,
   ⟨24,9,false,(40307/62500)⟩,
   ⟨34,6,true,(277451/500000)⟩,
   ⟨34,7,false,(81641/125000)⟩,
   ⟨42,2,false,(171407/200000)⟩,
   ⟨40,3,false,(215797/250000)⟩,
   ⟨41,1,false,(171407/200000)⟩,
   ⟨44,2,true,(415707/500000)⟩,
   ⟨44,10,true,(972897/1000000)⟩,
   ⟨10,0,true,(415707/500000)⟩,
   ⟨11,3,false,(171407/200000)⟩,
   ⟨1,7,false,(326293/500000)⟩,
   ⟨2,7,false,(651047/1000000)⟩,
   ⟨3,7,false,(650551/1000000)⟩,
   ⟨4,7,true,(196709/500000)⟩,
   ⟨6,8,true,(142291/500000)⟩,
   ⟨6,9,true,(502587/1000000)⟩,
   ⟨27,1,true,(101221/125000)⟩,
   ⟨12,11,false,(368159/1000000)⟩,
   ⟨18,11,true,(53427/250000)⟩,
   ⟨15,2,false,(213869/250000)⟩,
   ⟨15,3,true,(30141/40000)⟩,
   ⟨15,12,false,(326313/1000000)⟩,
   ⟨23,0,false,(424889/500000)⟩,
   ⟨23,3,true,(987/1250)⟩,
   ⟨23,12,false,(76347/250000)⟩,
   ⟨23,13,true,(197347/200000)⟩,
   ⟨30,5,true,(108513/1000000)⟩,
   ⟨26,5,false,(258437/1000000)⟩,
   ⟨26,12,true,(242053/1000000)⟩,
   ⟨16,6,false,(53443/62500)⟩,
   ⟨20,6,true,(565003/1000000)⟩,
   ⟨17,8,true,(4586/15625)⟩,
   ⟨17,9,true,(1606/3125)⟩,
   ⟨39,4,true,(237459/500000)⟩,
   ⟨39,8,false,(4803/12500)⟩,
   ⟨24,9,false,(615421/1000000)⟩,
   ⟨34,6,true,(568593/1000000)⟩,
   ⟨34,7,false,(159627/250000)⟩,
   ⟨42,2,false,(424889/500000)⟩,
   ⟨41,1,false,(424889/500000)⟩,
   ⟨44,1,true,(204027/250000)⟩,
   ⟨44,2,true,(167327/200000)⟩,
   ⟨44,10,true,(492983/500000)⟩,
   ⟨46,6,true,(142587/250000)⟩,
   ⟨10,0,true,(167327/200000)⟩,
   ⟨11,3,false,(424889/500000)⟩,
   ⟨4,7,true,(24743/62500)⟩,
   ⟨6,8,true,(321497/1000000)⟩,
   ⟨6,9,true,(5511/10000)⟩,
   ⟨27,1,true,(816683/1000000)⟩,
   ⟨12,11,false,(342461/1000000)⟩,
   ⟨18,11,true,(13799/62500)⟩,
   ⟨15,3,true,(24833/31250)⟩,
   ⟨15,12,false,(292699/1000000)⟩,
   ⟨23,0,false,(846971/1000000)⟩,
   ⟨23,3,true,(81133/100000)⟩,
   ⟨23,12,false,(280501/1000000)⟩,
   ⟨23,13,true,(31019/31250)⟩,
   ⟨30,5,true,(342/3125)⟩,
   ⟨26,5,false,(201337/1000000)⟩,
   ⟨26,12,true,(245053/1000000)⟩,
   ⟨16,6,false,(170429/200000)⟩,
   ⟨20,6,true,(23193/40000)⟩,
   ⟨17,8,true,(163549/500000)⟩,
   ⟨17,9,true,(556883/1000000)⟩,
   ⟨39,4,true,(574363/1000000)⟩,
   ⟨39,8,false,(350761/1000000)⟩,
   ⟨39,9,false,(306521/500000)⟩,
   ⟨24,9,false,(588947/1000000)⟩,
   ⟨24,11,true,(48887/200000)⟩,
   ⟨34,7,false,(126227/200000)⟩,
   ⟨25,5,false,(82957/500000)⟩,
   ⟨13,1,true,(163869/200000)⟩,
   ⟨13,4,false,(599141/1000000)⟩,
   ⟨13,5,false,(138683/1000000)⟩,
   ⟨42,2,false,(846971/1000000)⟩,
   ⟨41,1,false,(846971/1000000)⟩,
   ⟨44,1,true,(824267/1000000)⟩,
   ⟨44,2,true,(838793/1000000)⟩,
   ⟨44,10,true,(198247/200000)⟩,
   ⟨43,6,true,(72849/125000)⟩,
   ⟨45,11,true,(252737/1000000)⟩,
   ⟨10,0,true,(838793/1000000)⟩,
   ⟨11,3,false,(846971/1000000)⟩,
   ⟨4,7,true,(396909/1000000)⟩]

theorem midRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : midRootpmmpmmpmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmpmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmpmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmpmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : boxRootpmmpmmpmmm.Holds x := by
  have hb := midRootpmmpmmpmmm_sound S hp
  have hf := factorsRootpmmpmmpmmm_sound S hp
  have b0 : Box.Holds [((789139/1000000),(108791/125000)),((197213/250000),(868797/1000000)),((789139/1000000),(108791/125000)),((600151/1000000),(876297/1000000)),((28423/125000),(617011/1000000)),((26761/250000),(89409/200000)),((1673/3125),(171459/200000)),((94497/250000),(661213/1000000)),((5751/25000),(229587/500000)),((432691/1000000),(678177/1000000)),((935589/1000000),1),((23821/125000),(43931/100000)),((54573/250000),(435249/1000000)),((933551/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmpmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((10301/12500),(171407/200000)),((3987/5000),(215797/250000)),((10301/12500),(108791/125000)),((746941/1000000),(868797/1000000)),((78503/200000),(617011/1000000)),((5387/50000),(322959/1000000)),((277451/500000),(171459/200000)),((389947/1000000),(81641/125000)),((267249/1000000),(84217/200000)),((466171/1000000),(40307/62500)),((951893/1000000),1),((200353/1000000),(12853/31250)),((237953/1000000),(85037/250000)),((39013/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmpmmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((415707/500000),(424889/500000)),((101221/125000),(171407/200000)),((415707/500000),(213869/250000)),((987/1250),(171407/200000)),((237459/500000),(617011/1000000)),((108513/1000000),(258437/1000000)),((565003/1000000),(53443/62500)),((196709/500000),(650551/1000000)),((4586/15625),(4803/12500)),((1606/3125),(40307/62500)),((972897/1000000),1),((53427/250000),(368159/1000000)),((242053/1000000),(76347/250000)),((197347/200000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmmpmmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((167327/200000),(846971/1000000)),((816683/1000000),(424889/500000)),((167327/200000),(424889/500000)),((81133/100000),(424889/500000)),((574363/1000000),(617011/1000000)),((342/3125),(201337/1000000)),((23193/40000),(170429/200000)),((24743/62500),(159627/250000)),((163549/500000),(350761/1000000)),((556883/1000000),(615421/1000000)),((492983/500000),1),((13799/62500),(342461/1000000)),((245053/1000000),(280501/1000000)),((31019/31250),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmmpmmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((838793/1000000),(846971/1000000)),((824267/1000000),(846971/1000000)),((838793/1000000),(846971/1000000)),((81133/100000),(846971/1000000)),((574363/1000000),(599141/1000000)),((342/3125),(138683/1000000)),((72849/125000),(170429/200000)),((396909/1000000),(126227/200000)),((163549/500000),(350761/1000000)),((556883/1000000),(588947/1000000)),((198247/200000),1),((252737/1000000),(342461/1000000)),((245053/1000000),(280501/1000000)),((31019/31250),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmpmmpmmm.drop 128).take 18) (by decide +kernel)
  exact b4

theorem terminalRootpmmpmmpmmm_checked : emptyBox polynomialsRootpmmpmmpmmm[6]! boxRootpmmpmmpmmm = true := by decide +kernel

theorem caseRootpmmpmmpmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmpmmm) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmmpmmm_checked (boxRootpmmpmmpmmm_sound S hp)
  apply factorsRootpmmpmmpmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmmpmmm) (n := 6) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
