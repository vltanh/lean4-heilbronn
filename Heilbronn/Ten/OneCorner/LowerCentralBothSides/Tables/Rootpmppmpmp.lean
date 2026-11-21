module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmppmpm

/-! Exact signed and affine deductions for rootpmppmpmp. -/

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

def pathRootpmppmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (0,4,7) true]

def inputRootpmppmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(171459/200000)),((28147/50000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(148089/200000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : inputRootpmppmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp))) (boxRootpmppmpm_sound S (scope_sound (earlier := pathRootpmppmpm) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmppmpmp : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (1,3,5) false (-16566575503/500000000000),
   .box (1,4,5) false (-134250851597/1000000000000),
   .box (1,5,6) true (60480978237/1000000000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,6),[],2,Bracket.fact (5,6,2) false⟩,
   .extreme 8 3 true ⟨(1,5,6),[],3,Bracket.fact (5,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 2 8 true ⟨(5,6,9),[],8,Bracket.fact (5,6,8) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (130235242071/200000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmppmpmp : List SFact := conclusions (initial ++ pathRootpmppmpmp) traceRootpmppmpmp

theorem signsRootpmppmpmp_checked :
    replaySigns inputRootpmppmpmp (initial ++ pathRootpmppmpmp) traceRootpmppmpmp = some tableRootpmppmpmp := by decide +kernel

theorem signsRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : AllHold (SFact.Holds V) tableRootpmppmpmp :=
  S.stage_signs hp (inputRootpmppmpmp_sound S hp) signsRootpmppmpmp_checked

def seedsRootpmppmpmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 2,(156869/1000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 3,(444837/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 4,(7339/40000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 5,(37697/250000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 6,(218287/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 7,(124879/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 9,(12089/15625)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(130235242071/200000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,7) true .box,(10174047647/15625000000)),
   (.cap (0,6,8) false .box,(828089713881/1000000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 10,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,6,8) false .box,(70405839627/125000000000)),
   (.cap (3,4,9) true .box,(43627208879/100000000000))]

def ancestorsRootpmppmpmp : Array Endpoint := #[
   recordAt recordsGlobalFinal 135,
   recordAt recordsGlobalFinal 141,
   recordAt recordsGlobalFinal 124,
   recordAt recordsGlobalFinal 143,
   recordAt recordsGlobalFinal 123,
   recordAt recordsGlobalFinal 126,
   recordAt recordsGlobalFinal 129,
   recordAt recordsGlobalFinal 130,
   recordAt recordsGlobalFinal 136,
   recordAt recordsGlobalFinal 120,
   recordAt recordsRootpmppmpm 22]

theorem seedsRootpmppmpmp_checked :
    (seedsRootpmppmpmp.all (fun (b,v) => b.check inputRootpmppmpmp tableRootpmppmpmp ancestorsRootpmppmpmp v)) = true := by decide +kernel

theorem ancestorsRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : RecordsHold A ancestorsRootpmppmpmp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 135
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 141
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 124
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 143
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 123
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 126
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 129
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 130
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 120
  · exact S.area_record (recordsRootpmppmpm_sound S (scope_sound (earlier := pathRootpmppmpm) (later := pathRootpmppmpmp) (by decide +kernel) hp)) 22

def stepsRootpmppmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [20,6,1],⟨12,true,(305327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [28,15,2],⟨14,true,(144079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [48,31,17],⟨17,false,(284107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [34,6,12],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [40,0,25,11,59],⟨36,true,(26467/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [36,30,42,23,60],⟨249,true,(53303/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [18,15,26,5,21,11,47],⟨237,true,(133969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [35,65,27,5,22,11,56],⟨48,true,(212257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,71,32,5,22,15,47],⟨278,true,(2187/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 4 7)) [5,26,15,18,8,24,46],⟨247,true,(1459/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [64,41,67,29,0,37,56],⟨48,true,(221563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [72,21,32],⟨128,true,(5907/20000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [67],⟨12,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [21,0,26,76,56],⟨17,true,(108231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,74,32,5,75,15,47],⟨278,true,(56217/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 2 3 4)) [18,15,33,77,24,8,57],⟨37,true,(6121/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [76,41,67,29,0,37,56],⟨48,true,(222279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [76,43,18,17,67,31,46],⟨267,true,(23077/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [31,77,17],⟨16,true,(294231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [81,21,31],⟨126,true,(60277/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [78,21,32],⟨128,true,(149217/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,80,32,5,84,15,47],⟨278,true,(112891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [85,21,32],⟨128,true,(298891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,80,32,5,86,15,47],⟨278,true,(56473/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [87,21,32],⟨128,true,(149473/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,80,32,5,88,15,47],⟨278,true,(112953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [89,21,32],⟨128,true,(298953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 7 8)) [21,80,32,5,90,15,47],⟨278,true,(56477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 8)) [68,90,44,76,13,83,56],⟨68,true,(160543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [91,21,32],⟨128,true,(149477/500000)⟩⟩]

def recordsRootpmppmpmp : Array Endpoint := recordsThrough seedsRootpmppmpmp stepsRootpmppmpmp 30

theorem recordsRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : RecordsHold A recordsRootpmppmpmp := by
  have hsigns := signsRootpmppmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmppmpmp_sound S hp) (ancestorsRootpmppmpmp_sound S hp) seedsRootpmppmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmppmpmp stepsRootpmppmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmppmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmppmpmp stepsRootpmppmpmp 30) :=
    S.run_area hsigns h0 (ss := (stepsRootpmppmpmp.drop 24).take 6) (by decide +kernel)
  exact h1

def factorsRootpmppmpmp : List PhysicalFactor := [
   ⟨.quadArea (7,0,2,3) false (.original (.scalar 51)) [5] 8 79 70 67,[((-41648148751/1000000000000),[]),((14497/31250),[1,2]),((-14497/31250),[1,9]),((-130235242071/200000000000),[2,8]),((130235242071/200000000000),[9])]⟩,
   ⟨.endpoint (2,6,8) false 62,[((70405839627/125000000000),[]),(1,[1,7]),((-1),[1,11]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (3,4,9) true 63,[((-56372791121/100000000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,4) true 59,[((-2936004339/6250000000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,4,8) false 61,[((5270749661/6250000000),[]),((-1),[0,3]),(1,[0,10]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 35,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 39,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,4,8) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (1,2,3) true 18,[((-234880380347/500000000000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,7) true 21,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 23,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,6) true 25,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,7,8) true 32,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,9) true 14,[((-444837/1000000),[]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (0,3,5) false 12,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) true 15,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 82,[((-294231/1000000),[]),(1,[0,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,8,3,1,0) true true (.original (.scalar 45)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((9671190683/12500000000),[1,11])]⟩,
   ⟨.relation (.quad (0,3,4,1) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,2,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[1,5]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (7,1,0,2) false (.original (.scalar 66)) [5] (.opposite [5] [5] 12),[((273893/500000),[0,1]),((-273893/500000),[0,8]),((284107/500000),[1,9])]⟩,
   ⟨.quadSupport (0,2,8,1) false (.original (.scalar 52)) [5,7] (.opposite [7] [7] 12),[((-87/125),[0,1]),((279/250),[0,10])]⟩,
   ⟨.quadSupport (2,3,7,0) true (.original (.scalar 49)) [5] (.opposite [5] [] (149/20)),[((80844375201/1000000000000),[1,2]),((-80844375201/1000000000000),[1,9]),((-773694375201/1000000000000),[2,8]),((773694375201/1000000000000),[9])]⟩,
   ⟨.quadSupport (3,7,0,2) false (.original (.scalar 54)) [5] (.opposite [5] [5] 12),[((10174047647/15625000000),[1,2]),((7263452353/15625000000),[1,9]),((7263452353/15625000000),[2,8]),((-7263452353/15625000000),[9])]⟩,
   ⟨.quadSupport (0,2,4,7) false (.original (.scalar 50)) [5] (.standard 0),[((340039/1000000),[1,9]),((2697/5000),[3,9]),((-2697/5000),[8])]⟩,
   ⟨.quadSupport (0,2,4,7) true (.original (.scalar 51)) [5] (.standard 0),[((130235242071/200000000000),[1]),((-2697/5000),[1,9]),((2697/5000),[3,9]),((-2697/5000),[8])]⟩,
   ⟨.quadSupport (9,0,2,4) false (.original (.scalar 53)) [5] (.opposite [] [5] (149/20)),[((13857/20000),[1]),((-13857/20000),[1,13]),((879439/1000000),[3,13]),((-879439/1000000),[12])]⟩,
   ⟨.quadSupport (8,6,0,2) false (.original (.scalar 55)) [5] (.opposite [] [5] (149/20)),[((-135239713881/1000000000000),[1,7]),((828089713881/1000000000000),[1,11]),((-135239713881/1000000000000),[6,11]),((135239713881/1000000000000),[7,10])]⟩,
   ⟨.quadSupport (9,1,2,4) false (.original (.scalar 58)) [7] (.opposite [] [7] (149/20)),[((37356923331/1000000000000),[0,3]),((-37356923331/1000000000000),[0,12]),((13857/20000),[1]),((-13857/20000),[1,13]),((655493076669/1000000000000),[3,13]),((-655493076669/1000000000000),[12])]⟩]

def polynomialsRootpmppmpmp : List Polynomial := factorsRootpmppmpmp.map PhysicalFactor.polynomial

theorem factorsRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : ∀ p ∈ polynomialsRootpmppmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmppmpmp_sound S hp) (signsRootpmppmpmp_sound S hp) (recordsRootpmppmpmp_sound S hp)
  decide +kernel

def midRootpmppmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(171459/200000)),((28147/50000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(148089/200000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmppmpmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((83611/250000),(171459/200000)),((70529/125000),(430813/500000)),((3022/15625),(110211/200000)),((32567/100000),(366173/500000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmppmpmp : List Cut := [
   ⟨21,6,true,(83611/250000)⟩,
   ⟨8,8,false,(325967/500000)⟩,
   ⟨13,7,true,(70529/125000)⟩,
   ⟨14,9,false,(735289/1000000)⟩,
   ⟨18,5,false,(449821/1000000)⟩,
   ⟨19,3,true,(389517/1000000)⟩,
   ⟨19,8,false,(553643/1000000)⟩,
   ⟨19,9,true,(32567/100000)⟩,
   ⟨27,3,true,(46171/100000)⟩,
   ⟨30,11,false,(149603/250000)⟩,
   ⟨6,1,true,(46171/100000)⟩,
   ⟨14,9,false,(366173/500000)⟩,
   ⟨19,8,false,(110211/200000)⟩]

theorem midRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : midRootpmppmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmppmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmppmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmppmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : boxRootpmppmpmp.Holds x := by
  have hb := midRootpmppmpmp_sound S hp
  have hf := factorsRootpmppmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((83611/250000),(171459/200000)),((70529/125000),(430813/500000)),((3022/15625),(110211/200000)),((32567/100000),(366173/500000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmppmpmp.drop 0).take 13) (by decide +kernel)
  exact b0

def combinationRootpmppmpmp : Combination := ⟨[.coordinate 2 true,.coordinate 10 false,.coordinate 0 true,.coordinate 8 true,.coordinate 12 false,.coordinate 1 true,.coordinate 3 true,.coordinate 13 false,.coordinate 11 true,.physical 23,.coordinate 12 true,.coordinate 11 false,.physical 24,.coordinate 8 false,.coordinate 9 true,.coordinate 13 true,.coordinate 1 false,.coordinate 9 false,.coordinate 3 false,.coordinate 0 false,.coordinate 4 true,.coordinate 5 true,.coordinate 2 false,.physical 22,.coordinate 10 true,.physical 15,.physical 17,.physical 20,.physical 7,.physical 10,.physical 12,.physical 9,.physical 4,.physical 2,.physical 3,.physical 16,.physical 1,.physical 11,.physical 8,.physical 14,.physical 18,.physical 19,.physical 31,.physical 32,.physical 26,.physical 33,.physical 34,.physical 0,.physical 35,.physical 36,.physical 37,.physical 38,.physical 39,.physical 28,.physical 29,.physical 30,.physical 5,.physical 6,.physical 25],
   [(35,[0,1]),
    (849,[1,2,3]),
    (560,[1,2,4]),
    (62,[5,6,7]),
    (30,[5,8,9]),
    (227,[5,10,11]),
    (50,[5,10,12]),
    (64,[5,7,13]),
    (286,[1,5,7]),
    (95,[0,1,6]),
    (270,[0,1,3]),
    (9,[0,3,11]),
    (9,[0,1,14]),
    (112,[0,1,8]),
    (80,[0,1,15]),
    (9,[0,16,17]),
    (87,[0,7,16]),
    (1,[0,17,18]),
    (5,[0,7,13]),
    (50,[0,1,4]),
    (23,[6,6,7]),
    (53,[6,8,9]),
    (12,[6,7,19]),
    (158,[1,6,7]),
    (32,[11,12,20]),
    (37,[11,16,21]),
    (161,[3,8,9]),
    (452,[3,16,19]),
    (81,[3,18,22]),
    (562,[1,3,7]),
    (250,[3,12,23]),
    (46,[10,11,14]),
    (740,[14,16,18]),
    (29,[9,14,16]),
    (71,[14,18,23]),
    (183,[9,14,18]),
    (171,[1,7,14]),
    (17,[7,8,24]),
    (112,[7,19,24]),
    (91,[7,13,24]),
    (60,[8,8,16]),
    (69,[8,8,18]),
    (143,[8,10,19]),
    (103,[8,10,18]),
    (125,[8,10,17]),
    (60,[8,12,16]),
    (53,[8,12,18]),
    (97,[10,10,19]),
    (213,[10,10,11]),
    (107,[10,16,19]),
    (200,[10,18,19]),
    (131,[10,16,17]),
    (29,[10,22,23]),
    (176,[9,10,17]),
    (213,[1,7,10]),
    (17,[10,11,11]),
    (67,[10,11,12]),
    (64,[15,16,23]),
    (67,[15,22,23]),
    (58,[1,9,15]),
    (25,[7,15,23]),
    (112,[7,16,19]),
    (85,[1,18,19]),
    (151,[1,13,19]),
    (92,[7,13,19]),
    (1,[4,7,19]),
    (49,[16,22,23]),
    (76,[7,16,18]),
    (456,[1,16,17]),
    (188,[7,16,17]),
    (4,[9,22,23]),
    (54,[1,17,18]),
    (213,[4,7,18]),
    (139,[7,9,18]),
    (652,[1,4,17]),
    (314,[11,17,23]),
    (71,[7,25]),
    (52,[9,25]),
    (65,[23,26]),
    (97,[10,27]),
    (81,[28]),
    (135,[6,28]),
    (18,[14,28]),
    (60,[8,28]),
    (12,[15,28]),
    (183,[19,28]),
    (291,[13,28]),
    (209,[4,28]),
    (436,[1,29]),
    (195,[17,30]),
    (67,[0,31]),
    (69,[8,31]),
    (55,[4,31]),
    (51,[7,32]),
    (65,[23,33]),
    (198,[1,34]),
    (69,[11,35]),
    (16,[7,36]),
    (705,[37]),
    (9,[0,37]),
    (1000,[24,37]),
    (429,[15,37]),
    (161,[11,37]),
    (372,[4,37]),
    (166,[2,38]),
    (64,[5,38]),
    (372,[6,38]),
    (92,[24,38]),
    (171,[8,38]),
    (679,[39]),
    (452,[5,39]),
    (9,[0,39]),
    (171,[15,39]),
    (560,[4,39]),
    (32,[11,40]),
    (11,[41]),
    (204,[0,41]),
    (54,[24,41]),
    (314,[8,41]),
    (262,[16,41]),
    (71,[18,41]),
    (372,[4,41]),
    (183,[9,41]),
    (83,[23,42]),
    (4,[23,43]),
    (23,[23,44]),
    (36,[23,45]),
    (12,[7,46]),
    (19,[23,47]),
    (279,[7,48]),
    (101,[7,49]),
    (6,[7,50]),
    (115,[7,51]),
    (30,[7,52]),
    (32,[11,53]),
    (205,[14,54]),
    (68,[8,54]),
    (529,[16,54]),
    (200,[18,54]),
    (189,[13,54]),
    (107,[2,55]),
    (436,[5,55]),
    (158,[6,55]),
    (560,[3,55]),
    (213,[10,55]),
    (17,[11,55]),
    (67,[12,55]),
    (66,[23,56]),
    (375,[15,57]),
    (170,[22,57]),
    (23,[18,57]),
    (205,[13,57]),
    (106,[23,58])]⟩

theorem terminalRootpmppmpmp_checked : combinationRootpmppmpmp.check polynomialsRootpmppmpmp boxRootpmppmpmp = true := by decide +kernel

theorem caseRootpmppmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmppmpmp) : False :=
  Combination.false_of_check (boxRootpmppmpmp_sound S hp) (factorsRootpmppmpmp_sound S hp) terminalRootpmppmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
