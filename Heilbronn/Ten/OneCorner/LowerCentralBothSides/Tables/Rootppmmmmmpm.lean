module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmp

/-! Exact signed and affine deductions for rootppmmmmmpm. -/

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

def pathRootppmmmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) false]

def inputRootppmmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : inputRootppmmmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp))) (boxRootppmmmmmp_sound S (scope_sound (earlier := pathRootppmmmmmp) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmpm : List SignStep := [
   .box (0,6,9) true (4517942023/100000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,6,8),[],4,Bracket.fact (0,6,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (2,6,4) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (6,9,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[6],7,Bracket.fact (4,2,7) false⟩ true (155344511157/250000000000) .box,
   .capacity ⟨(3,4,8),[6],7,Bracket.fact (4,8,7) false⟩ true (259869507557/500000000000) .box,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true)]

def tableRootppmmmmmpm : List SFact := conclusions (initial ++ pathRootppmmmmmpm) traceRootppmmmmmpm

theorem signsRootppmmmmmpm_checked :
    replaySigns inputRootppmmmmmpm (initial ++ pathRootppmmmmmpm) traceRootppmmmmmpm = some tableRootppmmmmmpm := by decide +kernel

theorem signsRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : AllHold (SFact.Holds V) tableRootppmmmmmpm :=
  S.stage_signs hp (inputRootppmmmmmpm_sound S hp) signsRootppmmmmmpm_checked

def seedsRootppmmmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(124287750509/1000000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 0,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,7) true,(28367841103/250000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 2,(444837/1000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨79,true,(110967/1000000)⟩ 4,(110967/1000000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 5,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 7,(121583/1000000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,4,9) true [7],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 9,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [6],(279/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,6,9) true .box,(83112321249/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000))]

def ancestorsRootppmmmmmpm : Array Endpoint := #[
   ⟨23,true,(78889/500000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨79,true,(110967/1000000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨289,true,(18341/125000)⟩]

theorem seedsRootppmmmmmpm_checked :
    (seedsRootppmmmmmpm.all (fun (b,v) => b.check inputRootppmmmmmpm tableRootppmmmmmpm ancestorsRootppmmmmmpm v)) = true := by decide +kernel

private theorem ancestorRootppmmmmmpmValue0 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue2 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue4 :
    recordAt recordsRootppmmmmmp 13 = (⟨79,true,(110967/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue5 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue6 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue7 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmpmValue9 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : RecordsHold A ancestorsRootppmmmmmpm := by
  intro i hi
  have h : i < 10 := hi
  interval_cases i
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 144)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 124)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 143)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 123)
  · change (⟨79,true,(110967/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue4 ▸ (S.area_record (recordsRootppmmmmmp_sound S (scope_sound (earlier := pathRootppmmmmmp) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 13)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 121)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 137)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 134)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 136)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmpmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmpm) (by decide +kernel) hp)) 127)

def stepsRootppmmmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.six 4 6 0 3 8 9)) [12,47,17,40,13,46,62],⟨46,true,(131777/1000000)⟩⟩,
   ⟨.support (.pentagon (3,7,1,9,4) false) [41,61],⟨379,true,(70539/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [30],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [50,27,15,4,6,18,31],⟨237,true,(8607/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,1,2,true⟩) [53,40,63,11,0,55,65],⟨126,false,(737479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,2,8,false⟩) [53,40,63,11,10,32,35],⟨268,true,(95937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [54,48,16,15,10,68,39],⟨278,true,(24851/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [67,37,27,21,26,36,47],⟨479,true,(23291/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,0,2,true⟩) [57,40,33,31,51,52],⟨26,false,(73199/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,1,2,true⟩) [57,40,33,31,55,65],⟨126,false,(90541/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [58,64,38,66,0,1,5],⟨17,true,(1367/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,3,4,true⟩) [59,70,38,34,57,61],⟨347,false,(133197/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [74,45,43,40,32,35,69],⟨268,true,(49433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [60,46,44,40,66,34,69],⟨267,true,(51073/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [27,73,15],⟨16,true,(571/1600)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,70],⟨249,true,(60491/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,70,7,28,2,38,65],⟨79,true,(24893/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [50,27,15,73,49,71],⟨27,false,(133769/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [54,48,79,15,10,75,39],⟨278,true,(9989/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [72,76,27,21,26,78,47],⟨479,true,(29973/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [74,45,43,40,32,35,81],⟨268,true,(1979/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [60,46,44,40,66,34,81],⟨267,true,(102233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,82],⟨249,true,(76473/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,82,7,28,2,38,65],⟨79,true,(25159/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [54,48,86,15,10,83,39],⟨278,true,(12489/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [72,84,27,21,26,85,47],⟨479,true,(60167/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [74,45,43,40,32,35,87],⟨268,true,(49477/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [60,46,44,40,66,34,87],⟨267,true,(102237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,88],⟨249,true,(153167/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,6,9) 7)) [38,90,48],⟨269,true,(288237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,88,7,28,2,38,65],⟨79,true,(62983/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [54,48,93,15,10,89,39],⟨278,true,(49957/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [72,90,27,21,26,91,47],⟨479,true,(12039/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [74,45,43,40,32,35,94],⟨268,true,(19791/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,95],⟨249,true,(30639/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [72,90,27,21,26,97,47],⟨479,true,(60199/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,98],⟨249,true,(153199/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [72,90,27,21,26,99,47],⟨479,true,(120399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,38,100],⟨249,true,(306399/1000000)⟩⟩]

def recordsRootppmmmmmpm : Array Endpoint := recordsThrough seedsRootppmmmmmpm stepsRootppmmmmmpm 39

theorem recordsRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : RecordsHold A recordsRootppmmmmmpm := by
  have hsigns := signsRootppmmmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmpm_sound S hp) (ancestorsRootppmmmmmpm_sound S hp) seedsRootppmmmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmpm stepsRootppmmmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmmpm stepsRootppmmmmmpm 39) :=
    S.run_area hsigns h0 (ss := (stepsRootppmmmmmpm.drop 24).take 15) (by decide +kernel)
  exact h1

def factorsRootppmmmmmpm : List PhysicalFactor := [
   ⟨.quadArea (2,3,4,7) false (.original (.contact 3)) [6] 30 66 34 41,[((-25947/1000000),[]),((449/1000),[1]),((551/1000),[1,2]),((-1),[1,2,3]),(1,[1,3,9]),((-1),[1,9]),(1,[2,3,8]),((-551/1000),[2,8]),((-551/1000),[3,9]),((-449/1000),[8]),((551/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,2,8,false⟩,50,27,73,15,10,96,22⟩,[((-92381282439/2500000000000),[]),((93/1000),[0,1]),((-93/1000),[0,10]),((1367/8000),[1,7]),((-1885534623/2500000000),[1,9]),((993347123/2500000000),[1,11]),((1367/8000),[6,11]),((-1367/8000),[7,10]),((-1885534623/2500000000),[8,11]),((1885534623/2500000000),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,4,9,false⟩,50,27,73,15,14,47,26⟩,[((-92381282439/2500000000000),[]),((93/1000),[0,3]),((-93/1000),[0,12]),((1367/8000),[3,7]),((-1885534623/2500000000),[3,9]),((993347123/2500000000),[3,13]),((-1367/8000),[6]),((1367/8000),[6,13]),((-1367/8000),[7,12]),((1885534623/2500000000),[8]),((-1885534623/2500000000),[8,13]),((1885534623/2500000000),[9,12]),((-993347123/2500000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,2,4,false⟩,65,34,25,21,19,0,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((157/250),[1]),((-721/1000),[1,9]),((721/1000),[3,9]),((-721/1000),[8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,0,2,false⟩,74,45,43,40,6,7,9⟩,[((-1799854414462041/62500000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((133197/250000),[1,7]),((-93/1000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,2,8,false⟩,74,45,43,40,32,35,94⟩,[((-5900571/250000000),[]),((93/1000),[1]),((93/1000),[1,2]),((-133197/250000),[1,7]),((93/1000),[1,9]),((63447/250000),[1,11]),((-93/1000),[2,10]),((93/1000),[3,11]),((-133197/250000),[6,11]),((133197/250000),[7,10]),((93/1000),[8,11]),((-93/1000),[9,10]),((-93/1000),[10]),((93/1000),[11])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,1,9,true⟩,60,46,44,40,24,26,29⟩,[((-11194364202801/500000000000000),[]),((93/1000),[0]),((93/1000),[0,3]),((-259869507557/500000000000),[0,6]),((93/1000),[0,10]),((120369507557/500000000000),[0,12]),((93/1000),[2,12]),((-93/1000),[3,13]),((259869507557/500000000000),[6,13]),((-259869507557/500000000000),[7,12]),((-93/1000),[10,13]),((93/1000),[11,12]),((93/1000),[12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,2,4,true⟩,60,46,44,40,30,0,35⟩,[((-93/1000),[]),((-166869507557/500000000000),[1]),((-93/1000),[1,2]),((259869507557/500000000000),[1,7]),((-93/1000),[1,11]),((93/1000),[2,3]),((-259869507557/500000000000),[3,7]),((93/1000),[3,11]),((259869507557/500000000000),[6]),((-93/1000),[10])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,2,7,true⟩,60,46,44,40,66,34,94⟩,[((-11194364202801/500000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((259869507557/500000000000),[1,7]),((-120369507557/500000000000),[1,9]),((-93/1000),[1,11]),((93/1000),[2,8]),((-93/1000),[3,9]),((259869507557/500000000000),[6,9]),((-259869507557/500000000000),[7,8]),((93/1000),[8]),((93/1000),[8,11]),((-93/1000),[9]),((-93/1000),[9,10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 32,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 34,[((-93/1000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,9) true 101,[((-306399/1000000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) true 38,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 92,[((-288237/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 41,[((721/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,8) true 42,[((721/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,6) true 40,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 43,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,8) false 46,[((-93/1000),[]),((-1),[3,7]),(1,[3,11]),(1,[6]),((-1),[6,11]),(1,[7,10]),((-1),[10])]⟩,
   ⟨.endpoint (4,6,9) false 47,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 20,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 23,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 27,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 8,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,6) true 11,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 77,[((-571/1600),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,6,7) true 15,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,7,3,4) [6] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[2,3]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,7) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,13]),((-1),[8,13]),((-1),[9]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,1,7) [6] true (.standard 0),(3,4,7),(1,3,4),(1,3,7),true,true,false,(2697/5000),41,56⟩,[((2235128098959/12500000000000),[]),((651/2500),[0]),((279/1000),[0,3]),((-2697/5000),[0,8]),((-4359602079/12500000000),[2,3]),((7614602079/12500000000),[2,8]),((872102079/12500000000),[3,9]),((-872102079/12500000000),[8]),((-7614602079/12500000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),80,0⟩,[((-37321551/200000000),[]),((-70831/200000),[0,1]),((1023/1000),[0,8]),((279/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,7,2,8,3) true,(3,4,7),(3,4,8),(4,7,8),true,true,true,(1023/1000),74,42⟩,[((-89964963/250000000),[]),((52803/250000),[2,3]),((-93/125),[2,8]),((133197/250000),[2,10]),((279/1000),[3,9]),((-122553/250000),[3,11]),((-279/1000),[8]),((1023/1000),[8,11]),((93/125),[9]),((-1023/1000),[9,10]),((122553/250000),[10]),((-133197/250000),[11])]⟩]

def polynomialsRootppmmmmmpm : List Polynomial := factorsRootppmmmmmpm.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : ∀ p ∈ polynomialsRootppmmmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmpm_sound S hp) (signsRootppmmmmmpm_sound S hp) (recordsRootppmmmmmpm_sound S hp)
  decide +kernel

def midRootppmmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((247581/1000000),(430813/500000)),((235303/1000000),(857179/1000000)),((271159/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmpm : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((1737/15625),(76777/125000)),((1737/15625),(599997/1000000)),((530627/1000000),(171459/200000)),((351429/1000000),(430813/500000)),((277391/1000000),(140231/200000)),((271159/1000000),(17157/25000)),((356243/500000),1),((1737/15625),(466429/1000000)),((1737/15625),(399463/1000000)),((417837/500000),1)]

def cutsRootppmmmmmpm : List Cut := [
   ⟨16,3,false,(136841/200000)⟩,
   ⟨16,11,false,(489811/1000000)⟩,
   ⟨23,0,false,(839239/1000000)⟩,
   ⟨29,4,true,(55407/500000)⟩,
   ⟨30,6,true,(106309/250000)⟩,
   ⟨14,6,true,(426597/1000000)⟩,
   ⟨22,9,false,(195243/250000)⟩,
   ⟨19,6,true,(529677/1000000)⟩,
   ⟨11,8,false,(1467/2000)⟩,
   ⟨27,7,true,(290039/1000000)⟩,
   ⟨34,2,false,(839239/1000000)⟩,
   ⟨33,1,false,(839239/1000000)⟩,
   ⟨35,9,false,(152149/200000)⟩,
   ⟨38,9,false,(355493/500000)⟩,
   ⟨0,8,false,(356987/500000)⟩,
   ⟨36,12,false,(422883/1000000)⟩,
   ⟨39,8,true,(132769/500000)⟩,
   ⟨3,8,false,(176433/250000)⟩,
   ⟨4,7,true,(351223/1000000)⟩,
   ⟨25,11,true,(55407/500000)⟩,
   ⟨28,12,true,(55407/500000)⟩,
   ⟨12,12,false,(403283/1000000)⟩,
   ⟨16,3,false,(170109/250000)⟩,
   ⟨16,11,false,(467877/1000000)⟩,
   ⟨23,0,false,(418367/500000)⟩,
   ⟨26,5,true,(55407/500000)⟩,
   ⟨29,4,true,(55573/500000)⟩,
   ⟨21,4,false,(616947/1000000)⟩,
   ⟨13,8,true,(53601/200000)⟩,
   ⟨19,6,true,(530569/1000000)⟩,
   ⟨11,8,false,(703179/1000000)⟩,
   ⟨34,2,false,(418367/500000)⟩,
   ⟨33,1,false,(418367/500000)⟩,
   ⟨38,9,false,(138273/200000)⟩,
   ⟨39,8,true,(10743/40000)⟩,
   ⟨4,7,true,(43927/125000)⟩,
   ⟨25,11,true,(55573/500000)⟩,
   ⟨28,12,true,(55573/500000)⟩,
   ⟨12,12,false,(399721/1000000)⟩,
   ⟨16,3,false,(680179/1000000)⟩,
   ⟨16,11,false,(466521/1000000)⟩,
   ⟨23,0,false,(167313/200000)⟩,
   ⟨26,5,true,(55573/500000)⟩,
   ⟨29,4,true,(1737/15625)⟩,
   ⟨21,4,false,(614397/1000000)⟩,
   ⟨13,8,true,(275503/1000000)⟩,
   ⟨19,6,true,(530627/1000000)⟩,
   ⟨11,8,false,(701283/1000000)⟩,
   ⟨34,2,false,(167313/200000)⟩,
   ⟨33,1,false,(167313/200000)⟩,
   ⟨38,9,false,(343637/500000)⟩,
   ⟨4,7,true,(351429/1000000)⟩,
   ⟨25,11,true,(1737/15625)⟩,
   ⟨28,12,true,(1737/15625)⟩,
   ⟨12,12,false,(399479/1000000)⟩,
   ⟨16,3,false,(340081/500000)⟩,
   ⟨16,11,false,(466429/1000000)⟩,
   ⟨23,0,false,(418277/500000)⟩,
   ⟨26,5,true,(1737/15625)⟩,
   ⟨21,4,false,(307113/500000)⟩,
   ⟨13,8,true,(138513/500000)⟩,
   ⟨11,8,false,(140231/200000)⟩,
   ⟨34,2,false,(418277/500000)⟩,
   ⟨33,1,false,(418277/500000)⟩,
   ⟨38,9,false,(137293/200000)⟩,
   ⟨12,12,false,(399463/1000000)⟩,
   ⟨21,4,false,(76777/125000)⟩,
   ⟨13,8,true,(277323/1000000)⟩,
   ⟨38,9,false,(68631/100000)⟩,
   ⟨13,8,true,(13869/50000)⟩,
   ⟨38,9,false,(17157/25000)⟩,
   ⟨13,8,true,(277391/1000000)⟩]

theorem midRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : midRootppmmmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : boxRootppmmmmmpm.Holds x := by
  have hb := midRootppmmmmmpm_sound S hp
  have hf := factorsRootppmmmmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(418367/500000)),((104617/250000),(839239/1000000)),((93/250),(418367/500000)),((46647/125000),(170109/250000)),((55573/500000),(616947/1000000)),((55407/500000),(599997/1000000)),((530569/1000000),(171459/200000)),((351223/1000000),(430813/500000)),((53601/200000),(703179/1000000)),((271159/1000000),(355493/500000)),((356243/500000),1),((55407/500000),(467877/1000000)),((55407/500000),(403283/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((1737/15625),(307113/500000)),((1737/15625),(599997/1000000)),((530627/1000000),(171459/200000)),((351429/1000000),(430813/500000)),((138513/500000),(140231/200000)),((271159/1000000),(343637/500000)),((356243/500000),1),((1737/15625),(466429/1000000)),((1737/15625),(399479/1000000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmmmmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((1737/15625),(76777/125000)),((1737/15625),(599997/1000000)),((530627/1000000),(171459/200000)),((351429/1000000),(430813/500000)),((277391/1000000),(140231/200000)),((271159/1000000),(17157/25000)),((356243/500000),1),((1737/15625),(466429/1000000)),((1737/15625),(399463/1000000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmmmmmpm.drop 64).take 8) (by decide +kernel)
  exact b2

def combinationRootppmmmmmpm : Combination := ⟨[.coordinate 0 true,.coordinate 8 true,.physical 34,.physical 32,.coordinate 1 true,.coordinate 2 true,.coordinate 3 true,.coordinate 7 false,.coordinate 10 true,.coordinate 12 true,.coordinate 2 false,.coordinate 3 false,.coordinate 6 false,.coordinate 9 false,.coordinate 11 false,.coordinate 10 false,.coordinate 6 true,.coordinate 13 false,.coordinate 9 true,.coordinate 0 false,.coordinate 7 true,.coordinate 11 true,.coordinate 13 true,.coordinate 1 false,.physical 33,.coordinate 8 false,.physical 25,.physical 28,.physical 10,.coordinate 12 false,.physical 12,.physical 16,.physical 23,.physical 17,.physical 20,.physical 15,.physical 31,.physical 13,.physical 22,.physical 24,.physical 18,.physical 19,.physical 11,.physical 37,.physical 40,.physical 9,.physical 1,.physical 2,.physical 5,.physical 6,.physical 7,.physical 8],
   [(7,[0,1,2]),
    (2,[0,2,3]),
    (17,[2,4,5]),
    (95,[4,6,7]),
    (13,[1,4,7]),
    (111,[1,2,4]),
    (77,[4,7,8]),
    (6,[4,9,10]),
    (47,[2,4,11]),
    (175,[4,12,13]),
    (15,[2,4,12]),
    (4,[4,7,14]),
    (2,[2,4,13]),
    (5,[5,5,15]),
    (72,[3,5,10]),
    (5,[2,3,5]),
    (22,[6,6,7]),
    (320,[6,16,17]),
    (35,[1,6,7]),
    (128,[1,2,6]),
    (73,[3,6,18]),
    (73,[6,7,8]),
    (99,[6,8,17]),
    (20,[2,6,9]),
    (58,[6,13,17]),
    (36,[6,17,17]),
    (43,[2,3,6]),
    (28,[2,8,16]),
    (174,[9,16,19]),
    (129,[3,10,16]),
    (57,[15,16,17]),
    (8,[16,17,17]),
    (26,[2,3,16]),
    (30,[9,19,20]),
    (8,[9,17,20]),
    (36,[3,10,20]),
    (4,[2,3,20]),
    (370,[1,8,10]),
    (391,[1,11,21]),
    (110,[1,17,21]),
    (105,[1,9,19]),
    (15,[1,10,17]),
    (365,[1,12,17]),
    (84,[1,17,17]),
    (9,[1,2,2]),
    (326,[9,18,19]),
    (5,[9,10,18]),
    (85,[9,11,18]),
    (365,[9,12,18]),
    (84,[9,17,18]),
    (304,[3,18,22]),
    (239,[11,12,18]),
    (161,[3,12,18]),
    (176,[3,7,18]),
    (82,[3,15,18]),
    (15,[3,14,18]),
    (7,[8,8,19]),
    (10,[8,10,21]),
    (20,[7,8,21]),
    (29,[8,9,19]),
    (1,[8,9,10]),
    (57,[7,8,9]),
    (4,[8,11,19]),
    (5,[7,8,19]),
    (17,[8,13,19]),
    (2,[2,8,19]),
    (13,[8,10,13]),
    (22,[2,8,10]),
    (194,[3,8,10]),
    (9,[21,21,23]),
    (19,[11,21,21]),
    (7,[9,15,21]),
    (8,[11,19,21]),
    (18,[21,23,23]),
    (36,[17,21,23]),
    (9,[21,23,24]),
    (10,[10,11,21]),
    (107,[11,12,21]),
    (50,[7,11,21]),
    (21,[2,12,21]),
    (26,[3,3,21]),
    (429,[9,19,19]),
    (9,[9,10,19]),
    (65,[9,11,19]),
    (155,[9,17,19]),
    (264,[3,9,19]),
    (194,[3,11,22]),
    (80,[3,12,22]),
    (3,[3,14,22]),
    (68,[3,17,22]),
    (11,[2,3,22]),
    (58,[3,3,22]),
    (48,[11,19,19]),
    (16,[19,19,25]),
    (69,[17,19,23]),
    (12,[11,17,19]),
    (156,[3,11,19]),
    (74,[3,3,19]),
    (49,[17,17,23]),
    (58,[17,23,24]),
    (5,[10,11,17]),
    (1,[10,12,17]),
    (483,[3,10,13]),
    (113,[3,10,14]),
    (10,[2,2,11]),
    (32,[3,7,17]),
    (111,[2,3,25]),
    (3,[13,15,17]),
    (15,[2,3,13]),
    (7,[3,14,14]),
    (279,[16,26]),
    (6,[9,26]),
    (73,[22,26]),
    (2,[19,26]),
    (155,[23,26]),
    (3,[10,26]),
    (117,[11,26]),
    (191,[25,26]),
    (113,[13,26]),
    (2,[14,26]),
    (188,[27]),
    (199,[16,27]),
    (20,[1,27]),
    (311,[18,27]),
    (369,[19,27]),
    (38,[11,27]),
    (72,[17,27]),
    (38,[3,27]),
    (10,[28]),
    (102,[4,28]),
    (191,[1,28]),
    (10,[21,28]),
    (74,[10,28]),
    (149,[12,28]),
    (40,[7,28]),
    (6,[28,29]),
    (20,[2,28]),
    (45,[13,30]),
    (89,[4,31]),
    (70,[5,31]),
    (3,[3,31]),
    (96,[32]),
    (30,[20,32]),
    (85,[1,32]),
    (15,[18,32]),
    (11,[8,32]),
    (60,[19,32]),
    (9,[10,32]),
    (47,[11,32]),
    (26,[12,32]),
    (87,[17,32]),
    (226,[3,32]),
    (285,[33]),
    (25,[0,33]),
    (172,[4,33]),
    (168,[6,33]),
    (42,[8,33]),
    (6,[21,33]),
    (1000,[25,33]),
    (20,[29,33]),
    (6,[17,33]),
    (20,[6,34]),
    (95,[8,34]),
    (715,[16,35]),
    (311,[8,35]),
    (12,[3,35]),
    (212,[8,36]),
    (29,[21,36]),
    (8,[9,36]),
    (23,[22,36]),
    (25,[19,36]),
    (193,[23,36]),
    (438,[11,36]),
    (404,[37]),
    (113,[21,37]),
    (5,[10,37]),
    (85,[11,37]),
    (80,[12,37]),
    (117,[17,37]),
    (154,[6,38]),
    (17,[21,39]),
    (398,[40]),
    (25,[0,40]),
    (498,[11,40]),
    (132,[15,40]),
    (13,[14,40]),
    (8,[29,40]),
    (6,[17,40]),
    (179,[3,40]),
    (225,[41]),
    (77,[4,41]),
    (40,[5,41]),
    (126,[6,41]),
    (80,[1,41]),
    (20,[21,41]),
    (8,[19,41]),
    (495,[5,42]),
    (240,[22,42]),
    (176,[7,42]),
    (82,[15,42]),
    (15,[14,42]),
    (285,[16,43]),
    (12,[5,44]),
    (304,[6,44]),
    (74,[3,45]),
    (22,[19,46]),
    (111,[12,46]),
    (44,[17,47]),
    (35,[12,48]),
    (74,[8,49]),
    (69,[21,50]),
    (30,[17,50]),
    (32,[17,51])]⟩

theorem terminalRootppmmmmmpm_checked : combinationRootppmmmmmpm.check polynomialsRootppmmmmmpm boxRootppmmmmmpm = true := by decide +kernel

theorem caseRootppmmmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmmpm) : False :=
  Combination.false_of_check (boxRootppmmmmmpm_sound S hp) (factorsRootppmmmmmpm_sound S hp) terminalRootppmmmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
