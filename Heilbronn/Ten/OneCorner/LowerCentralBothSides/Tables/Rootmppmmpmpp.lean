module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmmpmp

/-! Exact signed and affine deductions for rootmppmmpmpp. -/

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
set_option Elab.async false

variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x
local notation "A" => areaVars V

def pathRootmppmmpmpp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (3,5,6) true,Bracket.fact (4,5,7) true]

def inputRootmppmmpmpp : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : inputRootmppmmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp))) (boxRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootmppmmpmpp : List SignStep := [
   .box (0,6,9) true (13104413063/500000000000),
   .box (0,7,8) false (22629446809/250000000000),
   .box (1,4,5) false (322781497/25000000000),
   .box (2,3,5) true (-169646509/2000000000),
   .box (2,4,5) true (-25451/1000000),
   .box (3,5,9) false (-6613408251/250000000000),
   .box (4,5,8) true (-2550694879/500000000000),
   .box (4,6,8) true (1854061359/20000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,1,6),[5],7,Bracket.fact (1,6,7) true⟩ false (155376613/250000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (32764965959/50000000000) .box,
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false)]

def tableRootmppmmpmpp : List SFact := conclusions (initial ++ pathRootmppmmpmpp) traceRootmppmmpmpp

theorem signsRootmppmmpmpp_checked :
    replaySigns inputRootmppmmpmpp (initial ++ pathRootmppmmpmpp) traceRootmppmmpmpp = some tableRootmppmmpmpp := by decide +kernel

theorem signsRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : AllHold (SFact.Holds V) tableRootmppmmpmpp :=
  S.stage_signs hp (inputRootmppmmpmpp_sound S hp) signsRootmppmmpmpp_checked

def seedsRootmppmmpmpp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(698703489/2500000000)),
   (.floor (0,1,4) false,(698703489/2500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(26433/50000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(11044685421/25000000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 0,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,3) true,(19544354313/50000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.ancestor ⟨129,true,(36063/125000)⟩ 1,(36063/125000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 2,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 3,(121673/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 4,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(129234568557/500000000000)),
   (.cost (2,4,5) true [6,7],(347/500)),
   (.ancestor ⟨247,true,(120873/1000000)⟩ 5,(120873/1000000)),
   (.ancestor ⟨248,true,(8539/62500)⟩ 6,(8539/62500)),
   (.ancestor ⟨249,true,(306873/1000000)⟩ 7,(306873/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,5) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 8,(119711/1000000)),
   (.cost (4,5,6) true [7],(279/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 9,(119389/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 10,(12089/15625)),
   (.cap (0,1,6) false .box,(155376613/250000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.ancestor ⟨124,false,(878263/1000000)⟩ 11,(878263/1000000)),
   (.cap (1,2,9) true .box,(32764965959/50000000000)),
   (.cap (1,3,9) true .box,(13567316923/25000000000)),
   (.cap (1,4,8) false .box,(10540810623/12500000000)),
   (.cap (1,4,9) true .box,(1823449491/5000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 12,(153/500)),
   (.cap (2,3,9) true .box,(16868681381/20000000000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,8) false .box,(109424222409/200000000000)),
   (.cap (2,5,9) false .box,(5647565417/8000000000)),
   (.cap (3,4,5) true .box,(264638847/400000000)),
   (.ancestor ⟨456,false,(269353/500000)⟩ 13,(269353/500000)),
   (.cap (4,5,8) true .box,(79319429623/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootmppmmpmpp : Array Endpoint := #[
   ⟨49,true,(7339/40000)⟩,
   ⟨129,true,(36063/125000)⟩,
   ⟨135,true,(148193/1000000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨247,true,(120873/1000000)⟩,
   ⟨248,true,(8539/62500)⟩,
   ⟨249,true,(306873/1000000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨459,true,(119389/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨124,false,(878263/1000000)⟩,
   ⟨234,false,(153/500)⟩,
   ⟨456,false,(269353/500000)⟩]

theorem seedsRootmppmmpmpp_checked :
    (seedsRootmppmmpmpp.all (fun (b,v) => b.check inputRootmppmmpmpp tableRootmppmmpmpp ancestorsRootmppmmpmpp v)) = true := by decide +kernel

private theorem ancestorRootmppmmpmppValue0 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue1 :
    recordAt recordsRootmppmmpmp 69 = (⟨129,true,(36063/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue2 :
    recordAt recordsGlobalFinal 128 = (⟨135,true,(148193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue3 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue4 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue5 :
    recordAt recordsRootmppmmpmp 75 = (⟨247,true,(120873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue6 :
    recordAt recordsRootmppmmpmp 57 = (⟨248,true,(8539/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue7 :
    recordAt recordsRootmppmmpmp 76 = (⟨249,true,(306873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue8 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue9 :
    recordAt recordsGlobalFinal 139 = (⟨459,true,(119389/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue10 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue11 :
    recordAt recordsRootmppmmpmp 62 = (⟨124,false,(878263/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue12 :
    recordAt recordsRootmppmmpmp 34 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmppValue13 :
    recordAt recordsRootmppmmpmp 74 = (⟨456,false,(269353/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : RecordsHold A ancestorsRootmppmmpmpp := by
  intro i hi
  have h : i < 14 := hi
  interval_cases i
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 123)
  · change (⟨129,true,(36063/125000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue1 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 69)
  · change (⟨135,true,(148193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 128)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 133)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 131)
  · change (⟨247,true,(120873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue5 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 75)
  · change (⟨248,true,(8539/62500)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue6 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 57)
  · change (⟨249,true,(306873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue7 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 76)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 138)
  · change (⟨459,true,(119389/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 139)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 120)
  · change (⟨124,false,(878263/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue11 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 62)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue12 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 34)
  · change (⟨456,false,(269353/500000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmppValue13 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpp) (by decide +kernel) hp)) 74)

def stepsRootmppmmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [65,41,14],⟨169,false,(4693/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [36,14,41,12,65],⟨246,true,(142043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,18,45,11,69],⟨138,true,(203593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [34,21,50,12,71],⟨147,true,(12803/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [35,43,33,45,77],⟨234,true,(64713/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,6,7⟩)) [33,52,80,50,76],⟨247,true,(144331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,84,24,83,20,33,64],⟨357,true,(55773/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 9)) [14,51,41,21,17,49,71],⟨169,true,(66503/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [41,14,86],⟨129,true,(159503/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,82],⟨134,true,(36053/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [84,42,54],⟨249,true,(330331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,85,50],⟨345,true,(148773/500000)⟩⟩,
   ⟨.support (.pentagon (0,6,7,9,1) true) [3,59],⟨69,true,(84859/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [88],⟨123,false,(88947/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [11],⟨134,false,(609113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [83],⟨124,false,(435287/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,92],⟨235,false,(168307/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,94],⟨245,false,(772663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,9,false⟩) [58,23,10,2,9,22,53],⟨459,true,(13437/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,0,1,false⟩) [65,41,86,14,56,59],⟨16,false,(610957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,0,9,false⟩) [65,41,86,14,4,63],⟨69,false,(616621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,86,14,94,22],⟨146,false,(19071/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,2,4,false⟩) [65,41,86,14,12,89],⟨246,true,(36343/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,3,8,true⟩) [65,41,86,14,81,31,48],⟨368,true,(56243/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,3,9,true⟩) [65,41,86,14,66,70],⟨369,false,(681053/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,86,14,21,96,97],⟨456,false,(517013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,9,true⟩) [65,41,86,14,68,72],⟨469,false,(37867/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,82,20,23,47,49],⟨567,true,(60699/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [100,52,27,82,81,45,102],⟨378,true,(113123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [95,47,37,30,15,20,24],⟨167,true,(59347/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [96,49,37,101,87,22,26],⟨169,true,(10913/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [96,50,38,84,94,13],⟨127,false,(585797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [96,50,38,84,12,21],⟨147,true,(5313/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [96,50,38,84,96],⟨257,false,(133833/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [112,106,39,37,33,84],⟨246,true,(72819/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [104,106,52,50,33,113],⟨247,true,(151033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,55,54,52,21,23,26],⟨157,true,(97401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [98,2,10],⟨156,false,(424957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,108],⟨127,true,(152347/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,109],⟨129,true,(11269/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,111],⟨134,true,(14613/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [96,114,50],⟨257,false,(52863/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [114,42,54],⟨249,true,(337033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,106],⟨257,true,(153699/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,106],⟨456,true,(153699/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [83,16,31,12,92],⟨248,true,(141449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [114,37,33,39,120],⟨246,true,(148663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,119,45,11,69],⟨138,true,(207623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [114,21,50,12,96],⟨147,true,(21463/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [124,90,33,45,77],⟨234,true,(13443/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [124,46,121,45,69],⟨489,true,(145421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,6,7⟩)) [33,52,125,50,104],⟨247,true,(151577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,117,124,20,31,127,69],⟨178,true,(168207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,130,115,128,20,33,94],⟨357,true,(114979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 8)) [31,127,126,130,16,44,92],⟨478,true,(23679/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,122,124,132,31,50,69],⟨578,true,(87419/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,127],⟨134,true,(58663/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [133,127,131],⟨148,true,(185119/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,132,50],⟨345,true,(300979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [133,50,134],⟨458,true,(181277/500000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,104],⟨459,true,(34499/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [135],⟨123,false,(141337/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [128],⟨124,false,(86557/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,140],⟨235,false,(2102/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,141],⟨245,false,(386031/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [98,23,10,2,56,14],⟨125,false,(104799/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,100],⟨145,false,(78881/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [98,23,10,2,7,16,40],⟨258,true,(3791/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [110,39,108,14,126,31,107],⟨368,true,(14299/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,109,14,141,22],⟨146,false,(606689/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,109,14,21,143,139],⟨456,false,(129017/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,109,14,136,124,129],⟨468,true,(87241/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,127,20,23,47,123],⟨567,true,(62867/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [148,52,108,127,126,45,147],⟨378,true,(57177/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [142,47,37,30,117,20,115],⟨167,true,(122877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [143,123,37,125,118,22,26],⟨169,true,(49887/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [143,50,122,130,141,13],⟨127,false,(573113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [143,50,122,130,12,21],⟨147,true,(26871/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [143,50,122,130,143],⟨257,false,(105497/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [157,151,39,37,33,130],⟨246,true,(74541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [149,151,52,50,145,116],⟨157,false,(480189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [149,151,52,50,33,158],⟨247,true,(15193/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [149,151,52,50,138,150],⟨478,true,(48389/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,153],⟨127,true,(308877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,154],⟨129,true,(96387/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,156],⟨134,true,(73371/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [143,160,50],⟨257,false,(131783/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [160,42,54],⟨249,true,(33793/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,151],⟨257,true,(155867/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,151],⟨456,true,(155867/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [161,50,134],⟨458,true,(45577/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [128,16,31,12,140],⟨248,true,(144403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [160,37,33,39,165],⟨246,true,(37311/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,164,45,11,69],⟨138,true,(41599/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [160,21,50,12,143],⟨147,true,(5377/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [170,137,33,45,77],⟨234,true,(136163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [170,46,166,45,69],⟨489,true,(146591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,6,7⟩)) [33,52,171,50,149],⟨247,true,(151959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,150,169,52,149],⟨478,true,(1943/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,162,170,20,31,173,69],⟨178,true,(34089/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,176,115,174,20,33,141],⟨357,true,(1811/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,167,170,179,31,50,69],⟨578,true,(177703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,173],⟨134,true,(14677/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [177,173,178],⟨148,true,(75027/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,179,50],⟨345,true,(18869/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [177,50,180],⟨458,true,(367853/1000000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,149],⟨459,true,(69127/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [181],⟨123,false,(35323/50000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [174],⟨124,false,(863837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,186],⟨235,false,(672613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,187],⟨245,false,(771853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,148],⟨145,false,(315251/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [155,39,153,14,172,31,152],⟨368,true,(921/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,154,14,187,22],⟨146,false,(75681/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,154,14,21,189,185],⟨456,false,(257941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,154,14,182,170,175],⟨468,true,(88729/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,173,20,23,47,168],⟨567,true,(31599/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [192,52,153,173,172,45,191],⟨378,true,(114593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [188,47,37,30,162,20,115],⟨167,true,(123457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [189,168,37,171,163,22,26],⟨169,true,(211153/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [189,50,167,176,187,13],⟨127,false,(571377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [189,50,167,176,12,21],⟨147,true,(107573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [189,50,167,176,189],⟨257,false,(263447/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [201,195,39,37,144,159],⟨156,false,(16951/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [201,195,39,37,33,176],⟨246,true,(37329/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [193,195,52,50,190,202],⟨157,false,(119893/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [193,195,52,50,33,203],⟨247,true,(152027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [193,195,52,50,184,194],⟨478,true,(19661/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,197],⟨127,true,(309457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,198],⟨129,true,(397153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,200],⟨134,true,(293573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [189,205,50],⟨257,false,(263413/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [205,42,54],⟨249,true,(338027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,195],⟨257,true,(78099/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,195],⟨456,true,(78099/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [206,50,180],⟨458,true,(23063/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [174,16,31,12,186],⟨248,true,(72567/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [205,37,33,39,210],⟨246,true,(37337/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,209,45,11,69],⟨138,true,(104011/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [205,21,50,12,189],⟨147,true,(1681/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [215,183,33,45,77],⟨234,true,(13661/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [215,46,211,45,69],⟨489,true,(146843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,6,7⟩)) [33,52,216,50,193],⟨247,true,(152033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,194,214,52,193],⟨478,true,(98513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,207,215,20,31,218,69],⟨178,true,(170857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,221,115,219,20,33,187],⟨357,true,(581/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,212,215,224,31,50,69],⟨578,true,(178321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,218],⟨134,true,(18349/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [222,218,223],⟨148,true,(188477/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,224,50],⟨345,true,(1511/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [222,50,225],⟨458,true,(184917/500000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,193],⟨459,true,(2161/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [226],⟨123,false,(44151/62500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [219],⟨124,false,(86339/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,231],⟨235,false,(21019/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,232],⟨245,false,(3859/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,192],⟨145,false,(315157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [199,39,197,14,217,31,196],⟨368,true,(28809/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,198,14,232,22],⟨146,false,(75641/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,198,14,21,234,230],⟨456,false,(515837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,198,14,227,215,220],⟨468,true,(44569/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,218,20,23,47,213],⟨567,true,(126497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [237,52,197,218,217,45,236],⟨378,true,(11463/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [233,47,37,30,207,20,115],⟨167,true,(123537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [234,213,37,216,208,22,26],⟨169,true,(216109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [234,50,212,221,232,13],⟨127,false,(7137/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [234,50,212,221,12,21],⟨147,true,(107593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [234,50,212,221,234],⟨257,false,(526767/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [246,240,39,37,144,204],⟨156,false,(211821/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [246,240,39,37,33,221],⟨246,true,(29873/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [238,240,52,50,235,247],⟨157,false,(95883/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [238,240,52,50,33,248],⟨247,true,(152049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [238,240,52,50,229,239],⟨478,true,(49409/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,242],⟨127,true,(309537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,243],⟨129,true,(402109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,245],⟨134,true,(293593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [234,250,50],⟨257,false,(526751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [250,42,54],⟨249,true,(338049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,240],⟨257,true,(312497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,240],⟨456,true,(312497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [251,50,225],⟨458,true,(370139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [219,16,31,12,231],⟨248,true,(145319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [250,37,33,39,255],⟨246,true,(149373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,254,45,11,69],⟨138,true,(52007/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [250,21,50,12,234],⟨147,true,(21519/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [260,228,33,45,77],⟨234,true,(68367/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [260,46,256,45,69],⟨489,true,(29381/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,5,6,7⟩)) [33,52,261,50,238],⟨247,true,(152051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,239,259,52,238],⟨478,true,(98873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,252,260,20,31,263,69],⟨178,true,(8547/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,266,115,264,20,33,232],⟨357,true,(116277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,257,260,269,31,50,69],⟨578,true,(178459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,263],⟨134,true,(58719/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [267,263,268],⟨148,true,(5897/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,269,50],⟨345,true,(302277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [267,50,270],⟨458,true,(92583/250000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,238],⟨459,true,(138317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [271],⟨123,false,(141281/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [264],⟨124,false,(431633/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,276],⟨235,false,(672607/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,277],⟨245,false,(154357/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,237],⟨145,false,(126053/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [244,39,242,14,262,31,241],⟨368,true,(115259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,243,14,277,22],⟨146,false,(605039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,243,14,21,279,275],⟨456,false,(32239/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,243,14,272,260,265],⟨468,true,(89241/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,263,20,23,47,258],⟨567,true,(126513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [282,52,242,263,262,45,281],⟨378,true,(114639/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [278,47,37,30,252,20,115],⟨167,true,(30887/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [279,258,37,261,253,22,26],⟨169,true,(109079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [279,50,257,266,277,13],⟨127,false,(570847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [279,50,257,266,12,21],⟨147,true,(107597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [279,50,257,266,279],⟨257,false,(263367/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [291,285,39,37,144,249],⟨156,false,(52951/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [291,285,39,37,33,266],⟨246,true,(74689/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [283,285,52,50,280,292],⟨157,false,(479373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [283,285,52,50,33,293],⟨247,true,(19007/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [283,285,52,50,274,284],⟨478,true,(98947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,287],⟨127,true,(77387/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,288],⟨129,true,(202079/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,290],⟨134,true,(293597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [279,295,50],⟨257,false,(526729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [295,42,54],⟨249,true,(42257/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,285],⟨257,true,(312513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,285],⟨456,true,(312513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [296,50,270],⟨458,true,(185203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [264,16,31,12,276],⟨248,true,(14537/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [295,37,33,39,300],⟨246,true,(7469/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,299,45,11,69],⟨138,true,(208029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [295,21,50,12,279],⟨147,true,(53799/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [305,273,33,45,77],⟨234,true,(2137/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [305,46,301,45,69],⟨489,true,(146923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,284,304,52,283],⟨478,true,(98961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,297,305,20,31,308,69],⟨178,true,(2137/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,295,115,309,20,33,277],⟨357,true,(116299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,302,305,313,31,50,69],⟨578,true,(178493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [44,20,308],⟨134,true,(146799/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [311,308,312],⟨148,true,(377519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,313,50],⟨345,true,(302299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [311,50,314],⟨458,true,(185227/500000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,283],⟨459,true,(1729/12500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [315],⟨123,false,(353201/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [309],⟨124,false,(13488/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,13,6,2,60,320],⟨235,false,(336303/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,321],⟨245,false,(771781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,282],⟨145,false,(630251/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [289,39,287,14,307,31,286],⟨368,true,(23053/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,288,14,321,22],⟨146,false,(302507/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,288,14,21,323,319],⟨456,false,(515821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,288,14,316,305,310],⟨468,true,(22317/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [93,44,308,20,23,47,303],⟨567,true,(25303/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [326,52,287,308,307,45,325],⟨378,true,(114641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [322,47,37,30,297,20,115],⟨167,true,(2471/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [323,303,37,306,298,22,26],⟨169,true,(43799/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,0,2,true⟩) [323,50,302,295,61,62],⟨27,false,(704159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [323,50,302,295,321,13],⟨127,false,(8919/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,4,true⟩) [323,50,302,295,12,21],⟨147,true,(107599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [323,50,302,295,323],⟨257,false,(21069/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [336,329,39,37,144,294],⟨156,false,(423599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,2,4,false⟩) [336,329,39,37,33,295],⟨246,true,(149381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [327,329,52,50,324,337],⟨157,false,(239681/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,8,true⟩) [327,329,52,50,67,25,28],⟨178,false,(12499/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,2,4,false⟩) [327,329,52,50,33,338],⟨247,true,(152057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [327,329,52,50,318,328],⟨478,true,(4949/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [39,14,331],⟨127,true,(6191/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,332],⟨129,true,(80999/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [44,20,335],⟨134,true,(293599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [52,335,331],⟨146,true,(324149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 7)) [323,341,50],⟨257,false,(131681/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [341,42,54],⟨249,true,(338057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [37,39,329],⟨257,true,(62503/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [50,52,329],⟨456,true,(62503/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [342,50,314],⟨458,true,(370473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [309,16,31,12,320],⟨248,true,(29077/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,5,6,7⟩)) [341,37,33,39,347],⟨246,true,(74691/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [31,345,45,11,69],⟨138,true,(20803/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [352,317,33,45,77],⟨234,true,(68389/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [352,46,348,45,69],⟨489,true,(9183/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,328,351,52,327],⟨478,true,(98983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,343,352,20,31,335,69],⟨178,true,(85483/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,341,115,355,20,33,321],⟨357,true,(7269/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,349,352,359,31,50,69],⟨578,true,(89251/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [357,335,358],⟨148,true,(94387/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,359,50],⟨345,true,(9447/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [357,50,360],⟨458,true,(74097/200000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [53,327],⟨459,true,(138321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [345],⟨123,false,(706401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [355],⟨124,false,(431611/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,366],⟨245,false,(38589/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,326],⟨145,false,(78781/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [366,353,346,14,0,5],⟨26,true,(2633/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [334,39,331,14,354,31,330],⟨368,true,(115267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,332,14,366,22],⟨146,false,(605007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,5,true⟩) [65,41,332,14,21,367,364],⟨456,false,(25791/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,332,14,361,352,356],⟨468,true,(22319/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [367,350,37,353,344,22,26],⟨169,true,(43867/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,0,1,true⟩) [367,50,349,341,0,1,2],⟨17,true,(95491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [367,50,349,341,367],⟨257,false,(526723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,3,4,true⟩) [367,50,349,341,69,75],⟨347,false,(350849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [376,329,39,37,144,339],⟨156,false,(423597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [372,329,52,50,368,378],⟨157,false,(479359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [372,329,52,50,363,373],⟨478,true,(24747/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,374],⟨129,true,(81067/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 7)) [380,50,360],⟨458,true,(37049/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [355,16,31,12,365],⟨248,true,(145389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [383,362,33,45,77],⟨234,true,(6839/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [383,46,348,45,69],⟨489,true,(146929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [50,373,382,52,372],⟨478,true,(98989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [45,343,383,20,31,335,69],⟨178,true,(170967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 7)) [19,341,115,384,20,33,366],⟨357,true,(58153/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,349,383,388,31,50,69],⟨578,true,(22313/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [386,335,387],⟨148,true,(75511/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,7))) [44,388,50],⟨345,true,(151153/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [386,50,389],⟨458,true,(370493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [384],⟨124,false,(43161/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,13,6,2,61,393],⟨245,false,(771779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,23,10,2,57,371],⟨145,false,(315123/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [65,41,374,14,390,383,385],⟨468,true,(44639/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,381,22,26],⟨169,true,(219473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,2,4,true⟩) [394,350,37,353,394],⟨246,false,(45783/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [394,50,349,341,393,13],⟨127,false,(285403/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,2,5,false⟩) [394,50,349,341,394],⟨257,false,(263361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,5),6,1,5,true⟩) [400,329,39,37,144,379],⟨156,false,(105899/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,5,true⟩) [372,329,52,50,395,401],⟨157,false,(239679/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [372,329,52,50,392,396],⟨478,true,(98991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,397],⟨129,true,(405473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [31,391,29,45,69],⟨358,true,(176671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,5,8⟩)) [383,391,33,45,77],⟨234,true,(136781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 3 8)) [365,77,31,21,16,391,33],⟨138,false,(669531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [406],⟨124,false,(863219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,1,3,false⟩) [399,39,331,14,365,20],⟨136,false,(92213/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [65,41,397,14,408,22],⟨146,false,(121001/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,4,false⟩) [410,52,331,335,410],⟨147,false,(77691/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,8,false⟩) [410,52,331,335,16,383,40],⟨278,true,(13229/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,404,22,26],⟨169,true,(219529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,2,true⟩) [394,50,349,341,408,13],⟨127,false,(114161/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,413],⟨129,true,(405529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [406,16,31,12,365],⟨248,true,(14539/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 2 3 4 8)) [45,349,416,388,31,50,69],⟨578,true,(35701/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [403,50,417],⟨458,true,(5789/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,415,22,26],⟨169,true,(219551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,419],⟨129,true,(405551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,420,22,26],⟨169,true,(5489/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,421],⟨129,true,(10139/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,422,22,26],⟨169,true,(54891/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,9,true⟩) [394,50,349,341,422,22,26],⟨179,true,(130663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,423],⟨129,true,(101391/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,54,5,424,1,42,408],⟨79,true,(70121/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,425,22,26],⟨169,true,(43913/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),7,1,9,true⟩) [394,50,349,341,425,22,26],⟨179,true,(16333/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,427],⟨129,true,(81113/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 4 5)) [33,428,21,42,13,54,408],⟨579,true,(128177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [394,350,37,353,429,22,26],⟨169,true,(109783/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [41,14,431],⟨129,true,(202783/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [11,22,432,345,408],⟨139,true,(90027/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [348,23,22,37,432,350,408],⟨569,true,(193269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,9))) [37,41,434],⟨259,true,(379269/1000000)⟩⟩]

def recordsRootmppmmpmpp : Array Endpoint := recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 357

private theorem areaRootmppmmpmppSlice0 :
    runArea tableRootmppmmpmpp (seedRecords seedsRootmppmmpmpp) ((stepsRootmppmmpmpp.drop 0).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 12) := by decide +kernel

private theorem areaRootmppmmpmppSlice1 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 12) ((stepsRootmppmmpmpp.drop 12).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 24) := by decide +kernel

private theorem areaRootmppmmpmppSlice2 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 24) ((stepsRootmppmmpmpp.drop 24).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 36) := by decide +kernel

private theorem areaRootmppmmpmppSlice3 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 36) ((stepsRootmppmmpmpp.drop 36).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 48) := by decide +kernel

private theorem areaRootmppmmpmppSlice4 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 48) ((stepsRootmppmmpmpp.drop 48).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 60) := by decide +kernel

private theorem areaRootmppmmpmppSlice5 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 60) ((stepsRootmppmmpmpp.drop 60).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 72) := by decide +kernel

private theorem areaRootmppmmpmppSlice6 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 72) ((stepsRootmppmmpmpp.drop 72).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 84) := by decide +kernel

private theorem areaRootmppmmpmppSlice7 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 84) ((stepsRootmppmmpmpp.drop 84).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 96) := by decide +kernel

private theorem areaRootmppmmpmppSlice8 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 96) ((stepsRootmppmmpmpp.drop 96).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 108) := by decide +kernel

private theorem areaRootmppmmpmppSlice9 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 108) ((stepsRootmppmmpmpp.drop 108).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 120) := by decide +kernel

private theorem areaRootmppmmpmppSlice10 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 120) ((stepsRootmppmmpmpp.drop 120).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 132) := by decide +kernel

private theorem areaRootmppmmpmppSlice11 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 132) ((stepsRootmppmmpmpp.drop 132).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 144) := by decide +kernel

private theorem areaRootmppmmpmppSlice12 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 144) ((stepsRootmppmmpmpp.drop 144).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 156) := by decide +kernel

private theorem areaRootmppmmpmppSlice13 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 156) ((stepsRootmppmmpmpp.drop 156).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 168) := by decide +kernel

private theorem areaRootmppmmpmppSlice14 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 168) ((stepsRootmppmmpmpp.drop 168).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 180) := by decide +kernel

private theorem areaRootmppmmpmppSlice15 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 180) ((stepsRootmppmmpmpp.drop 180).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 192) := by decide +kernel

private theorem areaRootmppmmpmppSlice16 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 192) ((stepsRootmppmmpmpp.drop 192).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 204) := by decide +kernel

private theorem areaRootmppmmpmppSlice17 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 204) ((stepsRootmppmmpmpp.drop 204).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 216) := by decide +kernel

private theorem areaRootmppmmpmppSlice18 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 216) ((stepsRootmppmmpmpp.drop 216).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 228) := by decide +kernel

private theorem areaRootmppmmpmppSlice19 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 228) ((stepsRootmppmmpmpp.drop 228).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 240) := by decide +kernel

private theorem areaRootmppmmpmppSlice20 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 240) ((stepsRootmppmmpmpp.drop 240).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 252) := by decide +kernel

private theorem areaRootmppmmpmppSlice21 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 252) ((stepsRootmppmmpmpp.drop 252).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 264) := by decide +kernel

private theorem areaRootmppmmpmppSlice22 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 264) ((stepsRootmppmmpmpp.drop 264).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 276) := by decide +kernel

private theorem areaRootmppmmpmppSlice23 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 276) ((stepsRootmppmmpmpp.drop 276).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 288) := by decide +kernel

private theorem areaRootmppmmpmppSlice24 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 288) ((stepsRootmppmmpmpp.drop 288).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 300) := by decide +kernel

private theorem areaRootmppmmpmppSlice25 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 300) ((stepsRootmppmmpmpp.drop 300).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 312) := by decide +kernel

private theorem areaRootmppmmpmppSlice26 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 312) ((stepsRootmppmmpmpp.drop 312).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 324) := by decide +kernel

private theorem areaRootmppmmpmppSlice27 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 324) ((stepsRootmppmmpmpp.drop 324).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 336) := by decide +kernel

private theorem areaRootmppmmpmppSlice28 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 336) ((stepsRootmppmmpmpp.drop 336).take 12) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 348) := by decide +kernel

private theorem areaRootmppmmpmppSlice29 :
    runArea tableRootmppmmpmpp (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 348) ((stepsRootmppmmpmpp.drop 348).take 9) =
      some (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 357) := by decide +kernel

theorem recordsRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : RecordsHold A recordsRootmppmmpmpp := by
  have hsigns := signsRootmppmmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmpmpp_sound S hp) (ancestorsRootmppmmpmpp_sound S hp) seedsRootmppmmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 12) :=
    S.run_area hsigns hbase areaRootmppmmpmppSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 24) :=
    S.run_area hsigns h0 areaRootmppmmpmppSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 36) :=
    S.run_area hsigns h1 areaRootmppmmpmppSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 48) :=
    S.run_area hsigns h2 areaRootmppmmpmppSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 60) :=
    S.run_area hsigns h3 areaRootmppmmpmppSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 72) :=
    S.run_area hsigns h4 areaRootmppmmpmppSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 84) :=
    S.run_area hsigns h5 areaRootmppmmpmppSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 96) :=
    S.run_area hsigns h6 areaRootmppmmpmppSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 108) :=
    S.run_area hsigns h7 areaRootmppmmpmppSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 120) :=
    S.run_area hsigns h8 areaRootmppmmpmppSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 132) :=
    S.run_area hsigns h9 areaRootmppmmpmppSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 144) :=
    S.run_area hsigns h10 areaRootmppmmpmppSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 156) :=
    S.run_area hsigns h11 areaRootmppmmpmppSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 168) :=
    S.run_area hsigns h12 areaRootmppmmpmppSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 180) :=
    S.run_area hsigns h13 areaRootmppmmpmppSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 192) :=
    S.run_area hsigns h14 areaRootmppmmpmppSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 204) :=
    S.run_area hsigns h15 areaRootmppmmpmppSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 216) :=
    S.run_area hsigns h16 areaRootmppmmpmppSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 228) :=
    S.run_area hsigns h17 areaRootmppmmpmppSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 240) :=
    S.run_area hsigns h18 areaRootmppmmpmppSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 252) :=
    S.run_area hsigns h19 areaRootmppmmpmppSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 264) :=
    S.run_area hsigns h20 areaRootmppmmpmppSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 276) :=
    S.run_area hsigns h21 areaRootmppmmpmppSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 288) :=
    S.run_area hsigns h22 areaRootmppmmpmppSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 300) :=
    S.run_area hsigns h23 areaRootmppmmpmppSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 312) :=
    S.run_area hsigns h24 areaRootmppmmpmppSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 324) :=
    S.run_area hsigns h25 areaRootmppmmpmppSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 336) :=
    S.run_area hsigns h26 areaRootmppmmpmppSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 348) :=
    S.run_area hsigns h27 areaRootmppmmpmppSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootmppmmpmpp stepsRootmppmmpmpp 357) :=
    S.run_area hsigns h28 areaRootmppmmpmppSlice29
  exact h29

def factorsRootmppmmpmpp : List PhysicalFactor := [
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 408)) [6,7] 12 432 22 348,[((-31439301/1000000000),[]),((-76219/1000000),[0,1]),((-787/1000),[0,3]),((863219/1000000),[0,12]),((76219/1000000),[1,13]),((787/1000),[3,13]),((-787/1000),[12])]⟩,
   ⟨.quadArea (2,3,4,9) false (.original (.scalar 69)) [7] 406 32 348 46,[((-31439301/1000000000),[]),((237419/500000),[1]),((-84419/500000),[1,2]),((-153/500),[1,13]),((84419/500000),[2,12]),((237419/500000),[3,13]),((-237419/500000),[12]),((-84419/500000),[13])]⟩,
   ⟨.quadArea (5,2,8,3) true (.original (.scalar 322)) [6] 146 29 405 31,[((-16430403/1000000000),[]),((-449/1000),[1,2]),((-111803/500000),[1,5]),((336303/500000),[1,11]),((449/1000),[2,10]),((-111803/500000),[4,11]),((111803/500000),[5,10]),((-449/1000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,2,8,false⟩,98,23,2,10,7,40,16⟩,[((-30872001/1000000000),[]),((93/1000),[0,1]),((-93/1000),[0,10]),((-610957/1000000),[1,5]),((93/1000),[1,7]),((331957/1000000),[1,11]),((-610957/1000000),[4,11]),((610957/1000000),[5,10]),((93/1000),[6,11]),((-93/1000),[7,10])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,6,9,true⟩,98,23,2,10,99,0,79⟩,[((204691657297/1000000000000),[]),((-93/1000),[0,6]),((93/1000),[0,12]),((-610957/1000000),[4,7]),((610957/1000000),[4,13]),((610957/1000000),[5,6]),((-610957/1000000),[5,12]),((-424957/1000000),[6,13]),((424957/1000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,6,9,false⟩,98,23,2,10,91,0,431⟩,[((93/1000),[0,6]),((-93/1000),[0,12]),((610957/1000000),[4,7]),((-610957/1000000),[4,13]),((-610957/1000000),[5,6]),((610957/1000000),[5,12]),((424957/1000000),[6,13]),((-424957/1000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),6,2,9,false⟩,63,41,91,369,8,0,0⟩,[((-879439/1000000),[1,7]),((786439/1000000),[1,13]),((-879439/1000000),[6,13]),((879439/1000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,408,353,346,14,0,0,5⟩,[((-74691/500000),[0,1]),((-93/1000),[1]),((863219/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,2,3,false⟩,408,353,346,14,11,0,406⟩,[((-93/1000),[]),((-74691/500000),[0]),((74691/500000),[0,1]),((93/1000),[1]),((620837/1000000),[1,2]),((-863219/1000000),[1,7]),((93/1000),[2,3]),((-863219/1000000),[2,6]),((863219/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,2,5,true⟩,408,353,346,14,13,0,33⟩,[((-74691/500000),[0,1]),((74691/500000),[0,4]),((-93/1000),[1]),((-620837/1000000),[1,5]),((863219/1000000),[1,7]),((-93/1000),[3,5]),((93/1000),[4]),((-863219/1000000),[4,7]),((863219/1000000),[5,6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,3,8,true⟩,408,353,346,14,354,31,45⟩,[((-7536999/62500000),[]),((-74691/500000),[0]),((74691/500000),[0,10]),((324149/1000000),[1,2]),((-324149/1000000),[1,11]),((93/1000),[2,3]),((-863219/1000000),[2,6]),((18543/62500),[2,10]),((-93/1000),[3,11]),((863219/1000000),[6,11]),((863219/1000000),[7]),((-863219/1000000),[7,10]),((93/1000),[10]),((-18543/62500),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,2,4,false⟩,408,341,335,343,12,0,0⟩,[((152057/1000000),[0,1]),((-152057/1000000),[0,3]),((355581/500000),[1]),((-863219/1000000),[1,9]),((863219/1000000),[3,9]),((-863219/1000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,7),6,1,4,false⟩,414,39,331,14,0,408,411⟩,[((45104055969/200000000000),[]),((-2471/20000),[0,1]),((-70851/200000),[0,3]),((114161/200000),[0,6]),((-93/1000),[0,8]),((2471/20000),[1]),((114161/200000),[3,7]),((-93/1000),[3,9]),((-114161/200000),[6]),((93/1000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,0,2,false⟩,65,41,431,14,0,0,8⟩,[((-93/1000),[0,1]),((32764965959/50000000000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,0,7,false⟩,65,41,431,14,375,333,426⟩,[((8792598215023481/50000000000000000),[]),((-93/1000),[0,8]),((109783/500000),[1,9]),((-32764965959/50000000000),[6,9]),((32764965959/50000000000),[7,8]),((-93/1000),[8,13]),((93/1000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,1,7,false⟩,65,41,431,14,0,414,428⟩,[((1425490272545399/10000000000000000),[]),((-109783/500000),[0,1]),((32764965959/50000000000),[0,6]),((-17136665959/50000000000),[0,8]),((-93/1000),[0,12]),((109783/500000),[1,9]),((-32764965959/50000000000),[6,9]),((32764965959/50000000000),[7,8]),((-93/1000),[8,13]),((93/1000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,3,8,true⟩,65,41,431,14,354,31,48⟩,[((-1161259934187/50000000000000),[]),((-93/1000),[0]),((93/1000),[0,10]),((109783/500000),[1,2]),((-109783/500000),[1,11]),((-32764965959/50000000000),[2,6]),((12486665959/50000000000),[2,10]),((93/1000),[2,12]),((32764965959/50000000000),[6,11]),((32764965959/50000000000),[7]),((-32764965959/50000000000),[7,10]),((93/1000),[10,13]),((-12486665959/50000000000),[11]),((-93/1000),[11,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,2,4,false⟩,410,52,335,331,12,353,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((202203/500000),[1]),((107599/1000000),[1,7]),((-121001/200000),[1,9]),((-107599/1000000),[3,7]),((121001/200000),[3,9]),((107599/1000000),[6]),((-121001/200000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),7,4,9,false⟩,67,403,335,387,22,385,0⟩,[((98991/1000000),[0,3]),((-98991/1000000),[0,12]),((-10540810623/12500000000),[3,9]),((107599/1000000),[3,11]),((7958435623/12500000000),[3,13]),((10540810623/12500000000),[8]),((-10540810623/12500000000),[8,13]),((10540810623/12500000000),[9,12]),((-107599/1000000),[10]),((107599/1000000),[10,13]),((-107599/1000000),[11,12]),((-7958435623/12500000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),6,0,1,true⟩,394,350,37,353,0,1,2⟩,[((-10085013/500000000),[]),((-62503/200000),[0,1]),((-93/1000),[0,3]),((-74691/500000),[0,4]),((771779/1000000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),6,1,7,false⟩,394,350,37,353,414,335,402⟩,[((12379733001/100000000000),[]),((-62503/200000),[0,1]),((-93/1000),[0,3]),((-74691/500000),[0,4]),((771779/1000000),[0,6]),((-108441/500000),[0,8]),((62503/200000),[1,9]),((93/1000),[3,9]),((74691/500000),[4,9]),((-74691/500000),[5,8]),((-771779/1000000),[6,9]),((771779/1000000),[7,8]),((-93/1000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),7,1,9,true⟩,394,50,349,341,432,22,26⟩,[((-19921251/1000000000),[]),((93/1000),[0,1]),((62503/200000),[0,3]),((152057/1000000),[0,4]),((-771779/1000000),[0,8]),((214207/1000000),[0,12]),((-93/1000),[1,13]),((-62503/200000),[3,13]),((-152057/1000000),[4,13]),((152057/1000000),[5,12]),((771779/1000000),[8,13]),((-771779/1000000),[9,12]),((62503/200000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),7,2,5,false⟩,394,50,349,341,0,394,0⟩,[((165320464253/1000000000000),[]),((62503/200000),[1]),((7176/15625),[1,5]),((-771779/1000000),[1,9]),((62503/200000),[3,5]),((-62503/200000),[4]),((771779/1000000),[4,9]),((-771779/1000000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),7,2,6,false⟩,394,50,349,341,0,398,37⟩,[((9807039081/125000000000),[]),((62503/200000),[1]),((152057/1000000),[1,5]),((307207/1000000),[1,7]),((-771779/1000000),[1,9]),((62503/200000),[3,7]),((152057/1000000),[4,7]),((-152057/1000000),[5,6]),((-62503/200000),[6]),((771779/1000000),[6,9]),((-771779/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),7,3,4,true⟩,394,50,349,341,69,0,75⟩,[((-154001306500671/400000000000000),[]),((-93/1000),[1]),((93/1000),[1,2]),((263361/500000),[2,3]),((152057/1000000),[2,4]),((-771779/1000000),[2,8]),((152057/1000000),[3,5]),((-771779/1000000),[3,9]),((-152057/1000000),[4]),((-152057/1000000),[5]),((771779/1000000),[8]),((771779/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(4,5,6),7,1,5,true⟩,372,329,52,50,395,0,401⟩,[((12813216303/100000000000),[]),((25303/200000),[0,3]),((59261/200000),[0,4]),((93/1000),[0,6]),((-25791/50000),[0,8]),((-25303/200000),[3,5]),((25303/200000),[4]),((93/1000),[4,7]),((-25791/50000),[4,9]),((-93/1000),[5,6]),((25791/50000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(4,5,6),7,3,8,true⟩,372,329,52,50,45,405,370⟩,[((-29084473/200000000),[]),((25303/200000),[2,3]),((93/1000),[2,4]),((93/1000),[2,6]),((-25791/50000),[2,8]),((40661/200000),[2,10]),((-25303/200000),[3,11]),((-93/1000),[4,11]),((-93/1000),[5]),((93/1000),[5,10]),((-93/1000),[6,11]),((-93/1000),[7]),((93/1000),[7,10]),((25791/50000),[8,11]),((25791/50000),[9]),((-25791/50000),[9,10]),((25303/200000),[10]),((-40661/200000),[11])]⟩,
   ⟨.barycentric ⟨⟨(4,9,6),7,4,9,false⟩,105,55,52,54,0,0,53⟩,[((93/1000),[3,7]),((-37867/62500),[3,9]),((64109/125000),[3,13]),((-93/1000),[6]),((93/1000),[6,13]),((-93/1000),[7,12]),((37867/62500),[8]),((-37867/62500),[8,13]),((37867/62500),[9,12]),((-64109/125000),[12])]⟩,
   ⟨.endpoint (2,3,4) true 69,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,5,9) false 74,[((5647565417/8000000000),[]),(1,[1,5]),((-1),[1,13]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,2,3) true 365,[((706401/1000000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.relation (.anchorQuad false) true,[(1,[0,1]),((-1),[0,3]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 31,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 341,[((-152057/1000000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,5) true 33,[((-347/500),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,6,8) false 40,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) false 41,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,8) true 405,[((-176671/1000000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 54,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) true 50,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (4,5,6) true 350,[((-62503/200000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (4,6,7) false 52,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,4) true 12,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,8) true 16,[((-279/1000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 432,[((-202783/500000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 14,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) true 20,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 354,[((-20803/100000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,9) true 433,[((-90027/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 346,[((-324149/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,8) true 28,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,4,9) true 9,[((-7339/40000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 10,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 430,[((-128177/1000000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.pentagon (4,7,6,2,3) true false (.original (.scalar 377)),[((-672151/1000000),[]),((672151/1000000),[1]),((350849/1000000),[1,2]),((-1023/1000),[1,9]),((672151/1000000),[2,3]),((-1023/1000),[2,8]),((1023/1000),[9])]⟩,
   ⟨.pentagon (6,3,4,9,1) true false (.original (.scalar 409)),[((-1023/1000),[0]),((112387/200000),[0,6]),((92213/200000),[0,12]),((-1023/1000),[2,12]),((-112387/200000),[6,13]),((112387/200000),[7,12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (0,6,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,2,7,9) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,6,4) [7] false) true,[((-449/1000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,7]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.quadSupport (7,1,2,8) true (.original (.scalar 340)) [6] (.opposite [] [6] (149/20)),[((-12499/25000),[0,1]),((-19289/100000),[0,8]),((13857/20000),[0,10]),((-19289/100000),[1,9]),((13857/20000),[1,11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,1,2,8) [6] true (.opposite [] [6] (149/20)),(1,3,8),(1,2,3),(2,3,8),false,true,false,(13857/20000),407,11⟩,[((-13085551087537203/50000000000000000),[]),((18378404313/50000000000),[0]),((-669531/1000000),[0,1]),((15098145687/50000000000),[0,10]),((-23319/1000000),[1,2]),((13857/20000),[1,11]),((19544354313/50000000000),[2,10]),((-19544354313/50000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,2,7,1) [6] true (.opposite [] [6] (149/20)),(1,2,5),(2,5,7),(1,5,7),false,false,true,(13857/20000),13,400⟩,[((-24492573/500000000),[]),((-10383/62500),[0,1]),((-263361/500000),[0,4]),((13857/20000),[0,8]),((9141/125000),[1,5]),((93/1000),[1,9]),((11997/20000),[4,9]),((-11997/20000),[5,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,2,9,1) [6] true (.opposite [] [6] (149/20)),(1,2,5),(2,5,9),(1,5,9),false,false,true,(13857/20000),144,435⟩,[((-39747011931/200000000000),[]),((-313581/1000000),[0,1]),((-379269/1000000),[0,4]),((13857/20000),[0,12]),((-105207/500000),[1,5]),((104799/200000),[1,13]),((33771/200000),[4,13]),((-33771/200000),[5,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,7,9) [6] true (.standard 0),(1,2,9),(1,2,7),(1,7,9),true,true,true,(2697/5000),432,414⟩,[((-23149910063/100000000000),[]),((-436971/1000000),[0,1]),((-66917/500000),[0,8]),((114161/200000),[0,12]),((202783/500000),[1,9]),((6281/200000),[1,13]),((2697/5000),[8,13]),((-2697/5000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,7,9,1) [6] true (.opposite [6] [] (149/20)),(1,2,7),(2,7,9),(1,2,9),true,true,true,(13857/20000),414,42⟩,[((-10616973/200000000),[]),((-93/1000),[0,1]),((-11997/20000),[0,8]),((13857/20000),[0,12]),((-5809/200000),[1,9]),((24409/200000),[1,13]),((114161/200000),[8,13]),((-114161/200000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,9) [7] true (.opposite [7] [] (149/20)),(2,3,9),(2,3,4),(2,4,9),true,true,true,(13857/20000),32,69⟩,[((44844395289279/250000000000000),[]),((217190431443/500000000000),[1]),((-64190431443/500000000000),[1,2]),((-153/500),[1,13]),((-129234568557/500000000000),[2,3]),((7737/20000),[2,12]),((13857/20000),[3,13]),((-13857/20000),[12]),((-7737/20000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,5,2,8) [6,7] true (.standard 1),(4,5,8),(2,4,5),(2,4,8),true,true,false,(53103/62500),418,394⟩,[((-4467828631/15625000000),[]),((-29947/62500),[1]),((-5789/15625),[1,5]),((53103/62500),[1,11]),((292627/1000000),[3,5]),((-771779/1000000),[3,11]),((-292627/1000000),[4]),((-77869/1000000),[4,11]),((77869/1000000),[5,10]),((771779/1000000),[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,2,8,4) [6,7] true (.standard 1),(2,4,5),(2,5,8),(4,5,8),true,false,true,(53103/62500),33,73⟩,[((-37970205175923/100000000000000),[]),((-60505377591/200000000000),[1]),((-78294622409/200000000000),[1,5]),((347/500),[1,11]),((109424222409/200000000000),[3,5]),((-53103/62500),[3,11]),((-109424222409/200000000000),[4]),((2432/15625),[4,11]),((-2432/15625),[5,10]),((53103/62500),[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,2,8) [7] true (.standard 0),(4,8,9),(2,4,9),(2,4,8),false,true,false,(2697/5000),78,348⟩,[((-24060191748924103/100000000000000000),[]),((17231996879/100000000000),[1]),((2697/5000),[1,11]),((-71171996879/100000000000),[1,13]),((-338057/1000000),[3,11]),((51037696879/100000000000),[3,13]),((338057/1000000),[10]),((201343/1000000),[10,13]),((-201343/1000000),[11,12]),((-51037696879/100000000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,5,6,3) [7] true (.standard 0),(3,4,5),(4,5,6),(3,4,6),true,true,true,(2697/5000),75,350⟩,[((8460478145959/80000000000000),[]),((-62503/200000),[2,3]),((-45377/200000),[2,4]),((2697/5000),[2,6]),((173884847/400000000),[3,5]),((-48878847/400000000),[3,7]),((-173884847/400000000),[4]),((264638847/400000000),[4,7]),((45377/200000),[5]),((-264638847/400000000),[5,6]),((48878847/400000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,0,2,8) true,(4,8,9),(2,4,8),(2,4,9),false,false,true,(1023/1000),78,416⟩,[((-1034769662623781/10000000000000000),[]),((31128003121/100000000000),[1]),((71171996879/100000000000),[1,11]),((-1023/1000),[1,13]),((16589003121/100000000000),[3,11]),((14539/100000),[3,13]),((-16589003121/100000000000),[10]),((87761/100000),[10,13]),((-87761/100000),[11,12]),((-14539/100000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,4,1) true,(1,2,8),(1,2,4),(2,4,8),true,true,false,(1023/1000),16,408⟩,[((-240838101/1000000000),[]),((-119219/1000000),[0,1]),((279/1000),[0,3]),((-159781/1000000),[0,10]),((-93/125),[1]),((863219/1000000),[1,11]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,7,1) true,(1,2,8),(1,2,7),(2,7,8),true,true,false,(1023/1000),16,414⟩,[((-31850919/200000000),[]),((34639/200000),[0,1]),((279/1000),[0,8]),((-90439/200000),[0,10]),((-93/125),[1,9]),((114161/200000),[1,11]),((-1023/1000),[8,11]),((1023/1000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (9,1,5,6,3) true,(1,3,9),(3,6,9),(1,6,9),true,false,true,(1023/1000),433,103⟩,[((-61313158431/500000000000),[]),((341947/1000000),[0]),((-1023/1000),[0,6]),((681053/1000000),[0,12]),((90027/500000),[2,6]),((161893/1000000),[2,12]),((421473/500000),[6,13]),((-90027/500000),[7]),((-421473/500000),[7,12]),((-161893/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,4,5) true,(2,5,8),(2,4,5),(2,4,8),false,true,false,(1023/1000),73,33⟩,[((-37970205175923/100000000000000),[]),((-95175777591/200000000000),[1]),((-43624222409/200000000000),[1,5]),((347/500),[1,11]),((109424222409/200000000000),[3,5]),((-1023/1000),[3,11]),((-109424222409/200000000000),[4]),((329/1000),[4,11]),((-329/1000),[5,10]),((1023/1000),[10])]⟩]

def polynomialsRootmppmmpmpp : List Polynomial := factorsRootmppmmpmpp.map PhysicalFactor.polynomial

theorem factorsRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : ∀ p ∈ polynomialsRootmppmmpmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmpmpp_sound S hp) (signsRootmppmmpmpp_sound S hp) (recordsRootmppmmpmpp_sound S hp)
  decide +kernel

def midRootmppmmpmpp : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootmppmmpmpp : Box := [((751079/1000000),(839893/1000000)),((751079/1000000),(839081/1000000)),((479919/1000000),(42783/62500)),((650781/1000000),(839081/1000000)),((13841/125000),(145929/1000000)),((91219/500000),(599997/1000000)),((435101/1000000),(4091/6250)),((119757/500000),(93969/200000)),((114513/250000),(678463/1000000)),((82369/125000),(839893/1000000)),((461841/500000),1),((110649/1000000),(319309/1000000)),((259633/1000000),(227731/500000)),((468299/500000),1)]

def cutsRootmppmmpmpp : List Cut := [
   ⟨30,2,false,(864871/1000000)⟩,
   ⟨52,7,false,(607763/1000000)⟩,
   ⟨58,8,true,(129139/500000)⟩,
   ⟨35,1,true,(170029/250000)⟩,
   ⟨35,4,false,(1159/6250)⟩,
   ⟨34,8,false,(727383/1000000)⟩,
   ⟨60,0,true,(170029/250000)⟩,
   ⟨65,8,true,(307799/1000000)⟩,
   ⟨72,8,true,(369603/1000000)⟩,
   ⟨66,2,false,(407367/500000)⟩,
   ⟨75,10,true,(71297/100000)⟩,
   ⟨76,10,true,(716299/1000000)⟩,
   ⟨78,7,false,(56311/100000)⟩,
   ⟨80,10,true,(720023/1000000)⟩,
   ⟨81,9,true,(553779/1000000)⟩,
   ⟨81,10,true,(361139/500000)⟩,
   ⟨83,10,true,(18261/25000)⟩,
   ⟨7,7,true,(225431/1000000)⟩,
   ⟨11,8,false,(362263/500000)⟩,
   ⟨17,8,false,(723363/1000000)⟩,
   ⟨19,6,true,(389269/1000000)⟩,
   ⟨33,1,false,(868827/1000000)⟩,
   ⟨33,2,true,(396479/1000000)⟩,
   ⟨33,10,true,(835783/1000000)⟩,
   ⟨33,11,false,(131001/250000)⟩,
   ⟨30,2,false,(179691/250000)⟩,
   ⟨44,3,true,(152943/250000)⟩,
   ⟨46,12,true,(187677/1000000)⟩,
   ⟨51,0,false,(865561/1000000)⟩,
   ⟨51,13,true,(854129/1000000)⟩,
   ⟨39,11,false,(52121/100000)⟩,
   ⟨56,4,true,(26861/250000)⟩,
   ⟨37,6,false,(341321/500000)⟩,
   ⟨48,9,true,(567943/1000000)⟩,
   ⟨57,5,true,(42929/250000)⟩,
   ⟨35,1,true,(684451/1000000)⟩,
   ⟨35,4,false,(36239/200000)⟩,
   ⟨42,7,false,(62091/125000)⟩,
   ⟨59,3,false,(868827/1000000)⟩,
   ⟨60,0,true,(684451/1000000)⟩,
   ⟨60,1,false,(865561/1000000)⟩,
   ⟨72,8,true,(389421/1000000)⟩,
   ⟨31,3,false,(865561/1000000)⟩,
   ⟨6,6,false,(34079/50000)⟩,
   ⟨7,7,true,(113091/500000)⟩,
   ⟨11,8,false,(178273/250000)⟩,
   ⟨17,8,false,(88577/125000)⟩,
   ⟨19,6,true,(200931/500000)⟩,
   ⟨54,11,true,(26861/250000)⟩,
   ⟨33,1,false,(847871/1000000)⟩,
   ⟨33,2,true,(50271/125000)⟩,
   ⟨33,10,true,(861009/1000000)⟩,
   ⟨33,11,false,(10601/25000)⟩,
   ⟨30,2,false,(716521/1000000)⟩,
   ⟨44,3,true,(623061/1000000)⟩,
   ⟨46,12,true,(50413/250000)⟩,
   ⟨51,0,false,(859921/1000000)⟩,
   ⟨51,13,true,(86541/100000)⟩,
   ⟨56,4,true,(108149/1000000)⟩,
   ⟨40,9,false,(859921/1000000)⟩,
   ⟨37,6,false,(166529/250000)⟩,
   ⟨48,9,true,(28871/50000)⟩,
   ⟨57,5,true,(176337/1000000)⟩,
   ⟨35,1,true,(88379/125000)⟩,
   ⟨35,4,false,(32897/200000)⟩,
   ⟨42,7,false,(482061/1000000)⟩,
   ⟨59,3,false,(847871/1000000)⟩,
   ⟨60,0,true,(88379/125000)⟩,
   ⟨72,8,true,(206033/500000)⟩,
   ⟨81,9,true,(144443/250000)⟩,
   ⟨7,7,true,(230089/1000000)⟩,
   ⟨11,8,false,(349259/500000)⟩,
   ⟨17,8,false,(691113/1000000)⟩,
   ⟨19,6,true,(412701/1000000)⟩,
   ⟨54,11,true,(54843/500000)⟩,
   ⟨33,1,false,(423373/500000)⟩,
   ⟨33,2,true,(213563/500000)⟩,
   ⟨33,10,true,(881673/1000000)⟩,
   ⟨33,11,false,(399081/1000000)⟩,
   ⟨30,2,false,(706287/1000000)⟩,
   ⟨44,3,true,(630707/1000000)⟩,
   ⟨46,12,true,(222757/1000000)⟩,
   ⟨51,0,false,(212807/250000)⟩,
   ⟨51,13,true,(111711/125000)⟩,
   ⟨56,4,true,(109253/1000000)⟩,
   ⟨40,9,false,(212807/250000)⟩,
   ⟨37,6,false,(165929/250000)⟩,
   ⟨48,9,true,(121317/200000)⟩,
   ⟨57,5,true,(88997/500000)⟩,
   ⟨35,1,true,(368163/500000)⟩,
   ⟨35,4,false,(153421/1000000)⟩,
   ⟨42,7,false,(477163/1000000)⟩,
   ⟨59,3,false,(423373/500000)⟩,
   ⟨60,0,true,(368163/500000)⟩,
   ⟨72,8,true,(439337/1000000)⟩,
   ⟨7,7,true,(235159/1000000)⟩,
   ⟨17,8,false,(687103/1000000)⟩,
   ⟨19,6,true,(53251/125000)⟩,
   ⟨54,11,true,(13729/125000)⟩,
   ⟨33,1,false,(844079/1000000)⟩,
   ⟨33,2,true,(23127/50000)⟩,
   ⟨33,10,true,(909003/1000000)⟩,
   ⟨33,11,false,(353579/1000000)⟩,
   ⟨30,2,false,(350437/500000)⟩,
   ⟨44,3,true,(640257/1000000)⟩,
   ⟨46,12,true,(248537/1000000)⟩,
   ⟨51,0,false,(105567/125000)⟩,
   ⟨51,13,true,(923551/1000000)⟩,
   ⟨56,4,true,(110119/1000000)⟩,
   ⟨40,9,false,(105567/125000)⟩,
   ⟨37,6,false,(659693/1000000)⟩,
   ⟨48,9,true,(320603/500000)⟩,
   ⟨57,5,true,(45057/250000)⟩,
   ⟨35,1,true,(740179/1000000)⟩,
   ⟨35,4,false,(474/3125)⟩,
   ⟨42,7,false,(7409/15625)⟩,
   ⟨59,3,false,(844079/1000000)⟩,
   ⟨60,0,true,(740179/1000000)⟩,
   ⟨72,8,true,(447609/1000000)⟩,
   ⟨66,2,false,(174843/250000)⟩,
   ⟨7,7,true,(9433/40000)⟩,
   ⟨13,7,true,(59029/250000)⟩,
   ⟨17,8,false,(683649/1000000)⟩,
   ⟨19,6,true,(42913/100000)⟩,
   ⟨54,11,true,(110179/1000000)⟩,
   ⟨33,1,false,(842157/1000000)⟩,
   ⟨33,2,true,(468117/1000000)⟩,
   ⟨33,10,true,(914087/1000000)⟩,
   ⟨33,11,false,(170717/500000)⟩,
   ⟨44,3,true,(641993/1000000)⟩,
   ⟨46,12,true,(252311/1000000)⟩,
   ⟨51,0,false,(210711/250000)⟩,
   ⟨51,13,true,(928023/1000000)⟩,
   ⟨56,4,true,(5517/50000)⟩,
   ⟨40,9,false,(210711/250000)⟩,
   ⟨37,6,false,(657853/1000000)⟩,
   ⟨48,9,true,(40449/62500)⟩,
   ⟨57,5,true,(45243/250000)⟩,
   ⟨35,1,true,(186183/250000)⟩,
   ⟨35,4,false,(149311/1000000)⟩,
   ⟨42,7,false,(472557/1000000)⟩,
   ⟨59,3,false,(842157/1000000)⟩,
   ⟨60,0,true,(186183/250000)⟩,
   ⟨72,8,true,(112961/250000)⟩,
   ⟨66,2,false,(693479/1000000)⟩,
   ⟨7,7,true,(236613/1000000)⟩,
   ⟨13,7,true,(237397/1000000)⟩,
   ⟨17,8,false,(13633/20000)⟩,
   ⟨19,6,true,(431287/1000000)⟩,
   ⟨54,11,true,(11043/100000)⟩,
   ⟨33,1,false,(420247/500000)⟩,
   ⟨33,2,true,(7418/15625)⟩,
   ⟨33,10,true,(919487/1000000)⟩,
   ⟨33,11,false,(329157/1000000)⟩,
   ⟨44,3,true,(321893/500000)⟩,
   ⟨46,12,true,(256487/1000000)⟩,
   ⟨51,0,false,(105151/125000)⟩,
   ⟨51,13,true,(932907/1000000)⟩,
   ⟨56,4,true,(22111/200000)⟩,
   ⟨40,9,false,(105151/125000)⟩,
   ⟨37,6,false,(656089/1000000)⟩,
   ⟨43,8,false,(681463/1000000)⟩,
   ⟨48,9,true,(523/800)⟩,
   ⟨57,5,true,(181751/1000000)⟩,
   ⟨35,1,true,(93519/125000)⟩,
   ⟨35,4,false,(36873/250000)⟩,
   ⟨42,7,false,(471103/1000000)⟩,
   ⟨59,3,false,(420247/500000)⟩,
   ⟨60,0,true,(93519/125000)⟩,
   ⟨72,8,true,(1821/4000)⟩,
   ⟨66,2,false,(688579/1000000)⟩,
   ⟨13,7,true,(9543/40000)⟩,
   ⟨17,8,false,(169979/250000)⟩,
   ⟨19,6,true,(43299/100000)⟩,
   ⟨54,11,true,(110649/1000000)⟩,
   ⟨33,1,false,(839081/1000000)⟩,
   ⟨33,2,true,(479919/1000000)⟩,
   ⟨33,10,true,(461841/500000)⟩,
   ⟨33,11,false,(319309/1000000)⟩,
   ⟨44,3,true,(645161/1000000)⟩,
   ⟨46,12,true,(259633/1000000)⟩,
   ⟨51,0,false,(839893/1000000)⟩,
   ⟨51,13,true,(468299/500000)⟩,
   ⟨56,4,true,(13841/125000)⟩,
   ⟨40,9,false,(839893/1000000)⟩,
   ⟨37,6,false,(4091/6250)⟩,
   ⟨43,8,false,(339629/500000)⟩,
   ⟨48,9,true,(82369/125000)⟩,
   ⟨57,5,true,(91219/500000)⟩,
   ⟨35,1,true,(751079/1000000)⟩,
   ⟨35,3,true,(650781/1000000)⟩,
   ⟨35,4,false,(145929/1000000)⟩,
   ⟨42,7,false,(93969/200000)⟩,
   ⟨59,3,false,(839081/1000000)⟩,
   ⟨60,0,true,(751079/1000000)⟩,
   ⟨72,8,true,(114513/250000)⟩,
   ⟨66,2,false,(42783/62500)⟩,
   ⟨13,7,true,(119757/500000)⟩,
   ⟨17,8,false,(678463/1000000)⟩,
   ⟨19,6,true,(435101/1000000)⟩]

theorem midRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : midRootmppmmpmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmpmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmpmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : boxRootmppmmpmpp.Holds x := by
  have hb := midRootmppmmpmpp_sound S hp
  have hf := factorsRootmppmmpmpp_sound S hp
  have b0 : Box.Holds [((170029/250000),(865561/1000000)),((170029/250000),(868827/1000000)),((396479/1000000),(179691/250000)),((152943/250000),(10993/12500)),((26861/250000),(1159/6250)),((1279/8000),(599997/1000000)),((389269/1000000),(14129/20000)),((225431/1000000),(56311/100000)),((369603/1000000),(723363/1000000)),((553779/1000000),(86261/100000)),((835783/1000000),1),((105749/1000000),(52121/100000)),((187677/1000000),(227731/500000)),((854129/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmpmpp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((684451/1000000),(859921/1000000)),((88379/125000),(847871/1000000)),((50271/125000),(716521/1000000)),((623061/1000000),(865561/1000000)),((108149/1000000),(36239/200000)),((176337/1000000),(599997/1000000)),((200931/500000),(166529/250000)),((113091/500000),(62091/125000)),((389421/1000000),(88577/125000)),((28871/50000),(859921/1000000)),((861009/1000000),1),((26861/250000),(10601/25000)),((50413/250000),(227731/500000)),((86541/100000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmmpmpp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((368163/500000),(212807/250000)),((368163/500000),(423373/500000)),((213563/500000),(706287/1000000)),((630707/1000000),(423373/500000)),((109253/1000000),(153421/1000000)),((88997/500000),(599997/1000000)),((412701/1000000),(165929/250000)),((235159/1000000),(477163/1000000)),((439337/1000000),(691113/1000000)),((121317/200000),(212807/250000)),((881673/1000000),1),((54843/500000),(399081/1000000)),((222757/1000000),(227731/500000)),((111711/125000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmmpmpp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((740179/1000000),(105567/125000)),((740179/1000000),(842157/1000000)),((468117/1000000),(174843/250000)),((640257/1000000),(844079/1000000)),((110119/1000000),(474/3125)),((45057/250000),(599997/1000000)),((42913/100000),(659693/1000000)),((59029/250000),(7409/15625)),((447609/1000000),(683649/1000000)),((320603/500000),(105567/125000)),((914087/1000000),1),((110179/1000000),(353579/1000000)),((248537/1000000),(227731/500000)),((923551/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootmppmmpmpp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((186183/250000),(105151/125000)),((186183/250000),(420247/500000)),((7418/15625),(693479/1000000)),((321893/500000),(842157/1000000)),((22111/200000),(149311/1000000)),((45243/250000),(599997/1000000)),((431287/1000000),(657853/1000000)),((237397/1000000),(472557/1000000)),((112961/250000),(13633/20000)),((40449/62500),(105151/125000)),((919487/1000000),1),((11043/100000),(329157/1000000)),((256487/1000000),(227731/500000)),((932907/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootmppmmpmpp.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((93519/125000),(839893/1000000)),((751079/1000000),(839081/1000000)),((479919/1000000),(688579/1000000)),((650781/1000000),(420247/500000)),((13841/125000),(145929/1000000)),((91219/500000),(599997/1000000)),((43299/100000),(4091/6250)),((9543/40000),(471103/1000000)),((1821/4000),(339629/500000)),((82369/125000),(839893/1000000)),((461841/500000),1),((110649/1000000),(319309/1000000)),((259633/1000000),(227731/500000)),((468299/500000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootmppmmpmpp.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((751079/1000000),(839893/1000000)),((751079/1000000),(839081/1000000)),((479919/1000000),(42783/62500)),((650781/1000000),(839081/1000000)),((13841/125000),(145929/1000000)),((91219/500000),(599997/1000000)),((435101/1000000),(4091/6250)),((119757/500000),(93969/200000)),((114513/250000),(678463/1000000)),((82369/125000),(839893/1000000)),((461841/500000),1),((110649/1000000),(319309/1000000)),((259633/1000000),(227731/500000)),((468299/500000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootmppmmpmpp.drop 192).take 8) (by decide +kernel)
  exact b6

def combinationRootmppmmpmpp : Combination := ⟨[.coordinate 2 true,.coordinate 10 false,.coordinate 10 true,.physical 60,.coordinate 12 false,.coordinate 0 true,.coordinate 6 false,.coordinate 1 true,.coordinate 13 false,.coordinate 5 true,.physical 59,.coordinate 7 true,.coordinate 11 true,.coordinate 1 false,.coordinate 12 true,.coordinate 0 false,.coordinate 5 false,.coordinate 8 false,.coordinate 2 false,.coordinate 3 false,.coordinate 4 false,.coordinate 7 false,.coordinate 4 true,.coordinate 9 false,.coordinate 6 true,.coordinate 13 true,.coordinate 3 true,.coordinate 9 true,.coordinate 11 false,.coordinate 8 true,.physical 55,.physical 33,.physical 45,.physical 28,.physical 38,.physical 49,.physical 50,.physical 51,.physical 56,.physical 36,.physical 47,.physical 40,.physical 37,.physical 53,.physical 43,.physical 48,.physical 41,.physical 35,.physical 29,.physical 34,.physical 63,.physical 69,.physical 0,.physical 70,.physical 64,.physical 71,.physical 68,.physical 73,.physical 66,.physical 67,.physical 1,.physical 74,.physical 2,.physical 77,.physical 79,.physical 82,.physical 32,.physical 3,.physical 5,.physical 4,.physical 8,.physical 9,.physical 10,.physical 12,.physical 14,.physical 15,.physical 16,.physical 18,.physical 20,.physical 21,.physical 22,.physical 23,.physical 24,.physical 25,.physical 26,.physical 27,.physical 62,.physical 61],
   [(17,[0,1]),
    (1,[2,3]),
    (8,[3,4]),
    (7,[5,5,6]),
    (2,[4,5,7]),
    (26,[5,7,8]),
    (8,[3,5,7]),
    (21,[5,9,10]),
    (34,[4,5,11]),
    (7,[2,5,8]),
    (11,[5,12,13]),
    (2,[5,8,14]),
    (4,[5,10,15]),
    (5,[5,13,16]),
    (8,[5,13,17]),
    (4,[5,10,13]),
    (7,[5,6,18]),
    (3,[5,10,18]),
    (3,[5,17,19]),
    (7,[5,10,20]),
    (1,[4,5,16]),
    (3,[4,5,6]),
    (30,[5,6,8]),
    (4,[3,5,6]),
    (27,[5,10,21]),
    (2,[5,8,17]),
    (31,[1,7,22]),
    (1,[7,11,18]),
    (4,[4,7,11]),
    (1,[7,13,16]),
    (1,[7,16,18]),
    (11,[6,7,18]),
    (1,[3,7,18]),
    (1,[7,16,23]),
    (1,[4,7,16]),
    (37,[0,15,22]),
    (18,[0,17,22]),
    (1,[0,1,9]),
    (16,[0,9,10]),
    (14,[0,1,24]),
    (3,[0,1,14]),
    (1,[0,1,25]),
    (16,[0,1,15]),
    (5,[0,1,20]),
    (1,[0,1,21]),
    (4,[0,3,4]),
    (3,[8,22,26]),
    (7,[8,9,26]),
    (1,[2,8,26]),
    (1,[8,18,26]),
    (1,[8,17,26]),
    (1,[15,22,24]),
    (14,[13,22,27]),
    (3,[6,12,22]),
    (8,[15,22,25]),
    (8,[15,15,22]),
    (10,[13,15,22]),
    (10,[15,17,22]),
    (3,[1,21,22]),
    (1,[9,10,11]),
    (19,[2,9,10]),
    (14,[2,3,9]),
    (1,[9,12,13]),
    (15,[9,10,25]),
    (13,[9,10,28]),
    (3,[4,9,10]),
    (2,[12,13,24]),
    (7,[12,19,24]),
    (1,[4,11,28]),
    (5,[12,13,29]),
    (5,[1,13,27]),
    (3,[3,10,27]),
    (1,[2,10,25]),
    (2,[2,3,15]),
    (2,[2,10,18]),
    (15,[2,3,18]),
    (31,[2,3,20]),
    (7,[2,6,8]),
    (7,[2,10,21]),
    (4,[13,14,18]),
    (1,[14,17,18]),
    (2,[8,14,18]),
    (3,[8,13,25]),
    (16,[10,18,25]),
    (5,[1,16,25]),
    (1,[10,23,25]),
    (2,[13,15,15]),
    (1,[13,13,15]),
    (7,[1,15,20]),
    (18,[1,15,16]),
    (3,[1,15,21]),
    (1,[3,4,15]),
    (16,[8,13,20]),
    (2,[6,13,16]),
    (7,[13,16,17]),
    (7,[1,13,16]),
    (5,[10,17,18]),
    (5,[8,20,28]),
    (7,[10,20,28]),
    (3,[3,20,28]),
    (7,[4,6,28]),
    (1,[6,8,28]),
    (4,[3,6,28]),
    (1,[10,10,21]),
    (2,[3,4,28]),
    (1,[3,10,28]),
    (5,[3,8,10]),
    (3,[8,30]),
    (14,[31]),
    (25,[26,31]),
    (3,[22,31]),
    (18,[24,31]),
    (14,[29,31]),
    (5,[2,31]),
    (4,[14,31]),
    (11,[25,31]),
    (9,[15,31]),
    (27,[16,31]),
    (1,[21,31]),
    (12,[29,32]),
    (2,[27,32]),
    (12,[13,32]),
    (11,[19,32]),
    (1,[21,32]),
    (34,[8,33]),
    (12,[34]),
    (28,[9,34]),
    (4,[24,34]),
    (8,[13,34]),
    (3,[20,34]),
    (2,[1,35]),
    (1,[8,36]),
    (9,[37]),
    (5,[7,37]),
    (18,[22,37]),
    (1,[9,37]),
    (8,[24,37]),
    (34,[11,37]),
    (13,[29,37]),
    (2,[2,37]),
    (90,[25,37]),
    (14,[23,37]),
    (20,[38]),
    (37,[0,38]),
    (26,[26,38]),
    (5,[2,38]),
    (4,[25,38]),
    (5,[15,38]),
    (13,[17,38]),
    (55,[28,38]),
    (18,[4,38]),
    (8,[5,39]),
    (4,[4,39]),
    (15,[40]),
    (8,[26,40]),
    (1,[20,40]),
    (1,[4,40]),
    (13,[11,41]),
    (14,[42]),
    (1,[26,42]),
    (4,[2,42]),
    (13,[23,42]),
    (1,[28,42]),
    (15,[29,43]),
    (3,[14,43]),
    (7,[13,43]),
    (18,[44]),
    (10,[2,44]),
    (47,[25,44]),
    (12,[16,44]),
    (7,[45]),
    (15,[24,45]),
    (37,[2,45]),
    (1,[14,45]),
    (3,[25,45]),
    (18,[20,45]),
    (19,[46]),
    (14,[7,46]),
    (32,[2,46]),
    (31,[25,46]),
    (12,[21,46]),
    (6,[47]),
    (22,[5,47]),
    (8,[7,47]),
    (44,[0,47]),
    (1,[11,47]),
    (11,[27,47]),
    (41,[28,47]),
    (18,[4,47]),
    (15,[10,48]),
    (2,[11,49]),
    (5,[1,50]),
    (8,[1,51]),
    (100,[8,52]),
    (54,[1,53]),
    (2,[54]),
    (2,[5,54]),
    (17,[26,54]),
    (4,[25,54]),
    (2,[6,54]),
    (21,[17,54]),
    (2,[23,54]),
    (4,[1,55]),
    (1,[10,56]),
    (1,[8,57]),
    (7,[6,58]),
    (14,[17,58]),
    (2,[1,59]),
    (17,[8,60]),
    (15,[3,61]),
    (20,[8,62]),
    (30,[10,62]),
    (15,[3,62]),
    (3,[3,63]),
    (2,[3,64]),
    (3,[1,65]),
    (2,[2,66]),
    (19,[25,66]),
    (3,[20,66]),
    (9,[17,66]),
    (4,[10,67]),
    (1,[1,68]),
    (2,[3,69]),
    (3,[3,70]),
    (13,[23,71]),
    (5,[3,72]),
    (6,[3,73]),
    (7,[8,74]),
    (9,[3,75]),
    (4,[6,76]),
    (1,[4,76]),
    (2,[3,77]),
    (38,[8,78]),
    (5,[15,79]),
    (14,[13,79]),
    (32,[8,80]),
    (7,[3,81]),
    (30,[1,82]),
    (1,[10,83]),
    (29,[6,84]),
    (14,[3,85]),
    (2,[3,86]),
    (3,[8,87])]⟩

theorem terminalRootmppmmpmpp_checked : combinationRootmppmmpmpp.check polynomialsRootmppmmpmpp boxRootmppmmpmpp = true := by decide +kernel

theorem caseRootmppmmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmpmpp) : False :=
  Combination.false_of_check (boxRootmppmmpmpp_sound S hp) (factorsRootmppmmpmpp_sound S hp) terminalRootmppmmpmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
