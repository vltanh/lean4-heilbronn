module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmmpmp

/-! Exact signed and affine deductions for rootmppmmpmpm. -/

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

def pathRootmppmmpmpm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (3,5,6) true,Bracket.fact (4,5,7) false]

def inputRootmppmmpmpm : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : inputRootmppmmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpm) (by decide +kernel) hp))) (boxRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootmppmmpmpm : List SignStep := [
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
   .capacity ⟨(1,4,5),[7],6,Bracket.fact (4,5,6) true⟩ false (2167504733/3125000000) .box,
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,9⟩ (Bracket.fact (5,6,9) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false)]

def tableRootmppmmpmpm : List SFact := conclusions (initial ++ pathRootmppmmpmpm) traceRootmppmmpmpm

theorem signsRootmppmmpmpm_checked :
    replaySigns inputRootmppmmpmpm (initial ++ pathRootmppmmpmpm) traceRootmppmmpmpm = some tableRootmppmmpmpm := by decide +kernel

theorem signsRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : AllHold (SFact.Holds V) tableRootmppmmpmpm :=
  S.stage_signs hp (inputRootmppmmpmpm_sound S hp) signsRootmppmmpmpm_checked

def seedsRootmppmmpmpm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(698703489/2500000000)),
   (.floor (0,1,4) false,(698703489/2500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(2458269/12500000)),
   (.floor (0,2,4) true,(26433/50000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(11044685421/25000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 1,(428087/1000000)),
   (.floor (1,2,3) true,(19544354313/50000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.ancestor ⟨129,true,(36063/125000)⟩ 2,(36063/125000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,5) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(129234568557/500000000000)),
   (.ancestor ⟨245,true,(376231/1000000)⟩ 3,(376231/1000000)),
   (.ancestor ⟨248,true,(8539/62500)⟩ 4,(8539/62500)),
   (.ancestor ⟨249,true,(306873/1000000)⟩ 5,(306873/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 6,(119711/1000000)),
   (.ancestor ⟨456,true,(141207/1000000)⟩ 7,(141207/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,5,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 8,(12089/15625)),
   (.cap (0,1,6) false .box,(155376613/250000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,4,8) false .box,(47204736683/50000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 9,(721/1000)),
   (.ancestor ⟨124,false,(878263/1000000)⟩ 10,(878263/1000000)),
   (.cap (1,2,8) true .box,(2309589911/3125000000)),
   (.cap (1,2,9) true .box,(32764965959/50000000000)),
   (.cap (1,3,9) true .box,(13567316923/25000000000)),
   (.cap (1,4,5) false .box,(2167504733/3125000000)),
   (.cap (1,4,8) false .box,(10540810623/12500000000)),
   (.cap (1,4,9) true .box,(1823449491/5000000000)),
   (.cap (1,8,9) true .box,(331979944941/500000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 11,(153/500)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.ancestor ⟨247,false,(506263/1000000)⟩ 12,(506263/1000000)),
   (.cap (2,4,8) false .box,(23567/50000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,9) false .box,(5647565417/8000000000)),
   (.cap (2,8,9) true .box,(114199321/156250000)),
   (.cap (3,4,5) true .box,(264638847/400000000)),
   (.cap (3,5,8) true .box,(6921894029/10000000000)),
   (.cap (4,5,8) true .box,(79319429623/100000000000)),
   (.cap (4,5,9) false .box,(520023933/800000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootmppmmpmpm : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨129,true,(36063/125000)⟩,
   ⟨245,true,(376231/1000000)⟩,
   ⟨248,true,(8539/62500)⟩,
   ⟨249,true,(306873/1000000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨456,true,(141207/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨124,false,(878263/1000000)⟩,
   ⟨234,false,(153/500)⟩,
   ⟨247,false,(506263/1000000)⟩]

theorem seedsRootmppmmpmpm_checked :
    (seedsRootmppmmpmpm.all (fun (b,v) => b.check inputRootmppmmpmpm tableRootmppmmpmpm ancestorsRootmppmmpmpm v)) = true := by decide +kernel

private theorem ancestorRootmppmmpmpmValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue1 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue2 :
    recordAt recordsRootmppmmpmp 69 = (⟨129,true,(36063/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue3 :
    recordAt recordsRootmppmmpmp 73 = (⟨245,true,(376231/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue4 :
    recordAt recordsRootmppmmpmp 57 = (⟨248,true,(8539/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue5 :
    recordAt recordsRootmppmmpmp 76 = (⟨249,true,(306873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue6 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue7 :
    recordAt recordsRootmppmmpmp 53 = (⟨456,true,(141207/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue8 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue9 :
    recordAt recordsRootmppmmpmp 33 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue10 :
    recordAt recordsRootmppmmpmp 62 = (⟨124,false,(878263/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue11 :
    recordAt recordsRootmppmmpmp 34 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootmppmmpmpmValue12 :
    recordAt recordsRootmppmmpmp 65 = (⟨247,false,(506263/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : RecordsHold A ancestorsRootmppmmpmpm := by
  intro i hi
  have h : i < 13 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 135)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 121)
  · change (⟨129,true,(36063/125000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue2 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 69)
  · change (⟨245,true,(376231/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue3 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 73)
  · change (⟨248,true,(8539/62500)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue4 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 57)
  · change (⟨249,true,(306873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue5 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 76)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 138)
  · change (⟨456,true,(141207/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue7 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 53)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 120)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue9 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 33)
  · change (⟨124,false,(878263/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue10 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 62)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue11 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 34)
  · change (⟨247,false,(506263/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootmppmmpmpmValue12 ▸ (S.area_record (recordsRootmppmmpmp_sound S (scope_sound (earlier := pathRootmppmmpmp) (later := pathRootmppmmpmpm) (by decide +kernel) hp)) 65)

def stepsRootmppmmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [37,18,42,16,72],⟨246,true,(142043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [33,22,46,15,78],⟨138,true,(203593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [36,22,46,16,75],⟨234,true,(121741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [35,25,51,16,74],⟨247,true,(143499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,4,5⟩)) [39,25,51,19,80],⟨157,true,(12813/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [16,48,24,32,17,44,79],⟨136,true,(12813/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 7)) [18,51,40,24,19,50,79],⟨167,true,(95631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 2 6 9)) [18,52,42,24,21,50,79],⟨169,true,(59861/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,54,7,30,1,43,70],⟨79,true,(115169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [90,70,18],⟨146,false,(32161/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [40,18,96],⟨127,true,(281631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [42,18,97],⟨129,true,(152861/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [51,25,94],⟨145,true,(36063/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [90,38,50],⟨245,true,(301/800)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [93,43,54],⟨249,true,(329499/1000000)⟩⟩,
   ⟨.support (.pentagon (0,4,3,8,2) false) [7,65],⟨48,true,(155807/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [15],⟨134,false,(609113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [92],⟨124,false,(878259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [56,17,8,2,62,69],⟨235,false,(674361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,true⟩) [56,17,8,2,63,107],⟨245,false,(773587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [59,27,12,2,58,99],⟨145,false,(638399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,8,9,true⟩) [69,32,95,18,77,84,49],⟨689,false,(61253/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,0,1,false⟩) [72,42,97,18,56,61],⟨16,false,(610957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,1,4,false⟩) [72,42,97,18,107,26],⟨146,false,(19243/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,2,4,false⟩) [72,42,97,18,16,104],⟨246,true,(72627/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,9,true⟩) [72,42,97,18,76,82],⟨469,false,(37867/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [106,45,25,23,27,48,50],⟨567,true,(2509/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [110,51,94,25,16,103],⟨247,true,(15591/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [108,48,38,32,16,22,102],⟨146,true,(168771/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,100,23,94],⟨167,true,(30081/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [108,48,38,32,117,45,51],⟨467,true,(4067/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,114,101,26,28],⟨169,true,(131829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,1,true⟩) [115,55,54,120,1,3,5],⟨17,true,(6007/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,120,102,27,28],⟨157,true,(123009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,119],⟨127,true,(76581/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,121],⟨129,true,(317829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,123],⟨145,true,(309009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [114,38,50],⟨245,true,(379461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [117,43,54],⟨249,true,(34191/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,9⟩)) [125,118,18,26,107],⟨169,true,(131999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [92,20,33,16,69],⟨248,true,(68313/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [128,18,42,16,72],⟨246,true,(18377/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [127,25,51,16,110],⟨247,true,(78189/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [42,18,129],⟨129,true,(317999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [131,38,50],⟨245,true,(381223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [132,43,54],⟨249,true,(171189/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [112,27,12,2,56,18],⟨125,false,(104799/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [112,27,12,2,58,113],⟨145,false,(315943/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [112,27,12,2,9,20,41],⟨258,true,(3791/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [112,27,12,2,98,30,55],⟨579,true,(48187/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,9,true⟩) [107,131,118,18,133,26],⟨169,true,(4127/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,2,4,false⟩) [72,42,140,18,16,135],⟨246,true,(73541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [137,51,123,25,107,17],⟨127,false,(12121/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,3,false⟩) [137,51,123,25,15,92,31],⟨237,true,(92249/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [137,51,123,25,16,134],⟨247,true,(158249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,124,23,123],⟨167,true,(126557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [108,48,38,32,144,45,51],⟨467,true,(50999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,141,133,26,28],⟨169,true,(13407/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,146,126,27,28],⟨157,true,(31539/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,145],⟨127,true,(312557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,147],⟨129,true,(32007/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,148],⟨145,true,(78039/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [141,38,50],⟨245,true,(381289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [144,43,54],⟨249,true,(344249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [54,51,139],⟨459,true,(141187/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [153,18,42,16,72],⟨246,true,(36837/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,7⟩)) [152,25,51,16,137],⟨247,true,(158259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [155,38,50],⟨245,true,(76311/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [156,43,54],⟨249,true,(344259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,7,false⟩) [142,40,145,18,122,64],⟨67,false,(251373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,1,3,false⟩) [142,40,145,18,69,23],⟨136,false,(485451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,2,4,false⟩) [72,42,147,18,16,158],⟨246,true,(147349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [137,51,148,25,16,157],⟨247,true,(79149/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [108,48,38,32,16,22,151],⟨146,true,(85201/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,149,23,148],⟨167,true,(127851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [108,48,38,32,162,45,51],⟨467,true,(20401/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,161,150,26,28],⟨169,true,(8403/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,165,151,27,28],⟨157,true,(126639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,164],⟨127,true,(313851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,166],⟨129,true,(5007/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,167],⟨145,true,(312639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [162,43,54],⟨249,true,(172149/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [54,165,55],⟨469,true,(57601/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [171,18,42,16,72],⟨246,true,(29471/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [130,47,171,46,78],⟨489,true,(146163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [173,38,50],⟨245,true,(190781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,3,false⟩) [112,27,12,2,57,160],⟨135,false,(685821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [107,173,163,18,0,7],⟨26,true,(12859/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,1,3,true⟩) [107,162,25,168,15,106],⟨137,false,(78687/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,4,false⟩) [137,51,167,25,16,175],⟨247,true,(158299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,168,23,167],⟨167,true,(4003/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,173,169,26,28],⟨169,true,(134517/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,165,170,27,28],⟨157,true,(63357/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [40,177,13],⟨27,true,(36109/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,180],⟨127,true,(19631/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,181],⟨129,true,(320517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,182],⟨145,true,(156357/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [179,43,54],⟨249,true,(344299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [46,184,130,23,33,25,78],⟨178,true,(2582/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 3 4)) [15,172,92,181,22,42,107],⟨369,true,(44093/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,1,8,false⟩) [142,40,180,18,71,188],⟨168,false,(486887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,4,false⟩) [142,40,180,18,22,92,45],⟨346,true,(1994/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,8,false⟩) [137,51,182,25,20,130,138],⟨278,true,(147591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [108,48,38,32,16,22,186],⟨146,true,(340881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,184,23,182],⟨167,true,(6407/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,173,185,26,28],⟨169,true,(134529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [88,139,54,51,191,48,189],⟨367,true,(5503/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,165,186,27,28],⟨157,true,(5069/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,194],⟨127,true,(15707/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,195],⟨129,true,(320529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,197],⟨145,true,(12509/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 4 5 6 9)) [50,199,172,17,154,18,107],⟨569,true,(111933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [46,198,130,23,33,25,78],⟨178,true,(82631/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [53,25,202],⟨148,true,(175631/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,6,9))) [38,42,201],⟨259,true,(297933/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [193,106],⟨136,true,(68957/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,8,false⟩) [112,27,12,2,60,190],⟨158,false,(17151/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,4,false⟩) [142,40,194,18,22,92,45],⟨346,true,(127619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,8,true⟩) [72,42,195,18,203,130,174],⟨468,true,(4211/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,9,false⟩) [137,51,197,25,199,82,204],⟨279,false,(454953/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,5,false⟩) [113,165,194,25,176,85,48],⟨357,false,(140789/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [108,48,38,32,16,22,200],⟨146,true,(170441/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,198,23,197],⟨167,true,(32037/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,9,true⟩) [109,50,38,173,199,26,28],⟨169,true,(33633/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [115,55,54,165,200,27,28],⟨157,true,(126727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,212],⟨127,true,(78537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 6)) [42,18,213],⟨129,true,(80133/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [51,25,214],⟨145,true,(312727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [15,26,216,22,107],⟨139,true,(8951/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,8,9⟩)) [130,216,187,20,107],⟨289,true,(79619/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [46,215,130,23,33,25,78],⟨178,true,(10329/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [107,215,25],⟨247,false,(471111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [53,25,220],⟨148,true,(10977/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,4,false⟩) [112,27,12,2,11,22,207],⟨345,true,(41421/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,4,8,true⟩) [112,27,12,2,105,222,208],⟨458,true,(218063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,4,true⟩) [107,173,211,18,106,78],⟨346,false,(85393/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [107,179,25,215,71,81],⟨278,false,(565043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,4,5,false⟩) [107,179,25,215,137,175],⟨457,false,(298549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),6,4,7,true⟩) [72,42,213,18,25,221,54],⟨467,false,(155497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,6,false⟩) [113,165,212,25,160,225],⟨367,false,(399963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [108,48,38,32,16,22,217],⟨146,true,(340883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [108,48,38,32,215,23,214],⟨167,true,(128149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [107,18,230],⟨246,false,(55547/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [40,18,231],⟨127,true,(314149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,8,9⟩)) [20,26,216,222,107],⟨189,true,(78871/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [33,223,31,46,78],⟨358,true,(135149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [107,233,25],⟨247,false,(47111/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,true⟩) [107,173,230,18,69,78],⟨236,false,(39721/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,3,true⟩) [107,179,25,233,69,78],⟨237,false,(496209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,6,false⟩) [137,51,214,25,18,232,38],⟨267,false,(71549/250000)⟩⟩]

def recordsRootmppmmpmpm : Array Endpoint := recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 150

private theorem areaRootmppmmpmpmSlice0 :
    runArea tableRootmppmmpmpm (seedRecords seedsRootmppmmpmpm) ((stepsRootmppmmpmpm.drop 0).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 20) := by decide +kernel

private theorem areaRootmppmmpmpmSlice1 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 20) ((stepsRootmppmmpmpm.drop 20).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 40) := by decide +kernel

private theorem areaRootmppmmpmpmSlice2 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 40) ((stepsRootmppmmpmpm.drop 40).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 60) := by decide +kernel

private theorem areaRootmppmmpmpmSlice3 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 60) ((stepsRootmppmmpmpm.drop 60).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 80) := by decide +kernel

private theorem areaRootmppmmpmpmSlice4 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 80) ((stepsRootmppmmpmpm.drop 80).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 100) := by decide +kernel

private theorem areaRootmppmmpmpmSlice5 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 100) ((stepsRootmppmmpmpm.drop 100).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 120) := by decide +kernel

private theorem areaRootmppmmpmpmSlice6 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 120) ((stepsRootmppmmpmpm.drop 120).take 20) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 140) := by decide +kernel

private theorem areaRootmppmmpmpmSlice7 :
    runArea tableRootmppmmpmpm (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 140) ((stepsRootmppmmpmpm.drop 140).take 10) =
      some (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 150) := by decide +kernel

theorem recordsRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : RecordsHold A recordsRootmppmmpmpm := by
  have hsigns := signsRootmppmmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmpmpm_sound S hp) (ancestorsRootmppmmpmpm_sound S hp) seedsRootmppmmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 20) :=
    S.run_area hsigns hbase areaRootmppmmpmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 40) :=
    S.run_area hsigns h0 areaRootmppmmpmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 60) :=
    S.run_area hsigns h1 areaRootmppmmpmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 80) :=
    S.run_area hsigns h2 areaRootmppmmpmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 100) :=
    S.run_area hsigns h3 areaRootmppmmpmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 120) :=
    S.run_area hsigns h4 areaRootmppmmpmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 140) :=
    S.run_area hsigns h5 areaRootmppmmpmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootmppmmpmpm stepsRootmppmmpmpm 150) :=
    S.run_area hsigns h6 areaRootmppmmpmpmSlice7
  exact h7

def factorsRootmppmmpmpm : List PhysicalFactor := [
   ⟨.quadArea (2,8,9,1) false (.original (.scalar 84)) [6] 219 20 216 234,[((-22213701/500000000),[]),((-114199321/156250000),[0,1]),((78470517/312500000),[0,10]),((47977/100000),[0,12]),((78470517/312500000),[1,11]),((47977/100000),[1,13])]⟩,
   ⟨.quadArea (3,5,2,8) true (.original (.scalar 86)) [6] 31 235 33 138,[((-352563/31250000),[]),((2431894029/10000000000),[1,2]),((-6921894029/10000000000),[1,5]),((449/1000),[1,11]),((-2431894029/10000000000),[2,4]),((-449/1000),[4,11]),((2431894029/10000000000),[5]),((449/1000),[5,10])]⟩,
   ⟨.quadArea (4,5,2,8) true (.original (.scalar 87)) [6] 175 224 130 138,[((-258974583/15625000000),[]),((27500629623/100000000000),[1]),((-79319429623/100000000000),[1,5]),((129547/250000),[1,11]),((27500629623/100000000000),[3,5]),((-27500629623/100000000000),[4]),((-129547/250000),[4,11]),((129547/250000),[5,10])]⟩,
   ⟨.quadArea (4,9,5,6) true (.original (.scalar 115)) [7] 154 172 50 201,[((-15805723131/1000000000000),[]),((-19609/125000),[3,5]),((19609/125000),[3,13]),((19609/125000),[4]),((449/1000),[4,7]),((-37867/62500),[4,13]),((-449/1000),[5,6]),((37867/62500),[5,12]),((449/1000),[6,13]),((-449/1000),[7,12]),((-19609/125000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),5,7,9,false⟩,112,27,2,12,98,55,30⟩,[((-30872001/1000000000),[]),((93/1000),[0,8]),((-93/1000),[0,12]),((610957/1000000),[4,9]),((-610957/1000000),[4,13]),((-610957/1000000),[5,8]),((610957/1000000),[5,12]),((-93/1000),[6,9]),((93/1000),[6,13]),((93/1000),[7,8]),((-93/1000),[7,12]),((331957/1000000),[8,13]),((-331957/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,107,173,230,18,0,0,7⟩,[((-29471/200000),[0,1]),((-93/1000),[1]),((878259/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,1,2,false⟩,107,173,230,18,0,0,16⟩,[((-785259/1000000),[0,1]),((-93/1000),[0,3]),((878259/1000000),[0,6]),((-93/1000),[1]),((878259/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,1,4,false⟩,107,173,230,18,0,107,0⟩,[((260861366439/1000000000000),[]),((-340883/1000000),[0,1]),((-16793/31250),[0,3]),((878259/1000000),[0,6]),((340883/1000000),[1]),((878259/1000000),[3,7]),((-878259/1000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,1,9,false⟩,107,173,230,18,0,72,76⟩,[((9731882954108139/50000000000000000),[]),((-340883/1000000),[0,1]),((-93/1000),[0,3]),((878259/1000000),[0,6]),((-55547/125000),[0,12]),((340883/1000000),[1,13]),((93/1000),[3,13]),((-878259/1000000),[6,13]),((878259/1000000),[7,12]),((-93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,2,3,true⟩,107,173,230,18,69,0,78⟩,[((307152141/1000000000),[]),((29471/200000),[0]),((-29471/200000),[0,1]),((-93/1000),[1]),((-39869/62500),[1,2]),((878259/1000000),[1,7]),((-93/1000),[2,3]),((878259/1000000),[2,6]),((-878259/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,2,8,false⟩,107,173,230,18,20,0,130⟩,[((29471/200000),[0,1]),((-29471/200000),[0,10]),((93/1000),[1]),((-878259/1000000),[1,7]),((39869/62500),[1,11]),((93/1000),[3,11]),((-878259/1000000),[6,11]),((878259/1000000),[7,10]),((-93/1000),[10])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,4,5,true⟩,107,173,230,18,217,109,0⟩,[((229771584327/1000000000000),[]),((-29471/200000),[0,3]),((29471/200000),[0,4]),((340883/1000000),[1]),((-340883/1000000),[1,5]),((-390021/1000000),[3,5]),((878259/1000000),[3,7]),((390021/1000000),[4]),((-878259/1000000),[4,7]),((878259/1000000),[5,6]),((-878259/1000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,0,1,true⟩,107,179,25,233,0,0,1⟩,[((-93/1000),[0,1]),((-314149/1000000),[0,3]),((878259/1000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,5,8,true⟩,107,179,25,233,206,138,87⟩,[((24811990099800253/100000000000000000),[]),((-158299/1000000),[0,4]),((158299/1000000),[0,10]),((93/1000),[1,5]),((-93/1000),[1,11]),((314149/1000000),[3,5]),((-314149/1000000),[3,11]),((-314149/1000000),[4]),((878259/1000000),[4,9]),((-312811/1000000),[4,11]),((-878259/1000000),[5,8]),((312811/1000000),[5,10]),((878259/1000000),[8,11]),((-878259/1000000),[9,10]),((314149/1000000),[10])]⟩,
   ⟨.barycentric ⟨⟨(1,2,7),6,3,6,true⟩,142,40,231,18,205,237,196⟩,[((11594599621/100000000000),[]),((-93/1000),[0]),((93/1000),[0,6]),((128149/1000000),[1,2]),((-128149/1000000),[1,7]),((-314149/1000000),[2,6]),((93/1000),[2,8]),((93/1000),[6,9]),((314149/1000000),[7]),((-93/1000),[7,8]),((-93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,1,4,false⟩,72,42,213,18,0,107,26⟩,[((14700620548785381/50000000000000000),[]),((-33633/250000),[0,1]),((-21388365959/50000000000),[0,3]),((32764965959/50000000000),[0,6]),((-93/1000),[0,12]),((33633/250000),[1]),((32764965959/50000000000),[3,7]),((-93/1000),[3,13]),((-32764965959/50000000000),[6]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),6,3,8,true⟩,72,42,213,18,91,33,49⟩,[((-1556668034187/50000000000000),[]),((-93/1000),[0]),((93/1000),[0,10]),((33633/250000),[1,2]),((-33633/250000),[1,11]),((-32764965959/50000000000),[2,6]),((16738365959/50000000000),[2,10]),((93/1000),[2,12]),((32764965959/50000000000),[6,11]),((32764965959/50000000000),[7]),((-32764965959/50000000000),[7,10]),((93/1000),[10,13]),((-16738365959/50000000000),[11]),((-93/1000),[11,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,3,4),7,5,6,false⟩,106,45,25,23,27,48,50⟩,[((-30700509/1000000000),[]),((93/1000),[0,4]),((-93/1000),[0,6]),((93/1000),[2,4]),((-93/1000),[2,6]),((-93/1000),[3,5]),((93/1000),[3,7]),((93/1000),[4]),((330113/1000000),[4,7]),((-609113/1000000),[4,9]),((-93/1000),[5]),((-330113/1000000),[5,6]),((609113/1000000),[5,8]),((-93/1000),[6]),((609113/1000000),[6,9]),((93/1000),[7]),((-609113/1000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,2,4,false⟩,137,51,25,214,16,175,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((222943/500000),[1]),((93/1000),[1,5]),((-315943/500000),[1,9]),((-93/1000),[3,5]),((315943/500000),[3,9]),((93/1000),[4]),((-315943/500000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,5,4),7,3,8,true⟩,137,51,25,214,91,235,46⟩,[((-156408787/1000000000),[]),((-93/1000),[0]),((93/1000),[0,10]),((126727/1000000),[2,3]),((93/1000),[2,4]),((-315943/500000),[2,8]),((319159/1000000),[2,10]),((-126727/1000000),[3,11]),((-93/1000),[4,11]),((-93/1000),[5]),((93/1000),[5,10]),((315943/500000),[8,11]),((315943/500000),[9]),((-315943/500000),[9,10]),((126727/1000000),[10]),((-319159/1000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,4,true⟩,113,165,25,231,0,230,0⟩,[((65347/125000),[0,3]),((93/1000),[0,6]),((-19243/31250),[0,8]),((93/1000),[3,7]),((-19243/31250),[3,9]),((-93/1000),[6]),((19243/31250),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,5),6,1,9,true⟩,108,48,38,32,216,218,28⟩,[((-36768573/1000000000),[]),((93/1000),[0]),((93/1000),[0,1]),((93/1000),[0,4]),((-674361/1000000),[0,6]),((395361/1000000),[0,12]),((-93/1000),[1,13]),((93/1000),[2,12]),((-93/1000),[4,13]),((93/1000),[5,12]),((674361/1000000),[6,13]),((-674361/1000000),[7,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,5),6,4,7,false⟩,108,48,38,32,179,45,51⟩,[((-129768573/1000000000),[]),((-93/1000),[1]),((93/1000),[1,9]),((93/1000),[2,3]),((-93/1000),[2,8]),((93/1000),[3,5]),((-674361/1000000),[3,7]),((395361/1000000),[3,9]),((-93/1000),[4]),((93/1000),[4,9]),((-93/1000),[5,8]),((674361/1000000),[6]),((-674361/1000000),[6,9]),((674361/1000000),[7,8]),((-395361/1000000),[8]),((93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),6,1,2,false⟩,109,50,38,173,0,16,136⟩,[((1643353119/8000000000),[]),((-33327/62500),[0,1]),((-93/1000),[0,3]),((-29471/200000),[0,4]),((773587/1000000),[0,6]),((-93/1000),[1]),((-29471/200000),[1,5]),((773587/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),6,3,6,true⟩,109,50,38,173,237,207,48⟩,[((250865001/4000000000),[]),((141207/1000000),[1,2]),((-141207/1000000),[1,7]),((93/1000),[2,3]),((29471/200000),[2,4]),((-190781/500000),[2,6]),((-93/1000),[3,7]),((-29471/200000),[4,7]),((-29471/200000),[5]),((29471/200000),[5,6]),((93/1000),[6]),((190781/500000),[7])]⟩,
   ⟨.barycentric ⟨⟨(2,4,5),6,4,7,true⟩,109,50,38,173,236,0,227⟩,[((738747591/4000000000),[]),((141207/1000000),[1]),((-141207/1000000),[1,9]),((-29471/200000),[3,5]),((773587/1000000),[3,7]),((-19401/40000),[3,9]),((29471/200000),[4]),((-29471/200000),[4,9]),((29471/200000),[5,8]),((-773587/1000000),[6]),((773587/1000000),[6,9]),((-773587/1000000),[7,8]),((19401/40000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),6,4,5,true⟩,83,201,38,42,109,154,0⟩,[((2525066422872779/8000000000000000),[]),((111933/1000000),[1]),((-111933/1000000),[1,5]),((-4008101417/8000000000),[3,5]),((5647565417/8000000000),[3,7]),((-93/1000),[3,13]),((4008101417/8000000000),[4]),((-5647565417/8000000000),[4,7]),((93/1000),[4,13]),((5647565417/8000000000),[5,6]),((-93/1000),[5,12]),((-5647565417/8000000000),[6]),((93/1000),[12])]⟩,
   ⟨.endpoint (0,1,4) false 58,[((12089/15625),[]),((-1),[0,3])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 33,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,5) true 175,[((-190781/500000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,7,9) true 43,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,6) false 38,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) false 40,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 42,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 46,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 48,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (4,7,9) false 54,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 51,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,6) true 50,[((-141207/1000000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (4,6,7) false 165,[((-20401/200000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 172,[((-57601/200000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,6) true 18,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) true 23,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,5) false 217,[((-312727/1000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,4,6) false 230,[((-340883/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,9) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,8) true 29,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,1,7) false 122,[((-6007/40000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,5,6) false 12,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,6,7) true 116,[((-2509/25000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) true 55,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (6,2,3,4,7) true false (.original (.scalar 239)),[((1023/1000),[1]),((-1023/1000),[1,9]),((184201/250000),[3,7]),((71549/250000),[3,9]),((-184201/250000),[6]),((184201/250000),[6,9]),((-184201/250000),[7,8]),((-71549/250000),[8])]⟩,
   ⟨.pentagon (6,2,3,4,7) true true (.original (.scalar 228)),[((1023/1000),[1]),((-155497/500000),[1,7]),((-356003/500000),[1,9]),((1023/1000),[3,7]),((-1023/1000),[6]),((356003/500000),[6,9]),((-356003/500000),[7,8])]⟩,
   ⟨.pentagon (8,3,4,9,6) true true (.original (.scalar 111)),[((41047/100000),[2,6]),((61253/100000),[2,10]),((-1023/1000),[2,12]),((-41047/100000),[6,11]),((-41047/100000),[7]),((41047/100000),[7,10]),((-1023/1000),[10,13]),((-61253/100000),[11]),((1023/1000),[11,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (7,9,1,5,2) true false (.original (.scalar 209)),[((-454953/1000000),[1,5]),((-568047/1000000),[1,9]),((1023/1000),[1,13]),((568047/1000000),[4,9]),((-1023/1000),[4,13]),((-568047/1000000),[5,8]),((1023/1000),[5,12])]⟩,
   ⟨.pentagon (1,6,8,3,4) true true (.original (.scalar 106)),[((1023/1000),[0]),((-413887/1000000),[0,3]),((-609113/1000000),[0,6]),((1023/1000),[2,6]),((413887/1000000),[3,7]),((-413887/1000000),[6]),((-1023/1000),[7])]⟩,
   ⟨.pentagon (3,7,1,0,2) true false (.original (.scalar 238)),[((-526791/1000000),[1,2]),((1023/1000),[1,9])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,6,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (1,5,2,8) [6] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,10]),((-1),[1,5]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,7,9,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,13]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (4,9,5,6) [7] false) true,[((-449/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (4,9,5,8) [7] false) true,[((-449/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[4,11]),((-1),[4,13]),((-1),[5,10]),(1,[5,12]),(1,[10]),((-1),[12])]⟩,
   ⟨.spread (2,4,9,5) 6 7 4 5 false (1457/250),[((-135501/250000),[]),(1,[1]),((-1),[1,5]),(1,[3,7]),((-1),[3,9]),(1,[3,13]),((-1),[4,7]),(1,[4,9]),((-1),[4,13]),(1,[5,6]),((-1),[5,8]),(1,[5,12]),((-1),[6]),(1,[8]),((-1),[12])]⟩,
   ⟨.quadSupport (3,9,1,2) false (.original (.scalar 73)) [6] (.opposite [6] [6] 12),[((279/250),[0]),((-279/250),[0,1]),((13567316923/25000000000),[1,2]),((14332683077/25000000000),[1,13]),((14332683077/25000000000),[2,12]),((-14332683077/25000000000),[13])]⟩,
   ⟨.quadSupport (8,4,1,2) true (.original (.scalar 81)) [6,7] (.opposite [6] [6,7] (199/10)),[((-18507/10000),[0,1]),((23567/50000),[0,3]),((8621/6250),[0,10]),((18507/10000),[1]),((8621/6250),[3,11]),((-8621/6250),[10])]⟩,
   ⟨.quadSupport (8,7,1,2) true (.original (.scalar 226)) [6] (.opposite [6] [6] 12),[((-279/250),[0,1]),((565043/1000000),[0,8]),((550957/1000000),[0,10]),((279/250),[1,9]),((550957/1000000),[8,11]),((-550957/1000000),[9,10])]⟩,
   ⟨.quadSupport (8,9,1,2) true (.original (.scalar 84)) [6] (.opposite [6] [6] 12),[((-279/250),[0,1]),((60175679/156250000),[0,10]),((114199321/156250000),[0,12]),((279/250),[1,13]),((-60175679/156250000),[10,13]),((60175679/156250000),[11,12])]⟩,
   ⟨.quadSupport (4,1,5,6) true (.original (.scalar 113)) [7] (.standard 0),[((9547/125000),[0,3]),((-19243/31250),[0,4]),((2697/5000),[0,6]),((-9547/125000),[3,5]),((9547/125000),[4]),((2697/5000),[4,7]),((-2697/5000),[5,6])]⟩,
   ⟨.quadSupport (4,9,1,5) false (.original (.scalar 76)) [7] (.opposite [7] [] (149/20)),[((13857/20000),[0,3]),((-13857/20000),[0,4]),((-1823449491/5000000000),[3,5]),((-1640800509/5000000000),[3,13]),((1823449491/5000000000),[4]),((1640800509/5000000000),[4,13]),((-1640800509/5000000000),[5,12]),((1640800509/5000000000),[12])]⟩,
   ⟨.quadSupport (8,4,9,1) true (.original (.scalar 75)) [7] (.standard 0),[((-2697/5000),[0,3]),((2697/5000),[0,12]),((-3798310623/12500000000),[3,11]),((10540810623/12500000000),[3,13]),((3798310623/12500000000),[10]),((-3798310623/12500000000),[10,13]),((3798310623/12500000000),[11,12]),((-10540810623/12500000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,2,8,1) [5,6] true (.standard 1),(0,1,2),(0,2,8),(0,1,8),false,true,false,(53103/62500),0,65⟩,[((-14672773269/125000000000),[]),((-26853/62500),[0,1]),((53103/62500),[0,10]),((698703489/2500000000),[1,11])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,1,0,2) [5,6] true (.standard 1),(1,2,8),(0,1,8),(0,2,8),true,false,true,(53103/62500),71,4⟩,[((-933136682971597/3125000000000000),[]),((445621/1000000),[0,1]),((458512143/1562500000),[0,10]),((404027/1000000),[1,11])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,8,4,1) [7] true (.opposite [] [7] (149/20)),(0,1,8),(0,4,8),(0,1,4),false,false,false,(13857/20000),4,67⟩,[((-19071988147822441/50000000000000000),[]),((13857/20000),[0,3]),((12562236683/50000000000),[0,10]),((-404027/1000000),[3,11]),((404027/1000000),[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,2,3,7) [6] true (.standard 0),(0,2,7),(0,2,3),(0,3,7),true,true,true,(2697/5000),64,6⟩,[((-186487451555540751/1250000000000000000),[]),((75861287579/100000000000),[1,2]),((-4284231/12500000),[1,9]),((-2697/5000),[2,8]),((2697/5000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,0,2,8) [6] true (.standard 0),(0,8,9),(0,2,9),(2,8,9),true,true,true,(2697/5000),68,10⟩,[((-1092121990019714487141/2500000000000000000000),[]),((2697/5000),[1,11]),((44942127321/100000000000),[1,13]),((11044685421/25000000000),[10,13]),((-11044685421/25000000000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,8,4,9) [7] true (.standard 0),(0,8,9),(0,4,8),(0,4,9),true,false,true,(2697/5000),14,67⟩,[((-20207734112415421/50000000000000000),[]),((-428087/1000000),[3,11]),((2697/5000),[3,13]),((428087/1000000),[10]),((20234736683/50000000000),[10,13]),((-20234736683/50000000000),[11,12]),((-2697/5000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,2,3,1) [6] true (.opposite [] [6] (149/20)),(1,2,5),(2,3,5),(1,3,5),false,true,false,(13857/20000),136,31⟩,[((-29238921/200000000),[]),((13857/20000),[0]),((-8277/20000),[0,1]),((-279/1000),[0,4]),((104799/200000),[1,2]),((-22029/200000),[1,5]),((33771/200000),[2,4]),((-33771/200000),[5])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,1,5) [6] true (.standard 0),(2,3,5),(1,2,3),(1,2,5),true,true,false,(2697/5000),31,69⟩,[((-201159/1000000),[]),((279/1000),[0]),((651/2500),[0,1]),((-2697/5000),[0,4]),((2303/5000),[1,2]),((-721/1000),[1,5]),((-227/1250),[2,4]),((227/1250),[5])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,7,1,2) [6] true (.opposite [6] [6] 12),(2,3,7),(1,3,7),(1,2,3),true,true,true,(279/250),143,178⟩,[((-7258797063/100000000000),[]),((465751/500000),[0]),((-279/250),[0,1]),((92249/500000),[0,8]),((78687/200000),[1,2]),((144513/200000),[1,9]),((538067/1000000),[2,8]),((-538067/1000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,5,2,4) [6,7] true (.opposite [6,7] [6] (199/10)),(1,4,5),(1,2,5),(1,2,4),false,false,true,(18507/10000),137,17⟩,[((-29382699/500000000),[]),((-609407/500000),[0,1]),((93/1000),[0,3]),((562907/500000),[0,4]),((18507/10000),[1]),((-315943/500000),[1,5]),((17577/10000),[3,5]),((-17577/10000),[4])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,4,1,5) [6,7] true (.standard 1),(2,4,5),(1,2,4),(1,2,5),true,true,false,(53103/62500),109,16⟩,[((-268434689/500000000),[]),((76061/1000000),[0,1]),((773587/1000000),[0,3]),((-53103/62500),[0,4]),((617939/1000000),[1]),((-347/500),[1,5]),((-2432/15625),[3,5]),((2432/15625),[4])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,7,9) [6] true (.standard 0),(1,2,9),(1,2,7),(1,7,9),true,true,true,(2697/5000),216,142⟩,[((-971292093/5000000000),[]),((-193591/500000),[0,1]),((-54717/250000),[0,8]),((12121/20000),[0,12]),((80133/250000),[1,9]),((1333/20000),[1,13]),((2697/5000),[8,13]),((-2697/5000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,4,9,1) [7] true (.standard 0),(1,4,5),(4,5,9),(1,5,9),false,false,true,(2697/5000),217,88⟩,[((-162625524495291/800000000000000),[]),((88503933/800000000),[0,3]),((-520023933/800000000),[0,4]),((2697/5000),[0,12]),((-338685533/800000000),[3,5]),((312727/1000000),[3,13]),((338685533/800000000),[4]),((226673/1000000),[4,13]),((-226673/1000000),[5,12]),((-312727/1000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,5,2) [6] true (.opposite [6] [6] 12),(2,3,4),(3,4,5),(2,3,5),true,true,true,(279/250),92,85⟩,[((-165282150872627/400000000000000),[]),((181761153/400000000),[1]),((264638847/400000000),[1,2]),((-279/250),[1,5]),((133064753/400000000),[2,3]),((-994259/1000000),[2,4]),((121741/1000000),[3,5]),((-121741/1000000),[4]),((994259/1000000),[5])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,7,5,2) [6] true (.opposite [6] [6] 12),(2,3,7),(3,5,7),(2,3,5),true,false,true,(279/250),143,210⟩,[((-12987644461/125000000000),[]),((140789/250000),[1,2]),((-279/250),[1,5]),((138211/250000),[1,9]),((-465751/500000),[2,4]),((184173/500000),[2,8]),((-92249/500000),[4,9]),((465751/500000),[5]),((92249/500000),[5,8]),((-184173/500000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,5,8) [7] true (.standard 0),(4,8,9),(4,5,9),(4,5,8),false,false,true,(2697/5000),89,154⟩,[((-10048560723355373/50000000000000000),[]),((-17231996879/100000000000),[3,5]),((-141187/500000),[3,11]),((45469396879/100000000000),[3,13]),((17231996879/100000000000),[4]),((2697/5000),[4,11]),((-71171996879/100000000000),[4,13]),((-2697/5000),[5,10]),((71171996879/100000000000),[5,12]),((141187/500000),[10]),((128513/500000),[10,13]),((-128513/500000),[11,12]),((-45469396879/100000000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),64,0⟩,[((-53004546311479663131/250000000000000000000),[]),((-26438712421/100000000000),[0,1]),((1023/1000),[0,8]),((698703489/2500000000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (7,9,1,0,2) true,(2,7,9),(0,2,7),(0,7,9),true,true,true,(1023/1000),209,183⟩,[((-16427897877/125000000000),[]),((-11167/40000),[1,9]),((45883/62500),[1,13]),((36109/125000),[8,13]),((-36109/125000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (8,3,4,1,0) true,(0,3,8),(0,1,8),(1,3,8),false,false,false,(1023/1000),66,4⟩,[((-31272093827/100000000000),[]),((1023/1000),[0]),((-24899/100000),[0,10]),((404027/1000000),[2,10]),((-404027/1000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),159,3⟩,[((-70133067/500000000),[]),((-260127/500000),[0,6]),((1023/1000),[0,8]),((279/1000),[6,9]),((-279/1000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,0,2,3) true,(3,4,9),(2,3,4),(2,4,9),true,true,true,(1023/1000),47,78⟩,[((-326229/500000),[]),((93/100),[1]),((93/1000),[1,2]),((-1023/1000),[1,13]),((78/125),[2,3]),((-717/1000),[2,12]),((153/500),[3,13]),((-153/500),[12]),((717/1000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (7,1,5,6,3) true,(1,3,7),(3,6,7),(1,6,7),true,false,true,(1023/1000),23,229⟩,[((-37196559/1000000000),[]),((623037/1000000),[0]),((-1023/1000),[0,6]),((399963/1000000),[0,8]),((93/1000),[2,6]),((530037/1000000),[2,8]),((93/100),[6,9]),((-93/1000),[7]),((-93/100),[7,8]),((-530037/1000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,2,8,3,4) true,(2,4,6),(3,4,6),(2,3,6),true,true,true,(1023/1000),232,207⟩,[((48458147407/125000000000),[]),((-895381/1000000),[1]),((1023/1000),[1,2]),((-127619/1000000),[1,7]),((-55547/125000),[2,3]),((-9041/15625),[2,6]),((-90201/200000),[3,7]),((90201/200000),[6]),((9041/15625),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,7,5,6,3) true,(3,4,7),(3,4,6),(4,6,7),true,true,false,(1023/1000),45,225⟩,[((-108548549/200000000),[]),((100607/200000),[2,3]),((93/1000),[2,6]),((-119207/200000),[2,8]),((-93/100),[3,7]),((85393/200000),[3,9]),((93/100),[6]),((-1023/1000),[6,9]),((-93/1000),[7]),((1023/1000),[7,8]),((-85393/200000),[8]),((119207/200000),[9])]⟩]

def polynomialsRootmppmmpmpm : List Polynomial := factorsRootmppmmpmpm.map PhysicalFactor.polynomial

theorem factorsRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : ∀ p ∈ polynomialsRootmppmmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmpmpm_sound S hp) (signsRootmppmmpmpm_sound S hp) (recordsRootmppmmpmpm_sound S hp)
  decide +kernel

def midRootmppmmpmpm : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(503209/1000000)),((1279/8000),(599997/1000000)),((317131/1000000),(14129/20000)),((37733/200000),(63941/100000)),((112219/500000),(735521/1000000)),((253213/500000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootmppmmpmpm : Box := [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(248939/500000)),((32267/200000),(296117/500000)),((317131/1000000),(351969/500000)),((19459/100000),(73549/125000)),((247241/1000000),(706043/1000000)),((511051/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootmppmmpmpm : List Cut := [
   ⟨41,7,false,(627771/1000000)⟩,
   ⟨46,7,false,(117747/200000)⟩,
   ⟨40,8,false,(362211/500000)⟩,
   ⟨43,9,true,(127043/250000)⟩,
   ⟨38,8,false,(44201/62500)⟩,
   ⟨45,5,false,(592963/1000000)⟩,
   ⟨30,4,false,(248939/500000)⟩,
   ⟨94,8,true,(56821/250000)⟩,
   ⟨97,8,true,(246759/1000000)⟩,
   ⟨5,7,true,(19459/100000)⟩,
   ⟨34,6,false,(351969/500000)⟩,
   ⟨43,9,true,(510867/1000000)⟩,
   ⟨50,5,true,(32267/200000)⟩,
   ⟨38,8,false,(706043/1000000)⟩,
   ⟨45,5,false,(296117/500000)⟩,
   ⟨97,8,true,(247241/1000000)⟩,
   ⟨46,7,false,(73549/125000)⟩,
   ⟨43,9,true,(511051/1000000)⟩]

theorem midRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : midRootmppmmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : boxRootmppmmpmpm.Holds x := by
  have hb := midRootmppmmpmpm_sound S hp
  have hf := factorsRootmppmmpmpm_sound S hp
  have b0 : Box.Holds [((26433/50000),(10997/12500)),((26433/50000),(879439/1000000)),((93/250),(879759/1000000)),((26433/50000),(10993/12500)),((10571/100000),(248939/500000)),((32267/200000),(296117/500000)),((317131/1000000),(351969/500000)),((19459/100000),(73549/125000)),((247241/1000000),(706043/1000000)),((511051/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmpmpm.drop 0).take 18) (by decide +kernel)
  exact b0

def combinationRootmppmmpmpm : Combination := ⟨[.coordinate 0 true,.coordinate 6 true,.coordinate 10 false,.coordinate 7 true,.physical 53,.coordinate 8 true,.coordinate 0 false,.coordinate 1 false,.coordinate 3 false,.coordinate 4 false,.coordinate 5 false,.coordinate 9 false,.coordinate 1 true,.coordinate 13 false,.coordinate 12 false,.coordinate 2 true,.coordinate 4 true,.coordinate 7 false,.coordinate 3 true,.physical 55,.coordinate 11 true,.coordinate 6 false,.coordinate 12 true,.coordinate 5 true,.coordinate 9 true,.coordinate 8 false,.physical 54,.coordinate 13 true,.coordinate 2 false,.coordinate 10 true,.coordinate 11 false,.physical 27,.physical 29,.physical 35,.physical 42,.physical 37,.physical 47,.physical 49,.physical 44,.physical 34,.physical 48,.physical 33,.physical 43,.physical 50,.physical 36,.physical 38,.physical 32,.physical 31,.physical 39,.physical 51,.physical 52,.physical 62,.physical 78,.physical 79,.physical 80,.physical 63,.physical 81,.physical 82,.physical 83,.physical 84,.physical 85,.physical 86,.physical 71,.physical 87,.physical 88,.physical 72,.physical 64,.physical 73,.physical 89,.physical 0,.physical 74,.physical 65,.physical 75,.physical 66,.physical 76,.physical 90,.physical 77,.physical 91,.physical 92,.physical 1,.physical 2,.physical 70,.physical 67,.physical 68,.physical 3,.physical 69,.physical 93,.physical 95,.physical 96,.physical 98,.physical 99,.physical 100,.physical 101,.physical 28,.physical 4,.physical 6,.physical 7,.physical 8,.physical 9,.physical 10,.physical 11,.physical 12,.physical 13,.physical 14,.physical 15,.physical 16,.physical 17,.physical 18,.physical 19,.physical 20,.physical 21,.physical 22,.physical 23,.physical 24,.physical 25,.physical 26,.physical 61,.physical 59,.physical 60,.physical 56,.physical 57,.physical 58],
   [(443,[0,1,2]),
    (2228,[0,3,4]),
    (4,[0,2,5]),
    (1774,[0,4,6]),
    (345,[0,2,7]),
    (262,[0,4,7]),
    (277,[0,2,8]),
    (59,[0,4,9]),
    (60,[0,2,10]),
    (903,[0,4,10]),
    (4103,[0,4,11]),
    (112,[7,12,13]),
    (1498,[8,12,13]),
    (677,[12,13,14]),
    (381,[2,15,16]),
    (1833,[3,14,15]),
    (528,[2,6,15]),
    (394,[2,7,15]),
    (49,[2,8,15]),
    (924,[2,10,15]),
    (835,[2,15,17]),
    (140,[2,11,15]),
    (2403,[7,13,18]),
    (20,[8,13,18]),
    (836,[9,13,18]),
    (341,[13,14,18]),
    (320,[1,16,19]),
    (1463,[5,6,16]),
    (115,[5,13,16]),
    (148,[6,16,20]),
    (91,[7,16,20]),
    (143,[8,16,20]),
    (55,[16,20,21]),
    (5,[10,16,22]),
    (802,[16,17,22]),
    (5,[16,19,22]),
    (327,[6,9,16]),
    (378,[6,14,16]),
    (1611,[7,14,16]),
    (511,[8,10,16]),
    (5,[9,13,16]),
    (795,[13,16,21]),
    (975,[16,17,17]),
    (2,[2,16,17]),
    (546,[11,14,16]),
    (382,[11,13,16]),
    (15,[13,16,19]),
    (746,[4,13,16]),
    (26,[2,23,23]),
    (26,[14,23,23]),
    (975,[3,21,23]),
    (1696,[4,23,24]),
    (486,[20,23,25]),
    (2,[14,20,23]),
    (29,[8,10,23]),
    (26,[9,13,23]),
    (93,[4,10,23]),
    (53,[2,21,23]),
    (7,[14,21,23]),
    (691,[4,17,23]),
    (409,[14,23,25]),
    (174,[2,11,23]),
    (2,[2,13,23]),
    (2,[2,4,23]),
    (210,[14,14,23]),
    (2319,[1,6,7]),
    (1262,[1,6,8]),
    (872,[1,6,17]),
    (82,[1,6,11]),
    (101,[1,7,10]),
    (789,[1,8,10]),
    (131,[1,11,14]),
    (223,[1,13,19]),
    (103,[2,3,3]),
    (659,[3,6,7]),
    (2567,[3,7,8]),
    (875,[3,8,10]),
    (183,[3,9,26]),
    (476,[3,4,10]),
    (621,[3,4,17]),
    (1579,[3,14,14]),
    (1764,[5,6,22]),
    (1,[5,7,17]),
    (88,[5,10,26]),
    (40,[5,13,19]),
    (85,[4,24,24]),
    (650,[4,24,27]),
    (151,[4,24,28]),
    (133,[4,17,24]),
    (271,[6,26,29]),
    (602,[6,7,20]),
    (382,[7,8,20]),
    (632,[7,10,20]),
    (860,[7,17,20]),
    (785,[8,10,20]),
    (272,[9,11,20]),
    (27,[10,20,21]),
    (103,[17,20,21]),
    (666,[6,7,22]),
    (1123,[6,8,22]),
    (507,[7,10,22]),
    (771,[7,13,22]),
    (29,[8,26,27]),
    (1219,[4,10,27]),
    (227,[21,26,27]),
    (101,[4,19,27]),
    (150,[6,6,7]),
    (674,[6,7,7]),
    (3673,[6,7,8]),
    (859,[6,7,11]),
    (601,[6,8,28]),
    (331,[6,9,11]),
    (19,[6,9,26]),
    (59,[2,6,21]),
    (513,[6,21,26]),
    (97,[6,11,25]),
    (420,[7,8,28]),
    (498,[7,10,28]),
    (1228,[7,8,10]),
    (505,[7,8,11]),
    (264,[7,9,11]),
    (226,[7,11,17]),
    (55,[2,7,17]),
    (486,[7,13,17]),
    (94,[7,13,19]),
    (202,[4,7,19]),
    (553,[8,10,28]),
    (232,[4,17,28]),
    (2242,[8,9,11]),
    (34,[4,8,10]),
    (1464,[8,13,21]),
    (278,[2,8,17]),
    (1344,[8,13,17]),
    (2,[2,8,11]),
    (840,[9,13,25]),
    (210,[9,13,14]),
    (1611,[9,14,26]),
    (462,[4,9,19]),
    (83,[2,10,17]),
    (382,[10,11,14]),
    (146,[2,10,26]),
    (46,[4,10,14]),
    (28,[10,14,26]),
    (131,[13,21,25]),
    (199,[11,19,21]),
    (131,[4,11,21]),
    (132,[11,21,26]),
    (21,[21,26,30]),
    (1579,[13,14,21]),
    (163,[2,17,26]),
    (17,[4,19,25]),
    (172,[2,11,26]),
    (1486,[4,11,14]),
    (1354,[11,14,26]),
    (65,[26,31]),
    (112,[32]),
    (239,[16,32]),
    (801,[1,32]),
    (172,[5,32]),
    (528,[6,32]),
    (576,[10,32]),
    (868,[17,32]),
    (143,[16,33]),
    (569,[1,33]),
    (649,[7,33]),
    (436,[10,33]),
    (2,[17,33]),
    (140,[11,33]),
    (4890,[34]),
    (505,[15,34]),
    (100,[23,34]),
    (2539,[27,34]),
    (3832,[6,34]),
    (100,[7,34]),
    (743,[8,34]),
    (320,[9,34]),
    (1045,[17,34]),
    (131,[25,34]),
    (6449,[11,34]),
    (21,[30,34]),
    (1674,[14,34]),
    (355,[15,35]),
    (9613,[3,35]),
    (806,[11,35]),
    (131,[14,35]),
    (72,[7,36]),
    (875,[13,37]),
    (75,[12,38]),
    (952,[15,38]),
    (28,[23,38]),
    (172,[20,38]),
    (1513,[9,38]),
    (503,[21,38]),
    (6241,[17,38]),
    (149,[11,38]),
    (1830,[14,38]),
    (3937,[39]),
    (1468,[15,39]),
    (10,[20,39]),
    (2103,[10,39]),
    (1666,[17,39]),
    (131,[25,39]),
    (4702,[11,39]),
    (1448,[14,39]),
    (372,[5,40]),
    (741,[7,40]),
    (646,[8,40]),
    (83,[10,40]),
    (173,[17,40]),
    (151,[15,41]),
    (44,[24,42]),
    (3,[6,42]),
    (126,[7,42]),
    (222,[10,42]),
    (434,[17,42]),
    (333,[16,43]),
    (202,[22,43]),
    (211,[11,43]),
    (70,[19,43]),
    (1431,[44]),
    (137,[12,44]),
    (2268,[18,44]),
    (333,[16,44]),
    (26,[23,44]),
    (70,[3,44]),
    (1600,[27,44]),
    (372,[25,44]),
    (5,[11,44]),
    (2368,[45]),
    (5,[15,45]),
    (23,[18,45]),
    (102,[16,45]),
    (79,[23,45]),
    (1947,[3,45]),
    (2,[29,45]),
    (314,[20,45]),
    (2091,[27,45]),
    (372,[21,45]),
    (681,[11,45]),
    (619,[14,45]),
    (54,[20,46]),
    (1876,[3,47]),
    (110,[8,48]),
    (2,[2,49]),
    (1196,[50]),
    (82,[0,50]),
    (184,[12,50]),
    (355,[15,50]),
    (399,[18,50]),
    (831,[16,50]),
    (1895,[3,50]),
    (447,[10,50]),
    (419,[11,50]),
    (131,[14,50]),
    (228,[13,51]),
    (377,[4,52]),
    (2,[13,53]),
    (111,[4,54]),
    (68,[2,55]),
    (124,[26,56]),
    (238,[4,57]),
    (261,[26,58]),
    (419,[4,59]),
    (662,[13,60]),
    (92,[4,61]),
    (10,[4,62]),
    (116,[26,62]),
    (154,[26,63]),
    (1310,[13,64]),
    (1,[13,65]),
    (32,[4,65]),
    (36,[21,66]),
    (5,[26,67]),
    (230,[16,68]),
    (3060,[10,68]),
    (949,[26,69]),
    (258,[4,70]),
    (1674,[1,71]),
    (327,[7,71]),
    (2666,[9,71]),
    (66,[25,71]),
    (1056,[11,71]),
    (1505,[4,72]),
    (511,[16,73]),
    (677,[13,74]),
    (2287,[7,75]),
    (613,[26,76]),
    (1370,[13,77]),
    (110,[13,78]),
    (4,[13,79]),
    (26,[26,80]),
    (26,[23,81]),
    (1045,[3,81]),
    (2,[20,81]),
    (210,[14,81]),
    (239,[13,81]),
    (41,[11,82]),
    (1038,[11,83]),
    (1918,[26,84]),
    (52,[26,85]),
    (314,[26,86]),
    (1153,[4,87]),
    (1087,[26,87]),
    (178,[4,88]),
    (93,[26,89]),
    (325,[2,90]),
    (76,[10,91]),
    (452,[16,92]),
    (8,[27,93]),
    (437,[28,93]),
    (187,[8,93]),
    (287,[21,93]),
    (360,[2,93]),
    (328,[30,93]),
    (800,[14,93]),
    (2463,[3,94]),
    (1042,[11,94]),
    (317,[2,95]),
    (1769,[13,96]),
    (216,[4,97]),
    (1148,[26,97]),
    (281,[2,98]),
    (11,[13,99]),
    (660,[13,100]),
    (194,[2,101]),
    (193,[26,102]),
    (930,[26,103]),
    (2965,[26,104]),
    (107,[3,105]),
    (1437,[6,106]),
    (256,[7,106]),
    (560,[8,106]),
    (1281,[23,107]),
    (276,[23,108]),
    (588,[21,108]),
    (844,[13,109]),
    (54,[16,110]),
    (1098,[16,111]),
    (571,[23,111]),
    (2471,[3,111]),
    (10000,[6,111]),
    (478,[11,111]),
    (191,[26,112]),
    (907,[26,113]),
    (1442,[13,114]),
    (185,[13,115]),
    (96,[4,116]),
    (561,[4,117]),
    (381,[26,117]),
    (885,[2,118]),
    (79,[4,119]),
    (5490,[13,120]),
    (6,[4,121])]⟩

theorem terminalRootmppmmpmpm_checked : combinationRootmppmmpmpm.check polynomialsRootmppmmpmpm boxRootmppmmpmpm = true := by decide +kernel

theorem caseRootmppmmpmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmpmpm) : False :=
  Combination.false_of_check (boxRootmppmmpmpm_sound S hp) (factorsRootmppmmpmpm_sound S hp) terminalRootmppmmpmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
