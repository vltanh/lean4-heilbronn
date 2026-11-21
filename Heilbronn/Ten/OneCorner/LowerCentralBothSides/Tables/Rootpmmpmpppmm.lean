module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmpppm

/-! Exact signed and affine deductions for rootpmmpmpppmm. -/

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

def pathRootpmmpmpppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) true,Bracket.fact (3,6,7) false,Bracket.fact (0,3,6) false]

def inputRootpmmpmpppmm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((229101/500000),(19661/25000)),((196371/500000),(87333/125000)),((31567/125000),(576561/1000000)),((33217/100000),(21293/31250)),((209123/250000),1),((105749/1000000),(462437/1000000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : inputRootpmmpmpppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))) (boxRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmpppmm : List SignStep := [
   .box (0,5,9) true (-4356026607/500000000000),
   .box (0,6,8) false (1098544163/31250000000),
   .box (0,6,9) true (-16271204073/250000000000),
   .box (0,7,8) false (-11234408483/1000000000000),
   .box (1,3,5) false (-31586837347/125000000000),
   .box (1,3,7) false (17299902633/500000000000),
   .box (1,4,5) false (-25169907947/100000000000),
   .box (1,5,6) true (12209198137/250000000000),
   .box (1,5,8) true (3869551061/50000000000),
   .box (2,3,5) true (-14633819403/125000000000),
   .box (2,4,5) true (-10603357653/100000000000),
   .box (2,4,7) true (-385789321/6250000000),
   .box (2,5,6) false (9885289139/250000000000),
   .box (3,5,9) false (-1699373843/7812500000),
   .box (3,6,9) false (1474406657/50000000000),
   .box (3,7,9) false (-4134594453/125000000000),
   .box (4,5,8) true (-3391898993/25000000000),
   .box (4,6,8) true (88206288103/1000000000000),
   .box (4,7,8) true (-9063068483/100000000000),
   .box (5,6,8) false (317748549/8000000000),
   .box (5,6,9) true (15056339817/250000000000),
   .box (5,8,9) true (669497479/100000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (18725894627/31250000000) .box,
   .capacity ⟨(1,2,8),[7],6,Bracket.fact (8,1,6) false⟩ true (295068919/500000000) .box,
   .plucker ⟨1,0,6,7,8⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (216212017/312500000) .box]

def tableRootpmmpmpppmm : List SFact := conclusions (initial ++ pathRootpmmpmpppmm) traceRootpmmpmpppmm

theorem signsRootpmmpmpppmm_checked :
    replaySigns inputRootpmmpmpppmm (initial ++ pathRootpmmpmpppmm) traceRootpmmpmpppmm = some tableRootpmmpmpppmm := by decide +kernel

theorem signsRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : AllHold (SFact.Holds V) tableRootpmmpmpppmm :=
  S.stage_signs hp (inputRootpmmpmpppmm_sound S hp) signsRootpmmpmpppmm_checked

def seedsRootpmmpmpppmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,4) false,(42489109/100000000)),
   (.floor (0,1,7) false,(10953749/62500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,4) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(75799/250000)⟩ 0,(75799/250000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 1,(444837/1000000)),
   (.ancestor ⟨49,true,(114219/500000)⟩ 2,(114219/500000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.ancestor ⟨68,true,(93607/500000)⟩ 3,(93607/500000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.ancestor ⟨126,true,(280851/1000000)⟩ 4,(280851/1000000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(7877/25000)⟩ 5,(7877/25000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(24048122447/200000000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨236,true,(111891/1000000)⟩ 7,(111891/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(5630729237/15625000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨249,true,(8023/25000)⟩ 8,(8023/25000)),
   (.ancestor ⟨256,true,(29299/250000)⟩ 9,(29299/250000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨368,true,(62969/500000)⟩ 10,(62969/500000)),
   (.ancestor ⟨379,true,(162569/1000000)⟩ 11,(162569/1000000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (5,6,9) true [7],(279/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(46764777163/50000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(295068919/500000000)),
   (.cap (1,3,8) false .box,(193502540877/250000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 12,(153/500)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 13,(117539/200000)),
   (.cap (2,3,8) false .box,(11842353/50000000))]

def ancestorsRootpmmpmpppmm : Array Endpoint := #[
   ⟨26,true,(75799/250000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨49,true,(114219/500000)⟩,
   ⟨68,true,(93607/500000)⟩,
   ⟨126,true,(280851/1000000)⟩,
   ⟨128,true,(7877/25000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨236,true,(111891/1000000)⟩,
   ⟨249,true,(8023/25000)⟩,
   ⟨256,true,(29299/250000)⟩,
   ⟨368,true,(62969/500000)⟩,
   ⟨379,true,(162569/1000000)⟩,
   ⟨234,false,(153/500)⟩,
   ⟨235,false,(117539/200000)⟩]

theorem seedsRootpmmpmpppmm_checked :
    (seedsRootpmmpmpppmm.all (fun (b,v) => b.check inputRootpmmpmpppmm tableRootpmmpmpppmm ancestorsRootpmmpmpppmm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue0 :
    recordAt recordsRootpmmpmpppm 242 = (⟨26,true,(75799/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue1 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue2 :
    recordAt recordsRootpmmpmpppm 253 = (⟨49,true,(114219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue3 :
    recordAt recordsRootpmmpmpppm 248 = (⟨68,true,(93607/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue4 :
    recordAt recordsRootpmmpmpppm 233 = (⟨126,true,(280851/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue5 :
    recordAt recordsRootpmmpmpppm 243 = (⟨128,true,(7877/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue6 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue7 :
    recordAt recordsRootpmmpmpppm 236 = (⟨236,true,(111891/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue8 :
    recordAt recordsRootpmmpmpppm 252 = (⟨249,true,(8023/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue9 :
    recordAt recordsRootpmmpmpppm 241 = (⟨256,true,(29299/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue10 :
    recordAt recordsRootpmmpmpppm 240 = (⟨368,true,(62969/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue11 :
    recordAt recordsRootpmmpmpppm 235 = (⟨379,true,(162569/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue12 :
    recordAt recordsRootpmmpmpppm 69 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmpppmmValue13 :
    recordAt recordsRootpmmpmpppm 70 = (⟨235,false,(117539/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : RecordsHold A ancestorsRootpmmpmpppmm := by
  intro i hi
  have h : i < 14 := hi
  interval_cases i
  · change (⟨26,true,(75799/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue0 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 242)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 143)
  · change (⟨49,true,(114219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue2 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 253)
  · change (⟨68,true,(93607/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue3 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 248)
  · change (⟨126,true,(280851/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue4 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 233)
  · change (⟨128,true,(7877/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue5 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 243)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 137)
  · change (⟨236,true,(111891/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue7 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 236)
  · change (⟨249,true,(8023/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue8 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 252)
  · change (⟨256,true,(29299/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue9 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 241)
  · change (⟨368,true,(62969/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue10 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 240)
  · change (⟨379,true,(162569/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue11 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 235)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue12 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 69)
  · change (⟨235,false,(117539/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmpppmmValue13 ▸ (S.area_record (recordsRootpmmpmpppm_sound S (scope_sound (earlier := pathRootpmmpmpppm) (later := pathRootpmmpmpppmm) (by decide +kernel) hp)) 70)

def stepsRootpmmpmpppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [28,3,18],⟨16,true,(361259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [57,32,12],⟨26,false,(142201/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [47,12,19],⟨38,true,(50769/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,6⟩)) [5,16,7,12,71],⟨35,true,(5147/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,8,35,5,58],⟨236,true,(57477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [21,13,28,5,22,12,54],⟨267,true,(112883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,72,30,5,23,13,54],⟨278,true,(29921/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,73,39,13,61],⟨257,true,(109543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,21,43,0,12,20,63],⟨46,true,(98261/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [1,35,12,20,70,31,58],⟨136,true,(12269/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [36,12,15,74,10,43,58],⟨369,true,(68593/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,47,5,29,1,40,63],⟨68,true,(26959/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,51,73,42,7,48,68],⟨79,true,(15591/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [74,57,12],⟨26,false,(565741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [47,12,81],⟨38,true,(43461/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [82,18,53],⟨69,true,(34191/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [75,22,28],⟨126,true,(298883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [76,22,30],⟨128,true,(67121/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [74,75,46],⟨237,true,(320837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,77,51],⟨259,true,(295543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [5],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,9,false⟩) [55,28,18,3,14,26,80],⟨379,true,(8407/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,78,8,84,33,44],⟨368,true,(32281/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [83,37,16,7,5,12],⟨35,true,(129371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,9,true⟩) [83,37,16,7,10,85],⟨59,true,(170289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [83,37,16,7,13,88,46],⟨357,true,(130453/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [59,89,94,7,5,34],⟨235,true,(271333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,74,79,86,90,5],⟨26,true,(40807/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,74,79,86,27,36,45],⟨469,true,(8991/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),7,3,8,false⟩) [65,76,30,22,66,69],⟨378,false,(283691/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [99,52,92,46,96,77,38],⟨256,true,(25199/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [57,7,93],⟨235,false,(137831/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [92,12,81],⟨38,true,(109449/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,98],⟨249,true,(5154/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [91,95,51],⟨359,true,(391593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,97,35,5,58],⟨236,true,(118143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [103,2,27,6,64],⟨49,true,(46551/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,102,30,5,87,13,54],⟨278,true,(155119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,93,89,13,61],⟨257,true,(111257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,86,43,90,12,20,63],⟨46,true,(223609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,86,63],⟨67,true,(114789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,2,105,58],⟨136,true,(203859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [103,12,106,105,10,43,58],⟨369,true,(6977/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,4,108,59],⟨157,true,(114659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,87,110,9,28,56],⟨267,true,(126983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,92,5,29,1,40,63],⟨68,true,(124293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,51,93,42,7,91,101],⟨79,true,(41813/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [20,58,90],⟨14,true,(508561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [87,90,56],⟨28,true,(29969/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [24,59,90],⟨19,true,(93561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [105,57,12],⟨26,false,(70319/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [92,12,115],⟨38,true,(47071/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [116,110,53],⟨69,true,(375041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [114,22,28],⟨126,true,(312983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [107,22,30],⟨128,true,(341119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [105,114,46],⟨237,true,(169063/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,108,51],⟨259,true,(297257/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,109,97,90,64],⟨126,false,(489441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,109,97,121,33,44],⟨368,true,(66471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [120,100,16,7,5,12],⟨35,true,(26021/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,9,true⟩) [120,100,16,7,10,122],⟨59,true,(176731/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [120,100,16,7,55,127],⟨156,false,(17001/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [120,100,16,7,13,125,46],⟨357,true,(133523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [59,126,130,7,5,34],⟨235,true,(54537/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,105,111,123,90,5],⟨26,true,(170047/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,105,111,123,27,103,45],⟨469,true,(36971/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [131,49,28,113,26,104,112],⟨379,true,(17067/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [99,52,128,46,133,108,38],⟨256,true,(12673/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [128,12,115],⟨38,true,(14829/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,135],⟨249,true,(83471/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [136,132,51],⟨359,true,(397193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,134,35,5,58],⟨236,true,(30003/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [139,117,27,6,64],⟨49,true,(266467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,138,30,5,124,13,54],⟨278,true,(31917/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,129,126,13,61],⟨257,true,(111501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,123,43,90,12,20,63],⟨46,true,(56809/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,123,63],⟨67,true,(2907/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,141,58],⟨136,true,(10809/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [139,12,142,141,10,43,58],⟨369,true,(145061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,119,144,59],⟨157,true,(28689/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,124,146,118,28,56],⟨267,true,(134289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,128,5,29,1,40,63],⟨68,true,(125799/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [124,90,56],⟨28,true,(155359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,145],⟨26,false,(559203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [128,12,151],⟨38,true,(23877/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [150,22,28],⟨126,true,(320289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [143,22,30],⟨128,true,(69117/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [141,150,46],⟨237,true,(347301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,144,51],⟨259,true,(297501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,145,134,90,64],⟨126,false,(242907/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,145,134,154,33,44],⟨368,true,(4177/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [153,137,16,7,5,12],⟨35,true,(32721/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [153,137,16,7,55,159],⟨156,false,(33909/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [153,137,16,7,13,157,46],⟨357,true,(33823/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,141,147,155,90,5],⟨26,true,(86833/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,141,147,155,27,139,45],⟨469,true,(152191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [162,49,28,149,26,140,148],⟨379,true,(8647/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [160,12,151],⟨38,true,(239131/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,165],⟨249,true,(338191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [166,163,51],⟨359,true,(25077/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,164,35,5,58],⟨236,true,(30251/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [158,164,41,7,59],⟨256,true,(127331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [168,117,27,6,64],⟨49,true,(134479/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,167,30,5,156,13,54],⟨278,true,(40113/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,161,158,13,61],⟨257,true,(111603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,155,43,90,12,20,63],⟨46,true,(45823/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,155,63],⟨67,true,(29263/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,170,58],⟨136,true,(216753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [168,12,172,170,10,43,58],⟨369,true,(146159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,119,174,59],⟨157,true,(114767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,156,176,152,28,56],⟨267,true,(67883/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,160,5,29,1,40,63],⟨68,true,(252167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [156,90,56],⟨28,true,(6393/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,175],⟨26,false,(139331/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [160,12,181],⟨38,true,(478831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [180,22,28],⟨126,true,(160883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [173,22,30],⟨128,true,(86613/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [170,180,46],⟨237,true,(34977/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,174,51],⟨259,true,(297603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,175,164,90,64],⟨126,false,(96787/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,175,164,184,33,44],⟨368,true,(133801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [183,171,16,7,5,12],⟨35,true,(5253/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [183,171,16,7,55,189],⟨156,false,(541727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [183,171,16,7,13,187,46],⟨357,true,(67923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,170,177,185,90,5],⟨26,true,(2183/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,170,177,185,27,168,45],⟨469,true,(153409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [192,49,28,179,26,169,178],⟨379,true,(86973/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [190,12,181],⟨38,true,(59871/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,195],⟨249,true,(339409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [196,193,51],⟨359,true,(50349/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,194,35,5,58],⟨236,true,(121271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [188,194,41,7,59],⟨256,true,(128031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [198,117,27,6,64],⟨49,true,(134831/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,197,30,5,186,13,54],⟨278,true,(80309/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,191,188,13,61],⟨257,true,(111657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,185,43,90,12,20,63],⟨46,true,(45899/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,185,63],⟨67,true,(14651/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,200,58],⟨136,true,(54227/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [198,12,202,200,10,43,58],⟨369,true,(146467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,119,204,59],⟨157,true,(28693/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,186,206,182,28,56],⟨267,true,(27283/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,190,5,29,1,40,63],⟨68,true,(10091/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [186,90,56],⟨28,true,(40173/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,205],⟨26,false,(34809/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [190,12,211],⟨38,true,(119769/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [210,22,28],⟨126,true,(64483/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [203,22,30],⟨128,true,(173309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [200,210,46],⟨237,true,(175343/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,204,51],⟨259,true,(297657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,205,194,90,64],⟨126,false,(96711/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,205,194,214,33,44],⟨368,true,(133827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [213,201,16,7,5,12],⟨35,true,(26283/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [213,201,16,7,55,219],⟨156,false,(541561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [213,201,16,7,13,217,46],⟨357,true,(136029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,200,207,215,90,5],⟨26,true,(175001/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,200,207,215,27,198,45],⟨469,true,(153753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [222,49,28,209,26,199,208],⟨379,true,(21787/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [220,12,211],⟨38,true,(239551/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,225],⟨249,true,(339753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [226,223,51],⟨359,true,(16133/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,224,35,5,58],⟨236,true,(12137/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [218,224,41,7,59],⟨256,true,(128297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [228,117,27,6,64],⟨49,true,(269861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,227,30,5,216,13,54],⟨278,true,(3213/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,221,218,13,61],⟨257,true,(111671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,215,43,90,12,20,63],⟨46,true,(114831/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,215,63],⟨67,true,(117277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,230,58],⟨136,true,(43393/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [228,12,232,230,10,43,58],⟨369,true,(146561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,119,234,59],⟨157,true,(57387/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,216,236,212,28,56],⟨267,true,(34139/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,220,5,29,1,40,63],⟨68,true,(31537/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [216,90,56],⟨28,true,(80429/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,235],⟨26,false,(556777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [220,12,241],⟨38,true,(479123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [240,22,28],⟨126,true,(80639/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [233,22,30],⟨128,true,(6933/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [230,240,46],⟨237,true,(175463/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,234,51],⟨259,true,(297671/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,235,224,90,64],⟨126,false,(120847/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,235,224,244,33,44],⟨368,true,(16729/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [243,231,16,7,5,12],⟨35,true,(65727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [243,231,16,7,55,249],⟨156,false,(33843/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [243,231,16,7,13,247,46],⟨357,true,(68041/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,230,237,245,90,5],⟨26,true,(350191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,230,237,245,27,228,45],⟨469,true,(153853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [252,49,28,239,26,229,238],⟨379,true,(34883/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [250,12,241],⟨38,true,(59891/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,255],⟨249,true,(339853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [256,253,51],⟨359,true,(403497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,254,35,5,58],⟨236,true,(30349/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [248,254,41,7,59],⟨256,true,(64183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [258,117,27,6,64],⟨49,true,(269919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,257,30,5,246,13,54],⟨278,true,(10041/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,251,248,13,61],⟨257,true,(27919/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,245,43,90,12,20,63],⟨46,true,(229699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,245,63],⟨67,true,(117291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,260,58],⟨136,true,(10849/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [258,12,262,260,10,43,58],⟨369,true,(36647/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,246,266,242,28,56],⟨267,true,(136583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [90,250,5,29,1,40,63],⟨68,true,(2523/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [246,90,56],⟨28,true,(16089/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,265],⟨26,false,(27837/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [250,12,270],⟨38,true,(119783/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [269,22,28],⟨126,true,(322583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [263,22,30],⟨128,true,(10833/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [260,269,46],⟨237,true,(350979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,264,51],⟨259,true,(74419/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,265,254,90,64],⟨126,false,(483351/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [58,35,265,254,273,33,44],⟨368,true,(133833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [272,261,16,7,5,12],⟨35,true,(131463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [272,261,16,7,55,278],⟨156,false,(16921/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [272,261,16,7,13,276,46],⟨357,true,(136093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,260,267,274,90,5],⟨26,true,(350233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,260,267,274,27,258,45],⟨469,true,(76941/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [281,49,28,239,26,259,268],⟨379,true,(43613/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [279,12,270],⟨38,true,(479133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,284],⟨249,true,(169941/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [285,282,51],⟨359,true,(80709/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [46,279,52],⟨378,true,(319833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,283,35,5,58],⟨236,true,(60701/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [277,283,41,7,59],⟨256,true,(64191/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [287,117,27,6,64],⟨49,true,(16871/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 6)) [20,12,35,1,274,11,57],⟨146,true,(65299/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 8)) [22,286,30,5,275,13,54],⟨278,true,(160657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,280,277,13,61],⟨257,true,(111677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,274,43,90,12,20,63],⟨46,true,(114853/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,274,63],⟨67,true,(58647/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 7 8)) [13,275,289,90,286,22,63],⟨78,true,(67919/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,290,58],⟨136,true,(27123/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [287,12,292,290,10,43,58],⟨369,true,(29319/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 9)) [90,51,24,17,119,295,59],⟨157,true,(4591/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,275,297,271,28,56],⟨267,true,(34147/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [275,90,56],⟨28,true,(2514/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,296],⟨26,false,(556733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [302,22,28],⟨126,true,(80647/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,8))) [294,22,30],⟨128,true,(346657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [279,299,29],⟨138,true,(443817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [301,28,49],⟨156,true,(12031/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [290,302,46],⟨237,true,(35099/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,295,51],⟨259,true,(297677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,296,283,90,64],⟨126,false,(30209/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,3,true⟩) [304,291,16,7,5,12],⟨35,true,(26293/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [304,291,16,7,55,311],⟨156,false,(541469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,7,false⟩) [304,291,16,7,13,309,46],⟨357,true,(4253/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,290,299,305,90,5],⟨26,true,(175121/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,290,299,305,27,287,45],⟨469,true,(153891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,9,false⟩) [64,35,293,305,119,59,62],⟨69,false,(73777/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [313,49,28,301,26,288,300],⟨379,true,(87231/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [57,7,312],⟨235,false,(54923/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,316],⟨249,true,(339891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [318,314,51],⟨359,true,(201779/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [7,1,312,90,57],⟨15,true,(201343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,315,35,5,58],⟨236,true,(121403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,9⟩)) [31,10,320,5,58],⟨239,true,(2271/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,6,9⟩)) [310,315,41,7,59],⟨256,true,(64193/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [320,117,27,6,64],⟨49,true,(269941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [51,5,42,312,310,13,61],⟨257,true,(55839/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [11,305,43,90,12,20,63],⟨46,true,(229707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [12,22,46,90,13,305,63],⟨67,true,(23459/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [320,12,326,323,10,43,58],⟨369,true,(146597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 8)) [90,52,306,329,303,28,56],⟨267,true,(13659/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [31,28,25,331,20,46,63],⟨467,true,(13097/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,51,312,42,7,318,319],⟨79,true,(33863/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,6))) [305,304,90],⟨16,true,(91971/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [306,90,56],⟨28,true,(160897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [35,58,328],⟨26,false,(139183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [333,329,53],⟨69,true,(37961/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [331,22,28],⟨126,true,(32259/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [35,331,332],⟨247,true,(167183/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [42,327,51],⟨259,true,(148839/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [58,35,328,315,90,64],⟨126,false,(483343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,0,9,true⟩) [336,325,16,7,10,337],⟨59,true,(89671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,6,false⟩) [336,325,16,7,55,341],⟨156,false,(135367/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [59,340,342,7,5,324],⟨235,true,(136667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,323,299,338,90,5],⟨26,true,(87561/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [63,323,299,338,27,320,45],⟨469,true,(153893/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,1,true⟩) [341,331,28,22,90,334],⟨17,true,(222013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [343,49,28,301,26,321,330],⟨379,true,(2726/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,8) 7)) [30,347,298],⟨18,true,(40913/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [35,41,346],⟨249,true,(339893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [348,314,51],⟨359,true,(10089/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,8⟩)) [307,347,30,1,56],⟨137,true,(185363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [31,345,35,5,58],⟨236,true,(30351/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [350,117,27,6,64],⟨49,true,(134971/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 6)) [20,12,35,1,338,11,57],⟨146,true,(130599/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [6,28,35,347,328,22,336],⟨147,true,(47847/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [90,43,20,12,117,353,58],⟨136,true,(43397/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 9)) [350,12,354,353,10,43,58],⟨369,true,(73299/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [33,355,307,35,306,43,63],⟨468,true,(111173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,6))) [338,336,90],⟨16,true,(229929/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [279,357,29],⟨138,true,(221909/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [359,355,29],⟨148,true,(465371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [353,331,46],⟨237,true,(175497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,353,357,338,90,5],⟨26,true,(70049/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [63,363,352,22,90,5],⟨27,true,(70049/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,3,false⟩) [63,363,352,22,63],⟨137,false,(217883/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,9,false⟩) [343,49,28,301,26,351,358],⟨379,true,(34893/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [5,51,312,42,7,367,319],⟨79,true,(42329/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [368,329,53],⟨69,true,(379611/1000000)⟩⟩]

def recordsRootpmmpmpppmm : Array Endpoint := recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 300

private theorem areaRootpmmpmpppmmSlice0 :
    runArea tableRootpmmpmpppmm (seedRecords seedsRootpmmpmpppmm) ((stepsRootpmmpmpppmm.drop 0).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 12) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice1 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 12) ((stepsRootpmmpmpppmm.drop 12).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 24) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice2 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 24) ((stepsRootpmmpmpppmm.drop 24).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 36) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice3 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 36) ((stepsRootpmmpmpppmm.drop 36).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 48) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice4 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 48) ((stepsRootpmmpmpppmm.drop 48).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 60) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice5 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 60) ((stepsRootpmmpmpppmm.drop 60).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 72) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice6 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 72) ((stepsRootpmmpmpppmm.drop 72).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 84) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice7 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 84) ((stepsRootpmmpmpppmm.drop 84).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 96) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice8 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 96) ((stepsRootpmmpmpppmm.drop 96).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 108) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice9 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 108) ((stepsRootpmmpmpppmm.drop 108).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 120) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice10 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 120) ((stepsRootpmmpmpppmm.drop 120).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 132) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice11 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 132) ((stepsRootpmmpmpppmm.drop 132).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 144) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice12 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 144) ((stepsRootpmmpmpppmm.drop 144).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 156) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice13 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 156) ((stepsRootpmmpmpppmm.drop 156).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 168) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice14 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 168) ((stepsRootpmmpmpppmm.drop 168).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 180) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice15 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 180) ((stepsRootpmmpmpppmm.drop 180).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 192) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice16 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 192) ((stepsRootpmmpmpppmm.drop 192).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 204) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice17 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 204) ((stepsRootpmmpmpppmm.drop 204).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 216) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice18 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 216) ((stepsRootpmmpmpppmm.drop 216).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 228) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice19 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 228) ((stepsRootpmmpmpppmm.drop 228).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 240) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice20 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 240) ((stepsRootpmmpmpppmm.drop 240).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 252) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice21 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 252) ((stepsRootpmmpmpppmm.drop 252).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 264) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice22 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 264) ((stepsRootpmmpmpppmm.drop 264).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 276) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice23 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 276) ((stepsRootpmmpmpppmm.drop 276).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 288) := by decide +kernel

private theorem areaRootpmmpmpppmmSlice24 :
    runArea tableRootpmmpmpppmm (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 288) ((stepsRootpmmpmpppmm.drop 288).take 12) =
      some (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 300) := by decide +kernel

theorem recordsRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : RecordsHold A recordsRootpmmpmpppmm := by
  have hsigns := signsRootpmmpmpppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmpppmm_sound S hp) (ancestorsRootpmmpmpppmm_sound S hp) seedsRootpmmpmpppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 12) :=
    S.run_area hsigns hbase areaRootpmmpmpppmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 24) :=
    S.run_area hsigns h0 areaRootpmmpmpppmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 36) :=
    S.run_area hsigns h1 areaRootpmmpmpppmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 48) :=
    S.run_area hsigns h2 areaRootpmmpmpppmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 60) :=
    S.run_area hsigns h3 areaRootpmmpmpppmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 72) :=
    S.run_area hsigns h4 areaRootpmmpmpppmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 84) :=
    S.run_area hsigns h5 areaRootpmmpmpppmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 96) :=
    S.run_area hsigns h6 areaRootpmmpmpppmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 108) :=
    S.run_area hsigns h7 areaRootpmmpmpppmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 120) :=
    S.run_area hsigns h8 areaRootpmmpmpppmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 132) :=
    S.run_area hsigns h9 areaRootpmmpmpppmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 144) :=
    S.run_area hsigns h10 areaRootpmmpmpppmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 156) :=
    S.run_area hsigns h11 areaRootpmmpmpppmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 168) :=
    S.run_area hsigns h12 areaRootpmmpmpppmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 180) :=
    S.run_area hsigns h13 areaRootpmmpmpppmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 192) :=
    S.run_area hsigns h14 areaRootpmmpmpppmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 204) :=
    S.run_area hsigns h15 areaRootpmmpmpppmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 216) :=
    S.run_area hsigns h16 areaRootpmmpmpppmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 228) :=
    S.run_area hsigns h17 areaRootpmmpmpppmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 240) :=
    S.run_area hsigns h18 areaRootpmmpmpppmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 252) :=
    S.run_area hsigns h19 areaRootpmmpmpppmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 264) :=
    S.run_area hsigns h20 areaRootpmmpmpppmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 276) :=
    S.run_area hsigns h21 areaRootpmmpmpppmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 288) :=
    S.run_area hsigns h22 areaRootpmmpmpppmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmpmpppmm stepsRootpmmpmpppmm 300) :=
    S.run_area hsigns h23 areaRootpmmpmpppmmSlice24
  exact h24

def factorsRootpmmpmpppmm : List PhysicalFactor := [
   ⟨.quadArea (3,1,0,6) false (.original (.scalar 54)) [7] 1 357 12 360,[((-21383397/500000000),[]),((2319/25000),[0]),((-2319/25000),[0,6]),((10997/12500),[2,6]),((-10997/12500),[7])]⟩,
   ⟨.quadArea (6,1,0,5) false (.original (.scalar 55)) [7] 360 308 16 322,[((-18724899/1000000000),[]),((-10860973/78125000),[0,4]),((10860973/78125000),[0,6]),((216212017/312500000),[4,7]),((-216212017/312500000),[5,6])]⟩,
   ⟨.quadArea (9,0,5,6) true (.original (.scalar 317)) [7] 342 369 50 16,[((-25947/1000000),[]),((472611/1000000),[4,7]),((265159/1000000),[4,13]),((-472611/1000000),[5,6]),((-265159/1000000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(0,8,1),7,0,1,false⟩,56,30,347,298,0,56,0⟩,[((19343723/97656250),[]),((-10997/12500),[0,8]),((222013/1000000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(0,8,1),7,1,8,true⟩,56,30,347,298,349,0,0⟩,[((-10997/12500),[0,8]),((19669/25000),[0,10]),((10997/12500),[8,11]),((-10997/12500),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(0,8,1),7,3,8,true⟩,56,30,347,298,286,0,361⟩,[((-67919/200000),[0]),((67919/200000),[0,10]),((-10997/12500),[2,8]),((89433/200000),[2,10]),((10997/12500),[8,11]),((10997/12500),[9]),((-10997/12500),[9,10]),((-89433/200000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,57,344,312,7,0,5,0⟩,[((-26293/200000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,0,3,true⟩,57,353,12,364,0,5,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,6]),((-773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),6,2,4,false⟩,58,35,328,364,6,0,0⟩,[((786439/1000000),[1]),((-879439/1000000),[1,7]),((879439/1000000),[3,7]),((-879439/1000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),6,3,8,true⟩,58,35,328,364,286,33,44⟩,[((-369448291/1000000000),[]),((229707/1000000),[1,2]),((-229707/1000000),[1,11]),((70049/200000),[2,3]),((-879439/1000000),[2,6]),((206487/1000000),[2,10]),((-70049/200000),[3,11]),((879439/1000000),[6,11]),((879439/1000000),[7]),((-879439/1000000),[7,10]),((70049/200000),[10]),((-206487/1000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,63,363,352,22,90,0,5⟩,[((-175497/500000),[0,1]),((-93/1000),[1,2]),((439879653/500000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,0,2,false⟩,64,339,356,22,90,0,6⟩,[((-167183/500000),[0,1]),((-93/1000),[1]),((10992998497/12500000000),[1,9])]⟩,
   ⟨.endpoint (2,3,4) true 67,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 33,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 35,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 42,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 340,[((-148839/500000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,4,8) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 43,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 289,[((-319833/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,7) false 46,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (1,2,7) true 22,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 306,[((-346657/1000000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 24,[((-279/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 338,[((-32259/100000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,9) true 26,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 357,[((-43397/200000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,8) false 362,[((-465371/1000000),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 355,[((-130599/500000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,8) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,6,8) false 29,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,3) true 5,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 365,[((-70049/200000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 335,[((-160897/1000000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 364,[((-70049/200000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 286,[((-479133/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 312,[((-26293/200000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) false 12,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,2) false 90,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 347,[((-222013/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 119,[((-93561/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 322,[((-201343/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 360,[((-229929/500000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) true 16,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 51,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,7,8) true 52,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,7) true true (.original (.scalar 366)),[((217883/500000),[]),((-1023/1000),[0]),((1023/1000),[0,3]),((-217883/500000),[2,3]),((-293617/500000),[2,8]),((-293617/500000),[3,9]),((293617/500000),[8]),((293617/500000),[9])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5,6] false) true,[((-93/125),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,8,6) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.spread (0,2,6,1) 5 7 0 6 true (1457/250),[((-135501/250000),[]),(1,[0,6]),(1,[1,7]),((-1),[4,7]),(1,[5,6]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.quadSupport (9,0,5,6) true (.original (.scalar 317)) [7] (.opposite [7] [] (149/20)),[((13857/20000),[4,7]),((1123/25000),[4,13]),((-13857/20000),[5,6]),((-1123/25000),[5,12])]⟩,
   ⟨.quadSupport (1,2,8,6) false (.original (.scalar 65)) [7] (.standard 0),[((-25368919/500000000),[0,1]),((295068919/500000000),[0,6]),((-2697/5000),[0,10]),((25368919/500000000),[1,7]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),60,5⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),286,57⟩,[((-370702507073180733/1000000000000000000),[]),((-74103/200000),[1,2]),((53103/62500),[1,11]),((773694375201/1000000000000),[2,10]),((-773694375201/1000000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,8,6) [7] true (.standard 0),(1,2,6),(1,2,8),(1,6,8),true,true,false,(2697/5000),341,306⟩,[((-167554234351/1000000000000),[]),((-1453/5000),[0,1]),((346657/1000000),[0,6]),((-56057/1000000),[0,10]),((-192743/1000000),[1,7]),((483343/1000000),[1,11]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩]

def polynomialsRootpmmpmpppmm : List Polynomial := factorsRootpmmpmpppmm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : ∀ p ∈ polynomialsRootpmmpmpppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmpppmm_sound S hp) (signsRootpmmpmpppmm_sound S hp) (recordsRootpmmpmpppmm_sound S hp)
  decide +kernel

def midRootpmmpmpppmm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((306047/500000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((229101/500000),(19661/25000)),((196371/500000),(87333/125000)),((31567/125000),(576561/1000000)),((33217/100000),(21293/31250)),((209123/250000),1),((105749/1000000),(462437/1000000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmpppmm : Box := [((833617/1000000),(432879/500000)),((400781/500000),(856431/1000000)),((833617/1000000),(432879/500000)),((722519/1000000),(856431/1000000)),((295031/1000000),(124521/250000)),((54291/500000),(276497/1000000)),((686877/1000000),(95433/125000)),((7841/15625),(113603/200000)),((8121/25000),(63273/125000)),((423197/1000000),(306773/500000)),((967457/1000000),1),((218133/1000000),(375269/1000000)),((163713/1000000),(297683/1000000)),((60873/62500),1)]

def cutsRootpmmpmpppmm : List Cut := [
   ⟨37,11,true,(91477/500000)⟩,
   ⟨35,1,true,(197213/250000)⟩,
   ⟨35,2,true,(789139/1000000)⟩,
   ⟨43,0,true,(789139/1000000)⟩,
   ⟨40,11,false,(200313/500000)⟩,
   ⟨45,12,true,(26587/250000)⟩,
   ⟨15,1,false,(433267/500000)⟩,
   ⟨15,10,true,(117309/125000)⟩,
   ⟨25,11,true,(50991/250000)⟩,
   ⟨12,3,true,(323949/500000)⟩,
   ⟨26,12,true,(15251/125000)⟩,
   ⟨19,3,false,(218333/250000)⟩,
   ⟨28,13,true,(909341/1000000)⟩,
   ⟨31,0,false,(876219/1000000)⟩,
   ⟨31,12,false,(108071/250000)⟩,
   ⟨31,13,true,(185017/200000)⟩,
   ⟨38,5,true,(26831/250000)⟩,
   ⟨46,4,true,(114893/500000)⟩,
   ⟨39,7,true,(40419/100000)⟩,
   ⟨47,6,true,(26241/50000)⟩,
   ⟨27,7,true,(102837/250000)⟩,
   ⟨32,7,false,(688603/1000000)⟩,
   ⟨36,9,true,(40419/100000)⟩,
   ⟨22,8,false,(526731/1000000)⟩,
   ⟨44,8,true,(3959/15625)⟩,
   ⟨29,7,false,(331009/500000)⟩,
   ⟨41,4,true,(10857/40000)⟩,
   ⟨41,5,false,(357333/1000000)⟩,
   ⟨49,8,true,(1747/6250)⟩,
   ⟨16,6,false,(155607/200000)⟩,
   ⟨33,9,false,(325141/500000)⟩,
   ⟨42,6,true,(573279/1000000)⟩,
   ⟨42,7,false,(147871/250000)⟩,
   ⟨18,4,false,(522251/1000000)⟩,
   ⟨53,2,false,(876219/1000000)⟩,
   ⟨51,3,false,(433267/500000)⟩,
   ⟨60,2,true,(4139/5000)⟩,
   ⟨60,10,true,(23749/25000)⟩,
   ⟨61,10,true,(238929/250000)⟩,
   ⟨56,7,true,(226601/500000)⟩,
   ⟨62,7,true,(19381/40000)⟩,
   ⟨13,0,true,(4139/5000)⟩,
   ⟨3,8,false,(104869/200000)⟩,
   ⟨5,8,false,(508281/1000000)⟩,
   ⟨6,5,false,(170079/500000)⟩,
   ⟨7,6,true,(323897/500000)⟩,
   ⟨8,6,false,(774899/1000000)⟩,
   ⟨9,6,false,(154751/200000)⟩,
   ⟨10,9,true,(417771/1000000)⟩,
   ⟨11,9,true,(420481/1000000)⟩,
   ⟨35,1,true,(792039/1000000)⟩,
   ⟨40,11,false,(198543/500000)⟩,
   ⟨15,1,false,(43083/50000)⟩,
   ⟨25,11,true,(207613/1000000)⟩,
   ⟨12,3,true,(659123/1000000)⟩,
   ⟨26,12,true,(78897/500000)⟩,
   ⟨20,12,false,(384529/1000000)⟩,
   ⟨28,13,true,(474001/500000)⟩,
   ⟨31,0,false,(434391/500000)⟩,
   ⟨31,3,true,(697863/1000000)⟩,
   ⟨31,12,false,(65293/200000)⟩,
   ⟨31,13,true,(966481/1000000)⟩,
   ⟨38,5,true,(107931/1000000)⟩,
   ⟨24,8,true,(56439/200000)⟩,
   ⟨41,4,true,(136607/500000)⟩,
   ⟨41,5,false,(163071/500000)⟩,
   ⟨49,8,true,(153647/500000)⟩,
   ⟨16,6,false,(771543/1000000)⟩,
   ⟨33,9,false,(630833/1000000)⟩,
   ⟨42,6,true,(65911/100000)⟩,
   ⟨42,7,false,(583041/1000000)⟩,
   ⟨18,4,false,(253109/500000)⟩,
   ⟨48,4,true,(281521/1000000)⟩,
   ⟨48,5,false,(38337/125000)⟩,
   ⟨53,2,false,(434391/500000)⟩,
   ⟨51,3,false,(43083/50000)⟩,
   ⟨60,2,true,(830167/1000000)⟩,
   ⟨60,10,true,(959727/1000000)⟩,
   ⟨61,10,true,(192383/200000)⟩,
   ⟨62,7,true,(122827/250000)⟩,
   ⟨13,0,true,(830167/1000000)⟩,
   ⟨7,6,true,(330359/500000)⟩,
   ⟨8,6,false,(770541/1000000)⟩,
   ⟨9,6,false,(192499/250000)⟩,
   ⟨11,9,true,(421381/1000000)⟩,
   ⟨35,1,true,(798819/1000000)⟩,
   ⟨40,11,false,(389649/1000000)⟩,
   ⟨15,1,false,(859341/1000000)⟩,
   ⟨25,11,true,(5379/25000)⟩,
   ⟨26,12,true,(6411/40000)⟩,
   ⟨31,0,false,(433703/500000)⟩,
   ⟨31,3,true,(707871/1000000)⟩,
   ⟨31,12,false,(19629/62500)⟩,
   ⟨31,13,true,(121211/125000)⟩,
   ⟨38,5,true,(54111/500000)⟩,
   ⟨49,8,true,(4918/15625)⟩,
   ⟨16,6,false,(383847/500000)⟩,
   ⟨33,9,false,(19501/31250)⟩,
   ⟨42,6,true,(672559/1000000)⟩,
   ⟨42,7,false,(573959/1000000)⟩,
   ⟨18,4,false,(502653/1000000)⟩,
   ⟨34,11,false,(387999/1000000)⟩,
   ⟨48,4,true,(57769/200000)⟩,
   ⟨48,5,false,(58137/200000)⟩,
   ⟨53,2,false,(433703/500000)⟩,
   ⟨51,3,false,(859341/1000000)⟩,
   ⟨60,2,true,(415851/500000)⟩,
   ⟨60,10,true,(962693/1000000)⟩,
   ⟨61,10,true,(241343/250000)⟩,
   ⟨62,7,true,(497871/1000000)⟩,
   ⟨13,0,true,(415851/500000)⟩,
   ⟨11,9,true,(84393/200000)⟩,
   ⟨35,1,true,(400043/500000)⟩,
   ⟨15,1,false,(107177/125000)⟩,
   ⟨25,11,true,(216539/1000000)⟩,
   ⟨26,12,true,(32391/200000)⟩,
   ⟨31,0,false,(173329/200000)⟩,
   ⟨31,3,true,(357273/500000)⟩,
   ⟨31,12,false,(1227/4000)⟩,
   ⟨31,13,true,(485821/500000)⟩,
   ⟨38,5,true,(21693/200000)⟩,
   ⟨49,8,true,(15989/50000)⟩,
   ⟨16,6,false,(765521/1000000)⟩,
   ⟨33,9,false,(77573/125000)⟩,
   ⟨42,6,true,(681193/1000000)⟩,
   ⟨42,7,false,(285509/500000)⟩,
   ⟨18,4,false,(500011/1000000)⟩,
   ⟨34,11,false,(381477/1000000)⟩,
   ⟨48,4,true,(292259/1000000)⟩,
   ⟨48,5,false,(56523/200000)⟩,
   ⟨53,2,false,(173329/200000)⟩,
   ⟨51,3,false,(107177/125000)⟩,
   ⟨60,2,true,(208219/250000)⟩,
   ⟨61,10,true,(483169/500000)⟩,
   ⟨62,7,true,(499793/1000000)⟩,
   ⟨13,0,true,(208219/250000)⟩,
   ⟨4,9,false,(123977/200000)⟩,
   ⟨11,9,true,(422411/1000000)⟩,
   ⟨35,1,true,(800789/1000000)⟩,
   ⟨15,1,false,(856947/1000000)⟩,
   ⟨25,11,true,(2173/10000)⟩,
   ⟨26,12,true,(163029/1000000)⟩,
   ⟨31,0,false,(866069/1000000)⟩,
   ⟨31,3,true,(359751/500000)⟩,
   ⟨31,12,false,(300943/1000000)⟩,
   ⟨31,13,true,(486559/500000)⟩,
   ⟨38,5,true,(27131/250000)⟩,
   ⟨22,8,false,(507453/1000000)⟩,
   ⟨49,8,true,(80613/250000)⟩,
   ⟨16,6,false,(152843/200000)⟩,
   ⟨33,9,false,(154203/250000)⟩,
   ⟨42,6,true,(684009/1000000)⟩,
   ⟨42,7,false,(71163/125000)⟩,
   ⟨18,4,false,(49893/100000)⟩,
   ⟨34,11,false,(3779/10000)⟩,
   ⟨48,4,true,(293747/1000000)⟩,
   ⟨48,5,false,(279299/1000000)⟩,
   ⟨53,2,false,(866069/1000000)⟩,
   ⟨51,3,false,(856947/1000000)⟩,
   ⟨60,2,true,(52079/62500)⟩,
   ⟨61,10,true,(15109/15625)⟩,
   ⟨62,7,true,(500923/1000000)⟩,
   ⟨13,0,true,(52079/62500)⟩,
   ⟨11,9,true,(211279/500000)⟩,
   ⟨35,1,true,(801321/1000000)⟩,
   ⟨15,1,false,(214163/250000)⟩,
   ⟨25,11,true,(108937/500000)⟩,
   ⟨26,12,true,(163411/1000000)⟩,
   ⟨31,0,false,(173181/200000)⟩,
   ⟨31,3,true,(360589/500000)⟩,
   ⟨31,12,false,(14959/50000)⟩,
   ⟨31,13,true,(973583/1000000)⟩,
   ⟨38,5,true,(54281/500000)⟩,
   ⟨22,8,false,(25329/50000)⟩,
   ⟨49,8,true,(161881/500000)⟩,
   ⟨16,6,false,(38191/50000)⟩,
   ⟨33,9,false,(153727/250000)⟩,
   ⟨42,6,true,(85721/125000)⟩,
   ⟨42,7,false,(568521/1000000)⟩,
   ⟨18,4,false,(249227/500000)⟩,
   ⟨34,11,false,(7527/20000)⟩,
   ⟨48,4,true,(294533/1000000)⟩,
   ⟨48,5,false,(277619/1000000)⟩,
   ⟨53,2,false,(173181/200000)⟩,
   ⟨51,3,false,(214163/250000)⟩,
   ⟨60,2,true,(208367/250000)⟩,
   ⟨61,10,true,(483637/500000)⟩,
   ⟨62,7,true,(501483/1000000)⟩,
   ⟨13,0,true,(208367/250000)⟩,
   ⟨11,9,true,(105659/250000)⟩,
   ⟨35,1,true,(801473/1000000)⟩,
   ⟨15,1,false,(856489/1000000)⟩,
   ⟨25,11,true,(218037/1000000)⟩,
   ⟨26,12,true,(81807/500000)⟩,
   ⟨31,0,false,(865809/1000000)⟩,
   ⟨31,3,true,(144413/200000)⟩,
   ⟨31,12,false,(298201/1000000)⟩,
   ⟨31,13,true,(243459/250000)⟩,
   ⟨38,5,true,(54291/500000)⟩,
   ⟨22,8,false,(50633/100000)⟩,
   ⟨24,9,true,(422961/1000000)⟩,
   ⟨49,8,true,(324499/1000000)⟩,
   ⟨16,6,false,(381791/500000)⟩,
   ⟨33,9,false,(613981/1000000)⟩,
   ⟨42,6,true,(137309/200000)⟩,
   ⟨42,7,false,(56819/100000)⟩,
   ⟨18,4,false,(498191/1000000)⟩,
   ⟨34,11,false,(375631/1000000)⟩,
   ⟨48,4,true,(294877/1000000)⟩,
   ⟨48,5,false,(138423/500000)⟩,
   ⟨53,2,false,(865809/1000000)⟩,
   ⟨51,3,false,(856489/1000000)⟩,
   ⟨60,2,true,(416787/500000)⟩,
   ⟨61,10,true,(30231/31250)⟩,
   ⟨62,7,true,(100341/200000)⟩,
   ⟨13,0,true,(416787/500000)⟩,
   ⟨35,1,true,(400781/500000)⟩,
   ⟨15,1,false,(856431/1000000)⟩,
   ⟨25,11,true,(218133/1000000)⟩,
   ⟨26,12,true,(163713/1000000)⟩,
   ⟨31,0,false,(432879/500000)⟩,
   ⟨31,3,true,(722519/1000000)⟩,
   ⟨31,12,false,(297683/1000000)⟩,
   ⟨31,13,true,(60873/62500)⟩,
   ⟨22,8,false,(63273/125000)⟩,
   ⟨24,9,true,(423197/1000000)⟩,
   ⟨49,8,true,(8121/25000)⟩,
   ⟨16,6,false,(95433/125000)⟩,
   ⟨33,9,false,(306773/500000)⟩,
   ⟨42,6,true,(686877/1000000)⟩,
   ⟨42,7,false,(113603/200000)⟩,
   ⟨18,4,false,(124521/250000)⟩,
   ⟨34,11,false,(375269/1000000)⟩,
   ⟨48,4,true,(295031/1000000)⟩,
   ⟨48,5,false,(276497/1000000)⟩,
   ⟨53,2,false,(432879/500000)⟩,
   ⟨51,3,false,(856431/1000000)⟩,
   ⟨60,2,true,(833617/1000000)⟩,
   ⟨61,10,true,(967457/1000000)⟩,
   ⟨62,7,true,(7841/15625)⟩,
   ⟨13,0,true,(833617/1000000)⟩]

theorem midRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : midRootpmmpmpppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmpppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmpppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmpppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : boxRootpmmpmpppmm.Holds x := by
  have hb := midRootpmmpmpppmm_sound S hp
  have hf := factorsRootpmmpmpppmm_sound S hp
  have b0 : Box.Holds [((789139/1000000),(876219/1000000)),((197213/250000),(433267/500000)),((789139/1000000),(879759/1000000)),((323949/500000),(218333/250000)),((10857/40000),(138901/250000)),((26831/250000),(357333/1000000)),((573279/1000000),(155607/200000)),((102837/250000),(331009/500000)),((1747/6250),(526731/1000000)),((40419/100000),(325141/500000)),((117309/125000),1),((50991/250000),(200313/500000)),((15251/125000),(108071/250000)),((185017/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmpppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((4139/5000),(434391/500000)),((792039/1000000),(43083/50000)),((4139/5000),(876219/1000000)),((697863/1000000),(433267/500000)),((10857/40000),(522251/1000000)),((107931/1000000),(170079/500000)),((323897/500000),(154751/200000)),((19381/40000),(147871/250000)),((56439/200000),(508281/1000000)),((420481/1000000),(325141/500000)),((238929/250000),1),((207613/1000000),(198543/500000)),((78897/500000),(65293/200000)),((966481/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmpppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((830167/1000000),(433703/500000)),((798819/1000000),(859341/1000000)),((830167/1000000),(434391/500000)),((707871/1000000),(43083/50000)),((281521/1000000),(253109/500000)),((54111/500000),(38337/125000)),((330359/500000),(192499/250000)),((122827/250000),(583041/1000000)),((4918/15625),(508281/1000000)),((421381/1000000),(630833/1000000)),((192383/200000),1),((5379/25000),(389649/1000000)),((6411/40000),(19629/62500)),((121211/125000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmpppmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((415851/500000),(173329/200000)),((400043/500000),(107177/125000)),((415851/500000),(433703/500000)),((357273/500000),(859341/1000000)),((57769/200000),(500011/1000000)),((21693/200000),(58137/200000)),((681193/1000000),(765521/1000000)),((497871/1000000),(285509/500000)),((15989/50000),(508281/1000000)),((84393/200000),(77573/125000)),((241343/250000),1),((216539/1000000),(381477/1000000)),((32391/200000),(1227/4000)),((485821/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmpppmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((208219/250000),(866069/1000000)),((800789/1000000),(856947/1000000)),((52079/62500),(866069/1000000)),((359751/500000),(856947/1000000)),((293747/1000000),(49893/100000)),((27131/250000),(279299/1000000)),((684009/1000000),(152843/200000)),((499793/1000000),(71163/125000)),((80613/250000),(507453/1000000)),((422411/1000000),(154203/250000)),((483169/500000),1),((2173/10000),(3779/10000)),((163029/1000000),(300943/1000000)),((486559/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpmmpmpppmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((208367/250000),(173181/200000)),((801473/1000000),(856489/1000000)),((208367/250000),(173181/200000)),((360589/500000),(214163/250000)),((294533/1000000),(249227/500000)),((54281/500000),(277619/1000000)),((85721/125000),(38191/50000)),((501483/1000000),(568521/1000000)),((161881/500000),(25329/50000)),((105659/250000),(153727/250000)),((483637/500000),1),((108937/500000),(7527/20000)),((163411/1000000),(14959/50000)),((973583/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootpmmpmpppmm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((416787/500000),(432879/500000)),((400781/500000),(856431/1000000)),((416787/500000),(865809/1000000)),((722519/1000000),(856489/1000000)),((294877/1000000),(498191/1000000)),((54291/500000),(138423/500000)),((137309/200000),(381791/500000)),((100341/200000),(56819/100000)),((324499/1000000),(50633/100000)),((422961/1000000),(613981/1000000)),((30231/31250),1),((218133/1000000),(375631/1000000)),((163713/1000000),(297683/1000000)),((60873/62500),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootpmmpmpppmm.drop 192).take 32) (by decide +kernel)
  have b7 : Box.Holds [((833617/1000000),(432879/500000)),((400781/500000),(856431/1000000)),((833617/1000000),(432879/500000)),((722519/1000000),(856431/1000000)),((295031/1000000),(124521/250000)),((54291/500000),(276497/1000000)),((686877/1000000),(95433/125000)),((7841/15625),(113603/200000)),((8121/25000),(63273/125000)),((423197/1000000),(306773/500000)),((967457/1000000),1),((218133/1000000),(375269/1000000)),((163713/1000000),(297683/1000000)),((60873/62500),1)] x :=
    refineBox_sound b6 hf (cs := (cutsRootpmmpmpppmm.drop 224).take 17) (by decide +kernel)
  exact b7

def combinationRootpmmpmpppmm : Combination := ⟨[.coordinate 0 true,.coordinate 12 false,.coordinate 2 true,.coordinate 4 true,.coordinate 10 false,.coordinate 7 true,.physical 51,.coordinate 12 true,.coordinate 0 false,.coordinate 1 false,.coordinate 2 false,.coordinate 9 false,.physical 52,.coordinate 1 true,.coordinate 6 true,.coordinate 13 false,.coordinate 8 true,.physical 53,.coordinate 9 true,.coordinate 6 false,.coordinate 10 true,.coordinate 7 false,.coordinate 11 false,.coordinate 11 true,.coordinate 3 true,.coordinate 13 true,.coordinate 5 false,.coordinate 8 false,.coordinate 3 false,.coordinate 4 false,.physical 30,.physical 20,.physical 31,.physical 21,.physical 24,.physical 17,.physical 16,.physical 33,.physical 23,.physical 42,.physical 50,.physical 57,.physical 0,.physical 1,.physical 55,.physical 58,.physical 2,.physical 59,.physical 13,.physical 14,.physical 54],
   [(1,[0,0,1]),
    (8,[0,1,2]),
    (1,[0,3,4]),
    (1,[0,5,6]),
    (4,[0,4,7]),
    (4,[0,6,8]),
    (17,[0,4,9]),
    (17,[0,6,10]),
    (10,[0,4,11]),
    (2,[0,6,11]),
    (1,[0,4,12]),
    (7,[0,6,6]),
    (1,[13,14,15]),
    (6,[5,11,13]),
    (11,[5,13,15]),
    (27,[13,16,17]),
    (51,[13,18,19]),
    (24,[13,15,18]),
    (21,[13,15,20]),
    (23,[8,13,17]),
    (18,[10,13,15]),
    (3,[4,13,21]),
    (31,[13,17,22]),
    (2,[6,13,22]),
    (3,[13,15,17]),
    (6,[2,6,14]),
    (48,[2,5,6]),
    (15,[2,18,19]),
    (34,[2,9,23]),
    (11,[2,19,23]),
    (12,[2,19,19]),
    (42,[2,19,21]),
    (39,[2,12,19]),
    (31,[2,4,11]),
    (6,[5,6,24]),
    (6,[8,15,24]),
    (14,[4,10,24]),
    (4,[6,14,23]),
    (1,[6,14,25]),
    (1,[4,14,26]),
    (23,[4,14,21]),
    (1,[6,14,21]),
    (46,[4,11,14]),
    (1,[1,14,17]),
    (6,[5,6,18]),
    (3,[5,6,20]),
    (42,[5,19,23]),
    (58,[5,23,27]),
    (2,[5,7,8]),
    (10,[5,6,25]),
    (5,[5,12,28]),
    (42,[4,5,21]),
    (37,[5,6,21]),
    (32,[5,12,27]),
    (15,[4,5,12]),
    (21,[5,6,22]),
    (14,[5,6,12]),
    (23,[12,16,23]),
    (1,[7,10,16]),
    (26,[4,10,16]),
    (3,[10,16,17]),
    (9,[16,17,22]),
    (1,[7,18,19]),
    (20,[6,18,25]),
    (4,[9,9,18]),
    (24,[6,10,18]),
    (18,[6,20,25]),
    (6,[10,17,20]),
    (3,[15,20,27]),
    (37,[17,20,27]),
    (8,[6,17,20]),
    (59,[10,23,27]),
    (52,[11,19,23]),
    (1,[6,10,25]),
    (2,[4,25,29]),
    (1,[8,12,28]),
    (5,[4,8,19]),
    (5,[4,8,21]),
    (4,[8,15,27]),
    (10,[8,12,12]),
    (2,[9,11,17]),
    (7,[1,9,17]),
    (1,[10,17,28]),
    (52,[4,10,19]),
    (9,[10,15,19]),
    (12,[10,17,19]),
    (31,[4,10,21]),
    (14,[6,10,21]),
    (20,[10,15,27]),
    (24,[10,12,27]),
    (14,[1,4,10]),
    (1,[17,19,28]),
    (1,[4,21,29]),
    (2,[1,4,26]),
    (23,[19,19,22]),
    (23,[17,19,27]),
    (7,[11,17,19]),
    (19,[17,19,22]),
    (2,[6,19,22]),
    (6,[6,17,19]),
    (46,[4,21,27]),
    (25,[17,21,27]),
    (42,[4,11,21]),
    (3,[1,4,11]),
    (11,[4,11,12]),
    (6,[6,6,22]),
    (6,[6,30]),
    (9,[31]),
    (7,[13,31]),
    (19,[18,31]),
    (14,[20,31]),
    (8,[2,32]),
    (1,[14,32]),
    (2,[5,32]),
    (1,[18,32]),
    (4,[20,32]),
    (7,[9,32]),
    (1,[12,32]),
    (25,[33]),
    (6,[18,33]),
    (9,[25,33]),
    (7,[12,33]),
    (34,[34]),
    (6,[2,34]),
    (37,[20,34]),
    (4,[25,34]),
    (4,[9,34]),
    (34,[22,34]),
    (3,[35]),
    (3,[20,35]),
    (1,[8,35]),
    (20,[10,35]),
    (12,[36]),
    (4,[0,36]),
    (62,[2,36]),
    (6,[24,36]),
    (8,[20,36]),
    (1,[19,36]),
    (37,[21,36]),
    (21,[22,36]),
    (1,[15,36]),
    (11,[12,36]),
    (23,[37]),
    (1,[0,37]),
    (23,[13,37]),
    (23,[14,37]),
    (6,[38]),
    (14,[2,38]),
    (63,[20,38]),
    (100,[23,38]),
    (25,[9,38]),
    (23,[19,38]),
    (42,[21,38]),
    (1,[1,38]),
    (26,[12,38]),
    (2,[39]),
    (7,[13,39]),
    (13,[24,39]),
    (11,[14,39]),
    (6,[8,39]),
    (2,[10,39]),
    (1,[11,39]),
    (39,[22,39]),
    (35,[40]),
    (19,[0,40]),
    (31,[2,40]),
    (23,[19,40]),
    (42,[21,40]),
    (17,[4,41]),
    (13,[4,42]),
    (10,[4,43]),
    (6,[17,44]),
    (8,[6,44]),
    (11,[4,45]),
    (4,[4,46]),
    (10,[6,47]),
    (9,[22,48]),
    (7,[0,49]),
    (7,[25,49]),
    (2,[17,50])]⟩

theorem terminalRootpmmpmpppmm_checked : combinationRootpmmpmpppmm.check polynomialsRootpmmpmpppmm boxRootpmmpmpppmm = true := by decide +kernel

theorem caseRootpmmpmpppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmpppmm) : False :=
  Combination.false_of_check (boxRootpmmpmpppmm_sound S hp) (factorsRootpmmpmpppmm_sound S hp) terminalRootpmmpmpppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
