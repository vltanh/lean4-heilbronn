module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpm

/-! Exact signed and affine deductions for rootpppmmmpmp. -/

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

def pathRootpppmmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) true]

def inputRootpppmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : inputRootpppmmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmp) (by decide +kernel) hp))) (boxRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmp : List SignStep := [
   .box (0,5,9) true (-1126376781/500000000000),
   .box (0,6,9) true (-201427135347/1000000000000),
   .box (0,7,9) true (-10662166567/1000000000000),
   .box (1,3,5) false (144448627/50000000000),
   .box (1,4,5) false (-49336180439/500000000000),
   .box (2,3,5) true (17372698203/200000000000),
   .box (3,5,9) false (-25680076899/200000000000),
   .box (4,5,8) true (13804339119/1000000000000),
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (125938303117/200000000000) .box,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (682910440137/1000000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,1,2,3,6⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,1,2,3,9⟩ (Bracket.fact (7,3,9) true)]

def tableRootpppmmmpmp : List SFact := conclusions (initial ++ pathRootpppmmmpmp) traceRootpppmmmpmp

theorem signsRootpppmmmpmp_checked :
    replaySigns inputRootpppmmmpmp (initial ++ pathRootpppmmmpmp) traceRootpppmmmpmp = some tableRootpppmmmpmp := by decide +kernel

theorem signsRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : AllHold (SFact.Holds V) tableRootpppmmmpmp :=
  S.stage_signs hp (inputRootpppmmmpmp_sound S hp) signsRootpppmmmpmp_checked

def seedsRootpppmmmpmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(74891/500000)⟩ 0,(74891/500000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 2,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.ancestor ⟨136,true,(159377/1000000)⟩ 3,(159377/1000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(39361/125000)⟩ 5,(39361/125000)),
   (.ancestor ⟨157,true,(16111/125000)⟩ 6,(16111/125000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(157339/500000)⟩ 7,(157339/500000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨256,true,(64339/500000)⟩ 8,(64339/500000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 9,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.ancestor ⟨347,true,(28199/250000)⟩ 10,(28199/250000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(164609/1000000)⟩ 11,(164609/1000000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.ancestor ⟨379,true,(216883/1000000)⟩ 12,(216883/1000000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,5) true .box,(209690796843/500000000000)),
   (.ancestor ⟨26,false,(608419/1000000)⟩ 13,(608419/1000000)),
   (.ancestor ⟨27,false,(623601/1000000)⟩ 14,(623601/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(20933734363/25000000000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨126,false,(603873/1000000)⟩ 15,(603873/1000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 16,(153/500)),
   (.cap (1,3,5) false .box,(387005415729/500000000000)),
   (.ancestor ⟨156,false,(77727/125000)⟩ 17,(77727/125000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(624473/1000000)⟩ 18,(624473/1000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨269,false,(583131/1000000)⟩ 19,(583131/1000000)),
   (.cap (3,4,5) true .box,(337990618377/500000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,5,8) true .box,(32177840329/50000000000)),
   (.cap (3,5,9) false .box,(396082372139/500000000000))]

def ancestorsRootpppmmmpmp : Array Endpoint := #[
   ⟨26,true,(74891/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨136,true,(159377/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(39361/125000)⟩,
   ⟨157,true,(16111/125000)⟩,
   ⟨235,true,(157339/500000)⟩,
   ⟨256,true,(64339/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨347,true,(28199/250000)⟩,
   ⟨369,true,(164609/1000000)⟩,
   ⟨379,true,(216883/1000000)⟩,
   ⟨26,false,(608419/1000000)⟩,
   ⟨27,false,(623601/1000000)⟩,
   ⟨126,false,(603873/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨156,false,(77727/125000)⟩,
   ⟨235,false,(624473/1000000)⟩,
   ⟨269,false,(583131/1000000)⟩]

theorem seedsRootpppmmmpmp_checked :
    (seedsRootpppmmmpmp.all (fun (b,v) => b.check inputRootpppmmmpmp tableRootpppmmmpmp ancestorsRootpppmmmpmp v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmpValue0 :
    recordAt recordsRootpppmmmpm 283 = (⟨26,true,(74891/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue2 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue3 :
    recordAt recordsRootpppmmmpm 288 = (⟨136,true,(159377/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue5 :
    recordAt recordsRootpppmmmpm 262 = (⟨156,true,(39361/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue6 :
    recordAt recordsRootpppmmmpm 259 = (⟨157,true,(16111/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue7 :
    recordAt recordsRootpppmmmpm 263 = (⟨235,true,(157339/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue8 :
    recordAt recordsRootpppmmmpm 260 = (⟨256,true,(64339/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue9 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue10 :
    recordAt recordsRootpppmmmpm 85 = (⟨347,true,(28199/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue11 :
    recordAt recordsRootpppmmmpm 280 = (⟨369,true,(164609/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue12 :
    recordAt recordsRootpppmmmpm 286 = (⟨379,true,(216883/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue13 :
    recordAt recordsRootpppmmmpm 294 = (⟨26,false,(608419/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue14 :
    recordAt recordsRootpppmmmpm 285 = (⟨27,false,(623601/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue15 :
    recordAt recordsRootpppmmmpm 287 = (⟨126,false,(603873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue16 :
    recordAt recordsRootpppmmmpm 81 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue17 :
    recordAt recordsRootpppmmmpm 295 = (⟨156,false,(77727/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue18 :
    recordAt recordsRootpppmmmpm 293 = (⟨235,false,(624473/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpValue19 :
    recordAt recordsRootpppmmmpm 296 = (⟨269,false,(583131/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : RecordsHold A ancestorsRootpppmmmpmp := by
  intro i hi
  have h : i < 20 := hi
  interval_cases i
  · change (⟨26,true,(74891/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue0 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 283)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 123)
  · change (⟨136,true,(159377/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue3 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 288)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(39361/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue5 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 262)
  · change (⟨157,true,(16111/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue6 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 259)
  · change (⟨235,true,(157339/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue7 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 263)
  · change (⟨256,true,(64339/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue8 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 260)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 132)
  · change (⟨347,true,(28199/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue10 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 85)
  · change (⟨369,true,(164609/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue11 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 280)
  · change (⟨379,true,(216883/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue12 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 286)
  · change (⟨26,false,(608419/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue13 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 294)
  · change (⟨27,false,(623601/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue14 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 285)
  · change (⟨126,false,(603873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue15 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 287)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue16 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 81)
  · change (⟨156,false,(77727/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue17 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 295)
  · change (⟨235,false,(624473/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue18 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 293)
  · change (⟨269,false,(583131/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpValue19 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmp) (by decide +kernel) hp)) 296)

def stepsRootpppmmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [37,40,46],⟨345,true,(74699/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [29,3,19,8,58],⟨129,true,(57447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,35,19,6,3,28,58],⟨127,true,(113851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [18,35,41,73,24,29,67],⟨137,true,(154423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,23,21,40,19,46,61],⟨579,true,(3249/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [29,24,19,34,73,41,59],⟨679,true,(19643/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [34,74,24],⟨126,true,(299851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,34,77],⟨269,true,(56843/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [45,40,76],⟨359,true,(413851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,3,4) [5,6,7] false)) [57],⟨23,true,(46157/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [55,31,12,4,49,74],⟨125,false,(131487/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [55,31,12,4,3,73,25],⟨159,true,(19253/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [60,34,24,74,49,54],⟨27,false,(311691/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [60,34,24,74,50,5],⟨67,false,(236399/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [60,34,24,74,19,29,43],⟨379,true,(108471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [63,47,24,23,17,72,36],⟨347,true,(127853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [65,39,30,27,51,53],⟨26,false,(302853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [65,39,30,27,82,62],⟨156,false,(310899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [65,39,30,27,29,80],⟨369,true,(164987/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,4,false⟩) [66,90,79,27,52,57,11],⟨46,false,(93761/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [66,90,79,27,59,19],⟨136,false,(95867/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [67,77,35,34,16,22,83],⟨157,true,(32227/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [68,46,40,87,19,21,83],⟨179,true,(97359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,87,64,65],⟨237,false,(269067/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,3,8,false⟩) [68,46,40,87,69,70],⟨378,false,(8406/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,26,31,32],⟨256,true,(3283/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [40,75,93],⟨135,true,(376331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [93,24,47],⟨156,true,(78727/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,97,39],⟨235,true,(7933/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [87,40,46],⟨345,true,(313853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [86,40,76],⟨359,true,(41391/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [27,98,39,14,65],⟨136,true,(159399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [29,39,27,102,65],⟨369,true,(41249/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [103,35,41,73,24,29,67],⟨137,true,(154427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,93,21,40,19,46,61],⟨579,true,(51987/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,85],⟨26,true,(30011/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [84,31,12,4,49,74],⟨125,false,(525861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [84,31,12,4,3,73,94],⟨159,true,(24229/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [84,31,12,4,51,95],⟨235,false,(77891/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [60,34,24,74,49,88],⟨27,false,(62287/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [60,34,24,74,50,107],⟨67,false,(118189/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [60,34,24,74,19,29,104],⟨379,true,(43403/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [89,47,24,93,17,101,36],⟨347,true,(65053/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [110,39,97,27,51,53],⟨26,false,(605343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [110,39,97,27,59,16],⟨126,false,(603277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [110,39,97,27,108,62],⟨156,false,(621457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [110,39,97,27,66,33],⟨269,false,(582541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [118,77,35,34,16,99,109],⟨157,true,(129051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [68,46,40,114,19,21,109],⟨179,true,(12187/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,114,64,110],⟨237,false,(537159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,100,31,32],⟨256,true,(131777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [40,105,119],⟨135,true,(188239/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [119,24,47],⟨156,true,(315051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,122,39],⟨235,true,(317777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [114,40,46],⟨345,true,(158053/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [113,40,106],⟨359,true,(413989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [27,123,39,14,110],⟨136,true,(31953/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [29,39,27,127,110],⟨369,true,(41341/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [128,35,41,73,24,29,118],⟨137,true,(154641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,119,21,40,19,46,61],⟨579,true,(52009/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,112],⟨26,true,(75033/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [111,31,12,4,49,74],⟨125,false,(262829/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [111,31,12,4,3,73,120],⟨159,true,(4847/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [111,31,12,4,51,121],⟨235,false,(622859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [116,34,24,74,49,115],⟨27,false,(622653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [116,34,24,74,50,132],⟨67,false,(118119/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [116,34,24,74,19,29,129],⟨379,true,(10859/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [117,47,24,119,17,126,36],⟨347,true,(130463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [135,39,122,27,51,53],⟨26,false,(60527/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [135,39,122,27,59,16],⟨126,false,(301579/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [135,39,122,27,133,62],⟨156,false,(621361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [135,39,122,27,66,33],⟨269,false,(291211/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [143,77,35,34,16,124,134],⟨157,true,(25817/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [68,46,40,139,19,21,134],⟨179,true,(48751/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,139,64,135],⟨237,false,(134241/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,125,31,32],⟨256,true,(8241/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [40,130,144],⟨135,true,(188363/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [144,24,47],⟨156,true,(63017/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,147,39],⟨235,true,(9933/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [139,40,46],⟨345,true,(316463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [138,40,131],⟨359,true,(207099/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [27,148,39,14,135],⟨136,true,(159871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [29,39,27,152,135],⟨369,true,(82733/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [153,35,41,73,24,29,143],⟨137,true,(15469/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,144,21,40,19,46,61],⟨579,true,(26007/250000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,137],⟨26,true,(75071/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [136,31,12,4,49,74],⟨125,false,(525571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [136,31,12,4,3,73,145],⟨159,true,(48471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [136,31,12,4,51,146],⟨235,false,(622777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [141,34,24,74,49,140],⟨27,false,(622609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [141,34,24,74,50,157],⟨67,false,(472409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [141,34,24,74,19,29,154],⟨379,true,(108609/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [142,47,24,144,17,151,36],⟨347,true,(130523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [160,39,147,27,51,53],⟨26,false,(9457/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [160,39,147,27,59,16],⟨126,false,(603121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [160,39,147,27,158,62],⟨156,false,(38833/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [160,39,147,27,66,33],⟨269,false,(291193/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [168,77,35,34,16,149,159],⟨157,true,(129093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [68,46,40,164,19,21,159],⟨179,true,(97503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,164,64,160],⟨237,false,(107381/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,150,31,32],⟨256,true,(13187/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [40,155,169],⟨135,true,(376783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [169,24,47],⟨156,true,(315093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,172,39],⟨235,true,(31787/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [164,40,46],⟨345,true,(316523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [163,40,156],⟨359,true,(207123/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [27,173,39,14,160],⟨136,true,(159901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [29,39,27,177,160],⟨369,true,(33099/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [178,35,41,73,24,29,168],⟨137,true,(9669/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,169,21,40,19,46,61],⟨579,true,(10403/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [40,180,169],⟨135,true,(376797/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,162],⟨26,true,(150161/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [161,31,12,4,49,74],⟨125,false,(262777/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [161,31,12,4,51,171],⟨235,false,(622757/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [166,34,24,74,49,165],⟨27,false,(155649/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [166,34,24,74,50,183],⟨67,false,(472389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [166,34,24,74,19,29,179],⟨379,true,(21723/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [167,47,24,169,17,176,36],⟨347,true,(65267/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [185,39,172,27,51,53],⟨26,false,(605243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [185,39,172,27,59,16],⟨126,false,(75389/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [185,39,172,27,14,182],⟨136,true,(39977/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [185,39,172,27,184,62],⟨156,false,(15533/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [185,39,172,27,66,33],⟨269,false,(582377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [66,188,35,28,0,1,3],⟨17,true,(187409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [194,77,35,34,16,174,159],⟨157,true,(25819/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,189,64,185],⟨237,false,(53689/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,175,31,32],⟨256,true,(4121/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [24,195,13],⟨16,true,(373409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [196,24,47],⟨156,true,(63019/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,198,39],⟨235,true,(19867/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [189,40,46],⟨345,true,(158267/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [188,40,181],⟨359,true,(20713/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [29,39,27,203,185],⟨369,true,(165503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [192,35,41,73,24,29,194],⟨137,true,(38677/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 3 4 9)) [38,196,21,40,19,46,61],⟨579,true,(104031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [40,205,196],⟨135,true,(376803/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,187],⟨26,true,(75083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,4,true⟩) [186,31,12,4,2,15,20],⟨145,true,(9451/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [186,31,12,4,3,73,170],⟨159,true,(96943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [186,31,12,4,51,197],⟨235,false,(19461/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [59,27,192,78,3,56,58],⟨69,false,(207429/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [191,34,24,74,49,190],⟨27,false,(622593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [191,34,24,74,50,208],⟨67,false,(7381/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [191,34,24,74,19,29,204],⟨379,true,(217233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [193,47,24,196,17,202,36],⟨347,true,(16317/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,2,true⟩) [211,39,198,27,51,53],⟨26,false,(302621/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [211,39,198,27,59,16],⟨126,false,(60311/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [211,39,198,27,14,207],⟨136,true,(15991/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [211,39,198,27,15,17,209],⟨146,true,(40863/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [211,39,198,27,66,33],⟨269,false,(4659/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [221,77,35,34,16,200,210],⟨157,true,(16137/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,216,64,211],⟨237,false,(536887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [96,48,42,41,201,31,32],⟨256,true,(131873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [222,24,47],⟨156,true,(39387/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [27,224,39],⟨235,true,(317873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [216,40,46],⟨345,true,(39567/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [215,40,206],⟨359,true,(51783/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [219,35,41,73,24,29,221],⟨137,true,(154709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 4 5 7)) [10,215,46,9,12,38,71],⟨47,true,(1633/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [40,229,222],⟨135,true,(75361/200000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [6,214],⟨26,true,(18771/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [213,31,12,4,51,223],⟨235,false,(622751/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [218,34,24,74,49,217],⟨27,false,(9728/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [218,34,24,74,50,232],⟨67,false,(472383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [233,39,224,27,14,231],⟨136,true,(159911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [233,39,224,27,29,228],⟨369,true,(33101/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,2,3,true⟩) [68,46,40,216,64,233],⟨237,false,(268443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [218,34,24,74,19,29,237],⟨379,true,(108617/500000)⟩⟩]

def recordsRootpppmmmpmp : Array Endpoint := recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 168

private theorem areaRootpppmmmpmpSlice0 :
    runArea tableRootpppmmmpmp (seedRecords seedsRootpppmmmpmp) ((stepsRootpppmmmpmp.drop 0).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 20) := by decide +kernel

private theorem areaRootpppmmmpmpSlice1 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 20) ((stepsRootpppmmmpmp.drop 20).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 40) := by decide +kernel

private theorem areaRootpppmmmpmpSlice2 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 40) ((stepsRootpppmmmpmp.drop 40).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 60) := by decide +kernel

private theorem areaRootpppmmmpmpSlice3 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 60) ((stepsRootpppmmmpmp.drop 60).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 80) := by decide +kernel

private theorem areaRootpppmmmpmpSlice4 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 80) ((stepsRootpppmmmpmp.drop 80).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 100) := by decide +kernel

private theorem areaRootpppmmmpmpSlice5 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 100) ((stepsRootpppmmmpmp.drop 100).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 120) := by decide +kernel

private theorem areaRootpppmmmpmpSlice6 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 120) ((stepsRootpppmmmpmp.drop 120).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 140) := by decide +kernel

private theorem areaRootpppmmmpmpSlice7 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 140) ((stepsRootpppmmmpmp.drop 140).take 20) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 160) := by decide +kernel

private theorem areaRootpppmmmpmpSlice8 :
    runArea tableRootpppmmmpmp (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 160) ((stepsRootpppmmmpmp.drop 160).take 8) =
      some (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 168) := by decide +kernel

theorem recordsRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : RecordsHold A recordsRootpppmmmpmp := by
  have hsigns := signsRootpppmmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmp_sound S hp) (ancestorsRootpppmmmpmp_sound S hp) seedsRootpppmmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 20) :=
    S.run_area hsigns hbase areaRootpppmmmpmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 40) :=
    S.run_area hsigns h0 areaRootpppmmmpmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 60) :=
    S.run_area hsigns h1 areaRootpppmmmpmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 80) :=
    S.run_area hsigns h2 areaRootpppmmmpmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 100) :=
    S.run_area hsigns h3 areaRootpppmmmpmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 120) :=
    S.run_area hsigns h4 areaRootpppmmmpmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 140) :=
    S.run_area hsigns h5 areaRootpppmmmpmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 160) :=
    S.run_area hsigns h6 areaRootpppmmmpmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmmpmp stepsRootpppmmmpmp 168) :=
    S.run_area hsigns h7 areaRootpppmmmpmpSlice8
  exact h8

def factorsRootpppmmmpmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,50,24,195,13,199,0,0⟩,[((1653034623/2500000000),[0,6]),((-1885534623/2500000000),[0,8]),((-1885534623/2500000000),[6,9]),((1885534623/2500000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,66,239,35,28,0,1,3⟩,[((-12436409437473/500000000000000),[]),((-93/1000),[0]),((-108617/500000),[0,1]),((428341832661/500000000000),[0,8]),((-279/1000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,2,false⟩,66,239,35,28,0,81,8⟩,[((-93/1000),[1,2]),((428341832661/500000000000),[1,9]),((-279/1000),[1,13])]⟩,
   ⟨.endpoint (2,3,9) true 29,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,5) true 226,[((-317873/1000000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,6,9) true 79,[((-56843/200000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,8) true 44,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 39,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,2,3) true 14,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,6) true 225,[((-39387/125000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,7) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 4,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,7) true 12,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,3,4) [5,6,7] false) true,[((-2/91),[]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,50⟩,[((-526064159817/2500000000000),[]),((-671965377/2500000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),234,0⟩,[((-339264/1953125),[]),((-50051/125000),[0,1]),((1023/1000),[0,8]),((279/1000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),6,235⟩,[((-131794857/1000000000),[]),((1023/1000),[1,7]),((-550617/1000000),[1,9]),((279/1000),[6,9]),((-279/1000),[7,8])]⟩]

def polynomialsRootpppmmmpmp : List Polynomial := factorsRootpppmmmpmp.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : ∀ p ∈ polynomialsRootpppmmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpmp_sound S hp) (signsRootpppmmmpmp_sound S hp) (recordsRootpppmmmpmp_sound S hp)
  decide +kernel

def midRootpppmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootpppmmmpmp : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((27661/62500),(874923/1000000)),((46647/125000),(212451/250000)),((174173/1000000),(578843/1000000)),((106291/1000000),(235147/500000)),((486531/1000000),(171459/200000)),((256613/1000000),(173097/250000)),((56493/200000),(318509/500000)),((320199/1000000),(11036/15625)),((356243/500000),1),((106291/1000000),(121523/250000)),((106291/1000000),(144963/500000)),((417837/500000),1)]

def cutsRootpppmmmpmp : List Cut := [
   ⟨5,6,true,(484137/1000000)⟩,
   ⟨4,4,false,(583471/1000000)⟩,
   ⟨10,5,false,(476631/1000000)⟩,
   ⟨18,3,false,(427229/500000)⟩,
   ⟨19,7,true,(4623/20000)⟩,
   ⟨20,8,true,(263909/1000000)⟩,
   ⟨21,7,true,(7927/31250)⟩,
   ⟨0,9,false,(178891/250000)⟩,
   ⟨1,8,true,(2821/10000)⟩,
   ⟨2,9,true,(319473/1000000)⟩,
   ⟨9,0,false,(875793/1000000)⟩,
   ⟨6,11,false,(245563/500000)⟩,
   ⟨7,7,false,(349359/500000)⟩,
   ⟨15,4,true,(171657/1000000)⟩,
   ⟨11,9,false,(141809/200000)⟩,
   ⟨4,4,false,(291719/500000)⟩,
   ⟨10,5,false,(472791/1000000)⟩,
   ⟨17,2,false,(875793/1000000)⟩,
   ⟨16,1,false,(875793/1000000)⟩,
   ⟨18,3,false,(850699/1000000)⟩,
   ⟨21,7,true,(6407/25000)⟩,
   ⟨1,8,true,(282249/1000000)⟩,
   ⟨12,11,true,(106189/1000000)⟩,
   ⟨14,12,true,(106189/1000000)⟩,
   ⟨3,12,false,(5801/20000)⟩,
   ⟨8,2,true,(441367/1000000)⟩,
   ⟨9,0,false,(437543/500000)⟩,
   ⟨13,5,true,(106189/1000000)⟩,
   ⟨6,8,false,(159369/250000)⟩,
   ⟨6,11,false,(487079/1000000)⟩,
   ⟨5,6,true,(60561/125000)⟩,
   ⟨7,7,false,(694093/1000000)⟩,
   ⟨15,4,true,(21679/125000)⟩,
   ⟨11,9,false,(707017/1000000)⟩,
   ⟨4,4,false,(579891/1000000)⟩,
   ⟨10,5,false,(18837/40000)⟩,
   ⟨17,2,false,(437543/500000)⟩,
   ⟨16,1,false,(437543/500000)⟩,
   ⟨18,3,false,(849971/1000000)⟩,
   ⟨21,7,true,(256367/1000000)⟩,
   ⟨1,8,true,(4413/15625)⟩,
   ⟨2,9,true,(320071/1000000)⟩,
   ⟨12,11,true,(4251/40000)⟩,
   ⟨14,12,true,(4251/40000)⟩,
   ⟨3,12,false,(144973/500000)⟩,
   ⟨8,2,true,(8847/20000)⟩,
   ⟨9,0,false,(874949/1000000)⟩,
   ⟨13,5,true,(4251/40000)⟩,
   ⟨6,8,false,(318551/500000)⟩,
   ⟨6,11,false,(486273/1000000)⟩,
   ⟨5,6,true,(60749/125000)⟩,
   ⟨7,7,false,(173199/250000)⟩,
   ⟨15,4,true,(21749/125000)⟩,
   ⟨11,9,false,(706459/1000000)⟩,
   ⟨4,4,false,(579061/1000000)⟩,
   ⟨10,5,false,(235217/500000)⟩,
   ⟨17,2,false,(874949/1000000)⟩,
   ⟨16,1,false,(874949/1000000)⟩,
   ⟨18,3,false,(84983/100000)⟩,
   ⟨21,7,true,(4009/15625)⟩,
   ⟨1,8,true,(56493/200000)⟩,
   ⟨2,9,true,(160089/500000)⟩,
   ⟨12,11,true,(106291/1000000)⟩,
   ⟨14,12,true,(106291/1000000)⟩,
   ⟨3,12,false,(144963/500000)⟩,
   ⟨8,2,true,(22127/50000)⟩,
   ⟨9,0,false,(874923/1000000)⟩,
   ⟨13,5,true,(106291/1000000)⟩,
   ⟨6,8,false,(63703/100000)⟩,
   ⟨6,11,false,(243059/500000)⟩,
   ⟨5,6,true,(60801/125000)⟩,
   ⟨7,7,false,(346237/500000)⟩,
   ⟨15,4,true,(174141/1000000)⟩,
   ⟨11,9,false,(706329/1000000)⟩,
   ⟨4,4,false,(578881/1000000)⟩,
   ⟨10,5,false,(117579/250000)⟩,
   ⟨17,2,false,(874923/1000000)⟩,
   ⟨16,1,false,(874923/1000000)⟩,
   ⟨18,3,false,(212451/250000)⟩,
   ⟨21,7,true,(256613/1000000)⟩,
   ⟨2,9,true,(320199/1000000)⟩,
   ⟨8,2,true,(27661/62500)⟩,
   ⟨6,8,false,(318509/500000)⟩,
   ⟨6,11,false,(121523/250000)⟩,
   ⟨5,6,true,(121627/250000)⟩,
   ⟨7,7,false,(692399/1000000)⟩,
   ⟨15,4,true,(174173/1000000)⟩,
   ⟨11,9,false,(11036/15625)⟩,
   ⟨4,4,false,(578843/1000000)⟩,
   ⟨10,5,false,(235147/500000)⟩,
   ⟨5,6,true,(486531/1000000)⟩,
   ⟨7,7,false,(173097/250000)⟩]

theorem midRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : midRootpppmmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmp) : boxRootpppmmmpmp.Holds x := by
  have hb := midRootpppmmmpmp_sound S hp
  have hf := factorsRootpppmmmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(437543/500000)),((104617/250000),(875793/1000000)),((441367/1000000),(875793/1000000)),((46647/125000),(850699/1000000)),((171657/1000000),(291719/500000)),((106189/1000000),(472791/1000000)),((60561/125000),(171459/200000)),((6407/25000),(694093/1000000)),((282249/1000000),(159369/250000)),((319473/1000000),(141809/200000)),((356243/500000),1),((106189/1000000),(487079/1000000)),((106189/1000000),(5801/20000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(874949/1000000)),((104617/250000),(874949/1000000)),((8847/20000),(874949/1000000)),((46647/125000),(84983/100000)),((21749/125000),(579061/1000000)),((4251/40000),(235217/500000)),((60749/125000),(171459/200000)),((4009/15625),(173199/250000)),((56493/200000),(318551/500000)),((160089/500000),(706459/1000000)),((356243/500000),1),((106291/1000000),(486273/1000000)),((106291/1000000),(144973/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmpmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((27661/62500),(874923/1000000)),((46647/125000),(212451/250000)),((174173/1000000),(578843/1000000)),((106291/1000000),(235147/500000)),((486531/1000000),(171459/200000)),((256613/1000000),(173097/250000)),((56493/200000),(318509/500000)),((320199/1000000),(11036/15625)),((356243/500000),1),((106291/1000000),(121523/250000)),((106291/1000000),(144963/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppmmmpmp.drop 64).take 28) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
