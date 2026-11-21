module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpm

/-! Exact signed and affine deductions for rootpppmmmpmm. -/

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

def pathRootpppmmmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) false]

def inputRootpppmmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((84271/500000),(117421/200000)),((105749/1000000),(238437/500000)),((121013/250000),(171459/200000)),((37733/200000),(698769/1000000)),((261773/1000000),(31977/50000)),((317247/1000000),(143203/200000)),((356243/500000),1),((105749/1000000),(501827/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : inputRootpppmmmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmm) (by decide +kernel) hp))) (boxRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmm : List SignStep := [
   .box (0,5,9) true (-1126376781/500000000000),
   .box (0,6,9) true (-201427135347/1000000000000),
   .box (0,7,9) true (-10662166567/1000000000000),
   .box (1,3,5) false (144448627/50000000000),
   .box (1,4,5) false (-49336180439/500000000000),
   .box (2,3,5) true (17372698203/200000000000),
   .box (3,5,9) false (-25680076899/200000000000),
   .box (4,5,8) true (13804339119/1000000000000),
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
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,1,2,3,6⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,1,2,3,9⟩ (Bracket.fact (7,3,9) true)]

def tableRootpppmmmpmm : List SFact := conclusions (initial ++ pathRootpppmmmpmm) traceRootpppmmmpmm

theorem signsRootpppmmmpmm_checked :
    replaySigns inputRootpppmmmpmm (initial ++ pathRootpppmmmpmm) traceRootpppmmmpmm = some tableRootpppmmmpmm := by decide +kernel

theorem signsRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : AllHold (SFact.Holds V) tableRootpppmmmpmm :=
  S.stage_signs hp (inputRootpppmmmpmm_sound S hp) signsRootpppmmmpmm_checked

def seedsRootpppmmmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(74891/500000)⟩ 0,(74891/500000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(299051/1000000)⟩ 2,(299051/1000000)),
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
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(133027/1000000)⟩ 10,(133027/1000000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.ancestor ⟨347,true,(28199/250000)⟩ 11,(28199/250000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(164609/1000000)⟩ 12,(164609/1000000)),
   (.ancestor ⟨379,true,(216883/1000000)⟩ 13,(216883/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨479,true,(27779/250000)⟩ 14,(27779/250000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.ancestor ⟨579,true,(50717/500000)⟩ 15,(50717/500000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.ancestor ⟨26,false,(608419/1000000)⟩ 16,(608419/1000000)),
   (.ancestor ⟨27,false,(623601/1000000)⟩ 17,(623601/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨126,false,(603873/1000000)⟩ 18,(603873/1000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 19,(153/500)),
   (.cap (1,3,5) false .box,(387005415729/500000000000)),
   (.cap (1,4,5) false .box,(4695560869/6250000000)),
   (.ancestor ⟨235,false,(624473/1000000)⟩ 20,(624473/1000000)),
   (.ancestor ⟨237,false,(546801/1000000)⟩ 21,(546801/1000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨269,false,(583131/1000000)⟩ 22,(583131/1000000)),
   (.cap (3,5,9) false .box,(396082372139/500000000000)),
   (.cap (3,7,8) true .box,(57139508027/100000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000))]

def ancestorsRootpppmmmpmm : Array Endpoint := #[
   ⟨26,true,(74891/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨126,true,(299051/1000000)⟩,
   ⟨136,true,(159377/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(39361/125000)⟩,
   ⟨157,true,(16111/125000)⟩,
   ⟨235,true,(157339/500000)⟩,
   ⟨256,true,(64339/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨345,true,(133027/1000000)⟩,
   ⟨347,true,(28199/250000)⟩,
   ⟨369,true,(164609/1000000)⟩,
   ⟨379,true,(216883/1000000)⟩,
   ⟨479,true,(27779/250000)⟩,
   ⟨579,true,(50717/500000)⟩,
   ⟨26,false,(608419/1000000)⟩,
   ⟨27,false,(623601/1000000)⟩,
   ⟨126,false,(603873/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨235,false,(624473/1000000)⟩,
   ⟨237,false,(546801/1000000)⟩,
   ⟨269,false,(583131/1000000)⟩]

theorem seedsRootpppmmmpmm_checked :
    (seedsRootpppmmmpmm.all (fun (b,v) => b.check inputRootpppmmmpmm tableRootpppmmmpmm ancestorsRootpppmmmpmm v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmmValue0 :
    recordAt recordsRootpppmmmpm 283 = (⟨26,true,(74891/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue2 :
    recordAt recordsRootpppmmmpm 76 = (⟨126,true,(299051/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue3 :
    recordAt recordsRootpppmmmpm 288 = (⟨136,true,(159377/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue5 :
    recordAt recordsRootpppmmmpm 262 = (⟨156,true,(39361/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue6 :
    recordAt recordsRootpppmmmpm 259 = (⟨157,true,(16111/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue7 :
    recordAt recordsRootpppmmmpm 263 = (⟨235,true,(157339/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue8 :
    recordAt recordsRootpppmmmpm 260 = (⟨256,true,(64339/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue9 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue10 :
    recordAt recordsRootpppmmmpm 82 = (⟨345,true,(133027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue11 :
    recordAt recordsRootpppmmmpm 85 = (⟨347,true,(28199/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue12 :
    recordAt recordsRootpppmmmpm 280 = (⟨369,true,(164609/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue13 :
    recordAt recordsRootpppmmmpm 286 = (⟨379,true,(216883/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue14 :
    recordAt recordsRootpppmmmpm 273 = (⟨479,true,(27779/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue15 :
    recordAt recordsRootpppmmmpm 246 = (⟨579,true,(50717/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue16 :
    recordAt recordsRootpppmmmpm 294 = (⟨26,false,(608419/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue17 :
    recordAt recordsRootpppmmmpm 285 = (⟨27,false,(623601/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue18 :
    recordAt recordsRootpppmmmpm 287 = (⟨126,false,(603873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue19 :
    recordAt recordsRootpppmmmpm 81 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue20 :
    recordAt recordsRootpppmmmpm 293 = (⟨235,false,(624473/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue21 :
    recordAt recordsRootpppmmmpm 289 = (⟨237,false,(546801/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmValue22 :
    recordAt recordsRootpppmmmpm 296 = (⟨269,false,(583131/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmm) : RecordsHold A ancestorsRootpppmmmpmm := by
  intro i hi
  have h : i < 23 := hi
  interval_cases i
  · change (⟨26,true,(74891/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue0 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 283)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 141)
  · change (⟨126,true,(299051/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue2 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 76)
  · change (⟨136,true,(159377/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue3 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 288)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(39361/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue5 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 262)
  · change (⟨157,true,(16111/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue6 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 259)
  · change (⟨235,true,(157339/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue7 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 263)
  · change (⟨256,true,(64339/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue8 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 260)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 132)
  · change (⟨345,true,(133027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue10 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 82)
  · change (⟨347,true,(28199/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue11 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 85)
  · change (⟨369,true,(164609/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue12 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 280)
  · change (⟨379,true,(216883/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue13 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 286)
  · change (⟨479,true,(27779/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue14 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 273)
  · change (⟨579,true,(50717/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue15 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 246)
  · change (⟨26,false,(608419/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue16 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 294)
  · change (⟨27,false,(623601/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue17 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 285)
  · change (⟨126,false,(603873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue18 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 287)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue19 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 81)
  · change (⟨235,false,(624473/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue20 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 293)
  · change (⟨237,false,(546801/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue21 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 289)
  · change (⟨269,false,(583131/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmValue22 ▸ (S.area_record (recordsRootpppmmmpm_sound S (scope_sound (earlier := pathRootpppmmmpm) (later := pathRootpppmmmpmm) (by decide +kernel) hp)) 296)

def stepsRootpppmmmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [42,18,21],⟨145,true,(39361/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [43,42,45],⟨459,true,(6111/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [27,3,17,8,53],⟨129,true,(57447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,26,53],⟨127,true,(113851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [16,32,38,69,22,27,63],⟨137,true,(154423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [33,32,42,27,35,31,62],⟨357,true,(58703/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [14,72,22,24,70,37,57],⟨267,true,(1937/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [24,43,31,35,27,42,64],⟨247,true,(35799/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,73,69,38,54],⟨679,true,(98741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [73,70,22],⟨126,true,(303701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,73,38],⟨237,true,(5657/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [74,32,43],⟨249,true,(21707/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [41,72,45],⟨359,true,(435723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [51,29,9,5,3,69,23],⟨159,true,(19253/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,25,16,76,19,78,36],⟨469,true,(139071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [55,73,22,70,47,50],⟨27,false,(311691/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [55,73,22,70,48,6],⟨67,false,(236399/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [55,73,22,70,17,27,40],⟨379,true,(108471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [55,73,22,70,19,78,81],⟨479,true,(140851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [58,42,21,18,16,34,37],⟨367,true,(3163/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [59,37,28,25,12,15,67],⟨146,true,(46927/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [59,37,28,25,69,17,80],⟨169,true,(103971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [59,37,28,25,27,79],⟨369,true,(42061/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [59,37,28,25,74,35,42],⟨467,true,(52277/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [59,37,28,25,78,36,68],⟨469,true,(162527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [60,86,73,25,49,82],⟨26,false,(302457/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,84,32,77,0,1,3],⟨17,true,(93673/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,84,32,77,61],⟨237,false,(273371/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [63,75,32,73,13,20,80],⟨157,true,(128929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [65,46,39,86,24,29,30],⟨256,true,(3227/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,45,85,42,34,37,89],⟨367,true,(103113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,93,10],⟨16,true,(186673/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [72,71,95],⟨135,true,(200379/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [95,22,44],⟨156,true,(314929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,96,37],⟨235,true,(7877/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,73,97],⟨237,true,(292963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [74,32,85],⟨249,true,(377047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [84,72,45],⟨359,true,(217891/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [85,42,45],⟨459,true,(67057/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,99,37,11,59],⟨136,true,(163037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,104,59],⟨369,true,(168253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [7,88,32,98,8,22,55],⟨79,true,(32653/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,102,53],⟨127,true,(115213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [106,32,97,69,22,27,63],⟨137,true,(156999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [87,32,90,69,22,103,63],⟨147,true,(110669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [76,72,22,101,109,37,57],⟨267,true,(12221/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [101,85,31,35,27,42,64],⟨247,true,(3877/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,112,69,97,54],⟨679,true,(100187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [113,109,111],⟨124,true,(190481/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [112,109,22],⟨126,true,(305981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,111,95],⟨145,true,(166299/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,112,97],⟨237,true,(293881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [113,32,85],⟨249,true,(388931/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,83],⟨26,true,(30011/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,13,5,2,108,23,32],⟨579,true,(50723/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [82,29,9,5,3,69,23],⟨159,true,(48133/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [82,29,9,5,49,94],⟨235,false,(156103/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [55,112,22,109,47,92],⟨27,false,(31117/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [55,112,22,109,48,120],⟨67,false,(94211/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [55,112,22,109,17,27,107],⟨379,true,(217737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [55,112,22,109,19,119,91],⟨479,true,(949/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [123,37,96,25,54,13],⟨126,false,(301923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [123,37,96,25,115,15,117],⟨146,true,(1907/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [123,37,96,25,69,17,122],⟨169,true,(25997/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [123,37,96,25,61,31],⟨269,false,(9111/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [123,37,96,25,27,104],⟨369,true,(168269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [123,37,96,25,113,35,42],⟨467,true,(53169/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [123,37,96,25,119,36,105],⟨469,true,(173161/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [94,97,112,25,49,124],⟨26,false,(120407/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,126,32,118,0,1,3],⟨17,true,(187519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,126,32,118,61],⟨237,false,(545947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [131,114,32,112,13,100,122],⟨157,true,(128943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [65,46,39,97,101,29,30],⟨256,true,(25829/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,121,127,42,34,37,132],⟨367,true,(25779/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,136,10],⟨16,true,(373519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [72,110,138],⟨135,true,(100837/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [138,22,44],⟨156,true,(314943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,139,37],⟨235,true,(63029/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,112,140],⟨237,true,(73471/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [113,32,127],⟨249,true,(4999/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [126,72,121],⟨359,true,(436589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [127,42,121],⟨459,true,(173143/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,142,37,11,123],⟨136,true,(163439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,147,123],⟨369,true,(16839/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [7,130,32,141,8,22,128],⟨79,true,(81653/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,145,53],⟨127,true,(57651/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [149,32,140,69,22,27,131],⟨137,true,(157071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [129,32,133,69,22,146,131],⟨147,true,(115151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [116,72,22,144,152,37,57],⟨267,true,(24533/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [144,127,31,35,27,42,64],⟨247,true,(159463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,155,69,140,54],⟨679,true,(100237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [156,152,154],⟨124,true,(97479/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [155,152,22],⟨126,true,(153217/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,154,138],⟨145,true,(168547/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,155,140],⟨237,true,(36781/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [156,32,127],⟨249,true,(404303/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,125],⟨26,true,(15053/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,13,5,2,151,23,32],⟨579,true,(2029/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [124,29,9,5,3,69,23],⟨159,true,(96271/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [124,29,9,5,49,137],⟨235,false,(624043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [128,155,22,152,47,135],⟨27,false,(621759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [128,155,22,152,48,163],⟨67,false,(235429/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [128,155,22,152,17,27,150],⟨379,true,(8711/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [128,155,22,152,19,162,134],⟨479,true,(156251/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [166,37,139,25,54,13],⟨126,false,(603683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [166,37,139,25,158,15,160],⟨146,true,(96373/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [166,37,139,25,69,17,165],⟨169,true,(51999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [166,37,139,25,61,31],⟨269,false,(582943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [166,37,139,25,27,147],⟨369,true,(168489/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [166,37,139,25,156,35,42],⟨467,true,(107001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [166,37,139,25,162,36,148],⟨469,true,(177139/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [137,140,155,25,49,167],⟨26,false,(601681/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,169,32,161,0,1,3],⟨17,true,(187527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,169,32,161,61],⟨237,false,(545909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [174,157,32,155,13,143,165],⟨157,true,(64479/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [65,46,39,140,144,29,30],⟨256,true,(32289/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,164,170,42,34,37,175],⟨367,true,(51573/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,179,10],⟨16,true,(373527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [72,153,181],⟨135,true,(80687/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [181,22,44],⟨156,true,(157479/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,182,37],⟨235,true,(78789/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,155,183],⟨237,true,(147139/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [156,32,170],⟨249,true,(204357/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [169,72,164],⟨359,true,(436631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [170,42,164],⟨459,true,(350701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,185,37,11,166],⟨136,true,(40887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,190,166],⟨369,true,(33699/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [7,173,32,184,8,22,171],⟨79,true,(40839/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,188,53],⟨127,true,(115341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [192,32,183,69,22,27,174],⟨137,true,(78569/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [172,32,176,69,22,189,174],⟨147,true,(117043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [159,72,22,187,195,37,57],⟨267,true,(98207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [187,170,31,35,27,42,64],⟨247,true,(8061/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,198,69,183,54],⟨679,true,(100251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [199,195,197],⟨124,true,(98401/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [198,195,22],⟨126,true,(76637/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,197,181],⟨145,true,(339001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,198,183],⟨237,true,(294353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [199,32,170],⟨249,true,(410471/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,168],⟨26,true,(18823/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,13,5,2,194,23,32],⟨579,true,(6341/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [167,29,9,5,3,69,23],⟨159,true,(48137/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [167,29,9,5,49,180],⟨235,false,(311949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [171,198,22,195,47,178],⟨27,false,(621639/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [171,198,22,195,48,206],⟨67,false,(18829/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [171,198,22,195,17,27,193],⟨379,true,(8713/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [171,198,22,195,19,205,177],⟨479,true,(157983/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [209,37,182,25,54,13],⟨126,false,(301809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [209,37,182,25,201,15,203],⟨146,true,(193597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [209,37,182,25,69,17,208],⟨169,true,(52001/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [209,37,182,25,61,31],⟨269,false,(582879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [209,37,182,25,27,190],⟨369,true,(33707/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [209,37,182,25,199,35,42],⟨467,true,(107267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [209,37,182,25,205,36,191],⟨469,true,(11171/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [180,183,198,25,49,210],⟨26,false,(300803/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,212,32,204,0,1,3],⟨17,true,(93769/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,212,32,204,61],⟨237,false,(545859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [217,200,32,198,13,186,208],⟨157,true,(25793/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [65,46,39,183,187,29,30],⟨256,true,(64579/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,207,213,42,34,37,218],⟨367,true,(6447/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,222,10],⟨16,true,(186769/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [72,196,224],⟨135,true,(403509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [224,22,44],⟨156,true,(62993/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [25,225,37],⟨235,true,(157579/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,198,226],⟨237,true,(294359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [199,32,213],⟨249,true,(412203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [212,72,207],⟨359,true,(436687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [213,42,207],⟨459,true,(352439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [25,228,37,11,209],⟨136,true,(163597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,233,209],⟨369,true,(168543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [7,216,32,227,8,22,214],⟨79,true,(163377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,231,53],⟨127,true,(115349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [235,32,226,69,22,27,217],⟨137,true,(39291/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [215,32,219,69,22,232,217],⟨147,true,(117801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [202,72,22,230,238,37,57],⟨267,true,(3929/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,213,31,35,27,42,64],⟨247,true,(161909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,241,69,226,54],⟨679,true,(20051/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [242,238,240],⟨124,true,(395059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [241,238,22],⟨126,true,(153287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [72,239,224],⟨135,true,(80707/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,240,224],⟨145,true,(169883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,241,226],⟨237,true,(294377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [242,32,213],⟨249,true,(103223/250000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,211],⟨26,true,(7531/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,13,5,2,237,23,32],⟨579,true,(101459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [210,29,9,5,3,69,23],⟨159,true,(3851/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [210,29,9,5,49,223],⟨235,false,(311931/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [214,241,22,238,47,221],⟨27,false,(310803/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [214,241,22,238,48,250],⟨67,false,(235339/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [214,241,22,238,17,27,236],⟨379,true,(43569/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [214,241,22,238,19,249,220],⟨479,true,(158669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [253,37,225,25,54,13],⟨126,false,(301801/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [253,37,225,25,11,246],⟨136,true,(163611/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [253,37,225,25,244,15,247],⟨146,true,(48483/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [253,37,225,25,69,17,252],⟨169,true,(26001/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [253,37,225,25,61,31],⟨269,false,(582863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [253,37,225,25,27,233],⟨369,true,(168553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [253,37,225,25,242,35,42],⟨467,true,(10737/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [253,37,225,25,249,36,234],⟨469,true,(179361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [223,226,241,25,49,254],⟨26,false,(601577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,256,32,248,0,1,3],⟨17,true,(93771/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,256,32,248,61],⟨237,false,(545839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [262,243,32,241,13,229,252],⟨157,true,(16121/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,251,257,42,34,37,263],⟨367,true,(20631/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,267,10],⟨16,true,(186771/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [269,22,44],⟨156,true,(39371/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,241,270],⟨237,true,(14719/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [242,32,257],⟨249,true,(206789/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [256,72,251],⟨359,true,(43671/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [257,42,251],⟨459,true,(44141/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,275,253],⟨369,true,(42139/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [7,261,32,271,8,22,258],⟨79,true,(163383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,32,17,7,3,273,53],⟨127,true,(115351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [259,32,270,69,22,27,262],⟨137,true,(157171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [260,32,264,69,22,274,262],⟨147,true,(118097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [245,72,22,230,279,37,57],⟨267,true,(98229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,257,31,35,27,42,64],⟨247,true,(81091/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [27,22,17,282,69,270,54],⟨679,true,(3133/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [283,279,281],⟨124,true,(39563/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [282,279,22],⟨126,true,(15329/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [72,280,269],⟨135,true,(80709/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,281,269],⟨145,true,(68013/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,282,270],⟨237,true,(18399/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [283,32,257],⟨249,true,(413851/1000000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,255],⟨26,true,(150633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,13,5,2,278,23,32],⟨579,true,(5073/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [254,29,9,5,49,268],⟨235,false,(623851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [258,282,22,279,47,266],⟨27,false,(155399/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [258,282,22,279,48,291],⟨67,false,(235333/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [258,282,22,279,17,27,277],⟨379,true,(4357/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [258,282,22,279,19,290,265],⟨479,true,(158939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [293,37,225,25,54,13],⟨126,false,(301799/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [293,37,225,25,11,287],⟨136,true,(32723/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [293,37,225,25,285,15,288],⟨146,true,(194063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [293,37,225,25,61,31],⟨269,false,(291429/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [293,37,225,25,283,35,42],⟨467,true,(107411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [293,37,225,25,290,36,276],⟨469,true,(22451/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [268,270,282,25,49,294],⟨26,false,(150391/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,296,32,289,61],⟨237,false,(272917/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [283,32,297],⟨249,true,(414121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [296,72,292],⟨359,true,(109179/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [297,42,292],⟨459,true,(353399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [27,37,25,307,293],⟨369,true,(2107/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [299,32,270,69,22,27,301],⟨137,true,(157173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [300,32,302,69,22,306,301],⟨147,true,(59107/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 1 2 6 7)) [286,72,22,230,279,37,57],⟨267,true,(9823/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,297,31,35,27,42,64],⟨247,true,(16229/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [313,279,311],⟨124,true,(79171/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [312,279,22],⟨126,true,(306581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [72,310,269],⟨135,true,(403547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,311,269],⟨145,true,(170091/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [25,312,270],⟨237,true,(58877/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [313,32,297],⟨249,true,(414229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [32,312,284],⟨269,true,(145743/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,295],⟨26,true,(37659/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [294,29,9,5,49,305],⟨235,false,(623847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [54,25,299,315,3,52,53],⟨69,false,(414701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [298,312,22,279,47,304],⟨27,false,(621593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [298,312,22,279,48,321],⟨67,false,(58833/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [298,312,22,279,17,27,309],⟨379,true,(54463/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [298,312,22,279,19,319,303],⟨479,true,(39761/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [322,37,225,25,54,13],⟨126,false,(150899/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [322,37,225,25,11,316],⟨136,true,(5113/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [322,37,225,25,314,15,317],⟨146,true,(38823/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [322,37,225,25,61,31],⟨269,false,(582857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [322,37,225,25,27,307],⟨369,true,(168561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [322,37,225,25,313,35,42],⟨467,true,(107427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [322,37,225,25,319,36,308],⟨469,true,(89853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [305,270,312,25,49,324],⟨26,false,(300781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [61,326,32,318,0,1,3],⟨17,true,(23443/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [61,326,32,318,61],⟨237,false,(68229/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [66,292,327,42,34,37,332],⟨367,true,(25789/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [22,336,10],⟨16,true,(46693/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [25,312,338],⟨237,true,(147193/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [313,32,327],⟨249,true,(207167/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [338,39,46],⟨378,true,(72289/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [327,42,292],⟨459,true,(11047/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [329,32,338,69,22,27,331],⟨137,true,(78587/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [330,32,333,69,22,341,331],⟨147,true,(118259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,327,31,35,27,42,64],⟨247,true,(40583/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [346,279,345],⟨124,true,(197971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [72,344,269],⟨135,true,(100887/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,345,269],⟨145,true,(340227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [346,32,327],⟨249,true,(51797/125000)⟩⟩,
   ⟨.support (.pentagon (0,2,8,6,7) true) [7,325],⟨26,true,(150637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,3,true⟩) [324,29,9,5,49,337],⟨235,false,(311923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [328,312,22,279,47,335],⟨27,false,(77699/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,6,true⟩) [328,312,22,279,48,351],⟨67,false,(470663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [328,312,22,279,19,350,334],⟨479,true,(79543/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,2,true⟩) [352,37,225,25,54,13],⟨126,false,(120719/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,3,true⟩) [352,37,225,25,11,348],⟨136,true,(163617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [352,37,225,25,347,15,349],⟨146,true,(38827/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [352,37,225,25,61,31],⟨269,false,(72857/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [352,37,225,25,346,35,42],⟨467,true,(53717/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [352,37,225,25,350,36,343],⟨469,true,(179743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,2,true⟩) [337,338,312,25,49,353],⟨26,false,(15039/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [346,32,355],⟨249,true,(207209/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [355,42,292],⟨459,true,(176773/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [358,32,360,69,22,363,359],⟨147,true,(118277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,355,31,35,27,42,64],⟨247,true,(40587/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [366,279,365],⟨124,true,(49497/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,365,269],⟨145,true,(68049/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [366,32,355],⟨249,true,(207217/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [356,312,22,279,47,362],⟨27,false,(621591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [356,312,22,279,19,369,361],⟨479,true,(79551/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [352,37,225,25,367,15,368],⟨146,true,(97071/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [352,37,225,25,366,35,42],⟨467,true,(26859/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [352,37,225,25,369,36,364],⟨469,true,(89879/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [366,32,371],⟨249,true,(8289/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [371,42,292],⟨459,true,(176781/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [372,32,373,69,22,375,359],⟨147,true,(29571/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,371,31,35,27,42,64],⟨247,true,(32471/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [378,279,377],⟨124,true,(39599/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,377,269],⟨145,true,(85063/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [378,32,371],⟨249,true,(414457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [356,312,22,279,19,381,374],⟨479,true,(159109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [352,37,225,25,379,15,380],⟨146,true,(97073/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [352,37,225,25,378,35,42],⟨467,true,(107437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [352,37,225,25,381,36,376],⟨469,true,(44941/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [378,32,382],⟨249,true,(6476/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [382,42,292],⟨459,true,(353569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [383,32,384,69,22,386,359],⟨147,true,(118287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,382,31,35,27,42,64],⟨247,true,(162357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [389,279,388],⟨124,true,(79199/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,388,269],⟨145,true,(68051/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [389,32,382],⟨249,true,(207233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [356,312,22,279,19,392,385],⟨479,true,(159111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [352,37,225,25,390,15,391],⟨146,true,(194147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [352,37,225,25,392,36,387],⟨469,true,(179767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,393,31,35,27,42,64],⟨247,true,(81179/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [396,32,393],⟨249,true,(414469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [356,312,22,279,19,397,395],⟨479,true,(19889/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [352,37,225,25,396,35,42],⟨467,true,(53719/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [398,42,292],⟨459,true,(88393/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,398,31,35,27,42,64],⟨247,true,(162359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [401,32,398],⟨249,true,(414471/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [352,37,225,25,402,36,400],⟨469,true,(22471/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [394,32,399,69,22,402,359],⟨147,true,(118289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [401,279,404],⟨124,true,(395999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [42,404,269],⟨145,true,(340257/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [356,312,22,279,19,402,403],⟨479,true,(159113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [352,37,225,25,405,15,406],⟨146,true,(48537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [401,32,407],⟨249,true,(51809/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [407,42,292],⟨459,true,(353573/1000000)⟩⟩]

def recordsRootpppmmmpmm : Array Endpoint := recordsThrough seedsRootpppmmmpmm stepsRootpppmmmpmm 344

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
