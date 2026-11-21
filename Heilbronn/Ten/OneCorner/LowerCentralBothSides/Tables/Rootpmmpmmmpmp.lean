module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpm

/-! Exact signed and affine deductions for rootpmmpmmmpmp. -/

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

def pathRootpmmpmmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true]

def inputRootpmmpmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(111729/250000)),((94327/200000),(52751/62500)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : inputRootpmmpmmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))) (boxRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmp : List SignStep := [
   .box (0,3,7) true (-19614156689/250000000000),
   .box (0,5,9) true (6049001/625000000),
   .box (0,6,9) true (10303149213/500000000000),
   .box (0,7,8) false (-30895687849/500000000000),
   .box (1,3,5) false (-25724575503/500000000000),
   .box (1,4,5) false (-141085943213/1000000000000),
   .box (2,4,7) true (1041799573/15625000000),
   .box (3,5,7) false (17587440529/250000000000),
   .box (3,5,9) false (-157366060749/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (130151377/10000000000),
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,4,7,9⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmpmp : List SFact := conclusions (initial ++ pathRootpmmpmmmpmp) traceRootpmmpmmmpmp

theorem signsRootpmmpmmmpmp_checked :
    replaySigns inputRootpmmpmmmpmp (initial ++ pathRootpmmpmmmpmp) traceRootpmmpmmmpmp = some tableRootpmmpmmmpmp := by decide +kernel

theorem signsRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : AllHold (SFact.Holds V) tableRootpmmpmmmpmp :=
  S.stage_signs hp (inputRootpmmpmmmpmp_sound S hp) signsRootpmmpmmmpmp_checked

def seedsRootpmmpmmmpmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,6) false,(4861052209/25000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 1,(310879/1000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨59,true,(98529/1000000)⟩ 4,(98529/1000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.ancestor ⟨128,true,(46917/500000)⟩ 5,(46917/500000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 6,(146883/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(11249/31250)⟩ 7,(11249/31250)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 8,(123477/1000000)),
   (.ancestor ⟨268,true,(99363/1000000)⟩ 9,(99363/1000000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨357,true,(75609/250000)⟩ 10,(75609/250000)),
   (.ancestor ⟨359,true,(83283/250000)⟩ 11,(83283/250000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 12,(119389/1000000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 13,(53883/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 14,(36783/250000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨589,true,(196447/1000000)⟩ 15,(196447/1000000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,6) true .box,(633779148057/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.ancestor ⟨135,false,(3861/5000)⟩ 16,(3861/5000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.ancestor ⟨157,false,(74379/250000)⟩ 17,(74379/250000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.cap (2,3,7) true .box,(141059471901/200000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨369,false,(109027/200000)⟩ 18,(109027/200000)),
   (.ancestor ⟨478,false,(16433/25000)⟩ 19,(16433/25000))]

def ancestorsRootpmmpmmmpmp : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨59,true,(98529/1000000)⟩,
   ⟨128,true,(46917/500000)⟩,
   ⟨146,true,(146883/500000)⟩,
   ⟨148,true,(11249/31250)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(99363/1000000)⟩,
   ⟨357,true,(75609/250000)⟩,
   ⟨359,true,(83283/250000)⟩,
   ⟨459,true,(119389/1000000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨569,true,(36783/250000)⟩,
   ⟨589,true,(196447/1000000)⟩,
   ⟨135,false,(3861/5000)⟩,
   ⟨157,false,(74379/250000)⟩,
   ⟨369,false,(109027/200000)⟩,
   ⟨478,false,(16433/25000)⟩]

theorem seedsRootpmmpmmmpmp_checked :
    (seedsRootpmmpmmmpmp.all (fun (b,v) => b.check inputRootpmmpmmmpmp tableRootpmmpmmmpmp ancestorsRootpmmpmmmpmp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue0 :
    recordAt recordsRootpmmpmmmpm 87 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue1 :
    recordAt recordsRootpmmpmmmpm 74 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue4 :
    recordAt recordsRootpmmpmmmpm 75 = (⟨59,true,(98529/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue5 :
    recordAt recordsRootpmmpmmmpm 107 = (⟨128,true,(46917/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue6 :
    recordAt recordsRootpmmpmmmpm 172 = (⟨146,true,(146883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue7 :
    recordAt recordsRootpmmpmmmpm 175 = (⟨148,true,(11249/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue8 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue9 :
    recordAt recordsRootpmmpmmmpm 101 = (⟨268,true,(99363/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue10 :
    recordAt recordsRootpmmpmmmpm 165 = (⟨357,true,(75609/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue11 :
    recordAt recordsRootpmmpmmmpm 106 = (⟨359,true,(83283/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue12 :
    recordAt recordsGlobalFinal 139 = (⟨459,true,(119389/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue13 :
    recordAt recordsRootpmmpmmmpm 171 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue14 :
    recordAt recordsRootpmmpmmmpm 85 = (⟨569,true,(36783/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue15 :
    recordAt recordsRootpmmpmmmpm 89 = (⟨589,true,(196447/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue16 :
    recordAt recordsRootpmmpmmmpm 143 = (⟨135,false,(3861/5000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue17 :
    recordAt recordsRootpmmpmmmpm 67 = (⟨157,false,(74379/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue18 :
    recordAt recordsRootpmmpmmmpm 102 = (⟨369,false,(109027/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpValue19 :
    recordAt recordsRootpmmpmmmpm 73 = (⟨478,false,(16433/25000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : RecordsHold A ancestorsRootpmmpmmmpmp := by
  intro i hi
  have h : i < 20 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue0 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 87)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue1 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 74)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 123)
  · change (⟨59,true,(98529/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue4 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 75)
  · change (⟨128,true,(46917/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue5 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 107)
  · change (⟨146,true,(146883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue6 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 172)
  · change (⟨148,true,(11249/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue7 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 175)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(99363/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue9 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 101)
  · change (⟨357,true,(75609/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue10 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 165)
  · change (⟨359,true,(83283/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue11 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 106)
  · change (⟨459,true,(119389/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 139)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue13 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 171)
  · change (⟨569,true,(36783/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue14 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 85)
  · change (⟨589,true,(196447/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue15 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 89)
  · change (⟨135,false,(3861/5000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue16 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 143)
  · change (⟨157,false,(74379/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue17 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 67)
  · change (⟨369,false,(109027/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue18 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 102)
  · change (⟨478,false,(16433/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpValue19 ▸ (S.area_record (recordsRootpmmpmmmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpm) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp)) 73)

def stepsRootpmmpmmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [32,1,26,6,19,12,52],⟨126,true,(42527/250000)⟩⟩,
   ⟨.support (.pentagon (0,6,3,8,2) false) [9,50],⟨68,true,(82227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,9,false⟩) [47,20,12,3,5,52],⟨69,false,(23133/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [47,20,12,3,48,56],⟨169,false,(109569/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [49,29,14,8,4,17,25],⟨157,true,(94343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [57,41,25,22,0,7,9],⟨27,true,(76611/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,0,3,true⟩) [59,44,27,68,47,11,52],⟨37,false,(73661/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [59,44,27,68,64,29,32],⟨267,true,(107831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,5,false⟩) [67,46,27,25,2,14,15],⟨57,true,(99759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,false⟩) [67,46,27,25,64,19],⟨127,true,(47649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,4,false⟩) [67,46,27,25,57,24],⟨147,false,(324353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [67,46,27,25,16,29,30],⟨257,true,(99467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,9,true⟩) [67,46,27,25,54,32],⟨279,false,(14303/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,3,9,true⟩) [67,46,27,25,56,62],⟨379,false,(420321/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [61,39,32,28,75,36,44],⟨567,true,(58219/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [33,73,27],⟨129,true,(140649/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [27,68,44],⟨159,true,(280343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [35,38,78],⟨357,true,(151219/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [79,25,64,27,67],⟨127,true,(47893/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [32,1,26,6,79,12,52],⟨126,true,(170333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,38,6,25,1,71,53],⟨67,true,(130467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [33,82,27],⟨129,true,(140893/500000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [80,67],⟨156,true,(160237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [49,29,14,8,4,82,25],⟨157,true,(2961/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [70,38,84,12,13,34,42],⟨469,true,(52211/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [55,35,86,20,55],⟨136,false,(518963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,false⟩) [67,46,27,25,83,85],⟨127,true,(95937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [33,90,27],⟨129,true,(281937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [27,87,44],⟨159,true,(17547/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [91,25,83,27,67],⟨127,true,(95969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [32,1,26,6,91,12,52],⟨126,true,(34079/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [33,93,27],⟨129,true,(281969/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [92,67],⟨156,true,(160471/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,89],⟨139,true,(17183/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [49,29,14,8,4,93,25],⟨157,true,(94779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [51,30,15,8,47,53,97],⟨135,false,(77219/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [99,35,96,20,99],⟨136,false,(518719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [59,44,27,98,94,29,32],⟨267,true,(53943/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,false⟩) [67,46,27,25,94,95],⟨127,true,(95989/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [60,38,101,28,0,1,4],⟨16,true,(3897/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [33,102,27],⟨129,true,(281989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [27,98,44],⟨159,true,(280779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [104,25,94,27,67],⟨127,true,(95993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [32,1,26,6,104,12,52],⟨126,true,(213/1250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [33,106,27],⟨129,true,(281993/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [105,67],⟨156,true,(160487/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,100],⟨139,true,(137531/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [49,29,14,8,4,106,25],⟨157,true,(94783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [51,30,15,8,47,53,110],⟨135,false,(772183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [112,35,109,20,112],⟨136,false,(64837/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [59,44,27,111,107,29,32],⟨267,true,(107887/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,false⟩) [67,46,27,25,107,108],⟨127,true,(19199/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [33,115,27],⟨129,true,(56399/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [27,111,44],⟨159,true,(280783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [28,114,38],⟨237,true,(293887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [32,1,26,6,116,12,52],⟨126,true,(170401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,38,6,25,1,114,53],⟨67,true,(130501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [38,12,120],⟨37,true,(316501/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [117,67],⟨156,true,(160489/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,113],⟨139,true,(137537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [51,30,15,8,47,53,123],⟨135,false,(386091/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [124,35,122,20,124],⟨136,false,(518693/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,2,false⟩) [67,46,27,25,119,116],⟨127,true,(23999/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [33,126,27],⟨129,true,(70499/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [35,20,122],⟨135,true,(346489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 4 5 7 9)) [44,21,42,122,40,25,67],⟨457,true,(30431/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [26,125],⟨139,true,(68769/500000)⟩⟩]

def recordsRootpmmpmmmpmp : Array Endpoint := recordsThrough seedsRootpmmpmmmpmp stepsRootpmmpmmmpmp 67

theorem recordsRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : RecordsHold A recordsRootpmmpmmmpmp := by
  have hsigns := signsRootpmmpmmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmp_sound S hp) (ancestorsRootpmmpmmmpmp_sound S hp) seedsRootpmmpmmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmp stepsRootpmmpmmmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmp stepsRootpmmpmmmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmp stepsRootpmmpmmmpmp 67) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmmpmp.drop 48).take 19) (by decide +kernel)
  exact h2

def factorsRootpmmpmmmpmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,67,46,27,25,0,9,10⟩,[((-11109501/250000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((109569/250000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (1,4,7) false 22,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (5,7,9) false 44,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩]

def polynomialsRootpmmpmmmpmp : List Polynomial := factorsRootpmmpmmmpmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : ∀ p ∈ polynomialsRootpmmpmmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmp_sound S hp) (signsRootpmmpmmmpmp_sound S hp) (recordsRootpmmpmmmpmp_sound S hp)
  decide +kernel

def midRootpmmpmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(111729/250000)),((94327/200000),(52751/62500)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpmp : List Cut := [
   ⟨0,9,true,(236009/500000)⟩,
   ⟨2,8,false,(223423/500000)⟩,
   ⟨1,9,false,(843927/1000000)⟩]

theorem midRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : midRootpmmpmmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmp) : boxRootpmmpmmmpmp.Holds x := by
  have hb := midRootpmmpmmmpmp_sound S hp
  have hf := factorsRootpmmpmmmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpmp.drop 0).take 3) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
