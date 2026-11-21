module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmpm

/-! Exact signed and affine deductions for rootpmmpmmmpmpmp. -/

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

def pathRootpmmpmmmpmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) false,Bracket.fact (0,4,7) true]

def inputRootpmmpmmmpmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : inputRootpmmpmmmpmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))) (boxRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpmp : List SignStep := [
   .box (0,3,7) true (-39450604943/500000000000),
   .box (0,5,9) true (6049001/625000000),
   .box (0,6,9) true (10303149213/500000000000),
   .box (0,7,8) false (-15526803019/250000000000),
   .box (1,3,5) false (-25724575503/500000000000),
   .box (1,4,5) false (-141085943213/1000000000000),
   .box (2,4,7) true (16650285421/250000000000),
   .box (3,5,7) false (14004441247/200000000000),
   .box (3,5,9) false (-157366060749/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (646117077/50000000000),
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (6,7,4) false⟩,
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
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmpmpmp : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpmp) traceRootpmmpmmmpmpmp

theorem signsRootpmmpmmmpmpmp_checked :
    replaySigns inputRootpmmpmmmpmpmp (initial ++ pathRootpmmpmmmpmpmp) traceRootpmmpmmmpmpmp = some tableRootpmmpmmmpmpmp := by decide +kernel

theorem signsRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpmp :=
  S.stage_signs hp (inputRootpmmpmmmpmpmp_sound S hp) signsRootpmmpmmmpmpmp_checked

def seedsRootpmmpmmmpmpmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 1,(310879/1000000)),
   (.ancestor ⟨37,true,(316501/1000000)⟩ 2,(316501/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.ancestor ⟨68,true,(82227/500000)⟩ 3,(82227/500000)),
   (.ancestor ⟨126,true,(170401/1000000)⟩ 4,(170401/1000000)),
   (.ancestor ⟨128,true,(46917/500000)⟩ 5,(46917/500000)),
   (.ancestor ⟨135,true,(346489/1000000)⟩ 6,(346489/1000000)),
   (.ancestor ⟨139,true,(68769/500000)⟩ 7,(68769/500000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 8,(146883/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(11249/31250)⟩ 9,(11249/31250)),
   (.ancestor ⟨156,true,(160489/1000000)⟩ 10,(160489/1000000)),
   (.ancestor ⟨159,true,(280783/1000000)⟩ 11,(280783/1000000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.ancestor ⟨267,true,(107887/1000000)⟩ 12,(107887/1000000)),
   (.ancestor ⟨268,true,(99363/1000000)⟩ 13,(99363/1000000)),
   (.ancestor ⟨357,true,(151219/500000)⟩ 14,(151219/500000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 15,(53883/500000)),
   (.ancestor ⟨469,true,(52211/500000)⟩ 16,(52211/500000)),
   (.ancestor ⟨567,true,(58219/500000)⟩ 17,(58219/500000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 18,(36783/250000)),
   (.ancestor ⟨589,true,(196447/1000000)⟩ 19,(196447/1000000)),
   (.ancestor ⟨69,false,(23133/31250)⟩ 20,(23133/31250)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.ancestor ⟨135,false,(386091/500000)⟩ 21,(386091/500000)),
   (.ancestor ⟨157,false,(74379/250000)⟩ 22,(74379/250000)),
   (.ancestor ⟨169,false,(109569/250000)⟩ 23,(109569/250000)),
   (.ancestor ⟨478,false,(16433/25000)⟩ 24,(16433/25000))]

def ancestorsRootpmmpmmmpmpmp : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨37,true,(316501/1000000)⟩,
   ⟨68,true,(82227/500000)⟩,
   ⟨126,true,(170401/1000000)⟩,
   ⟨128,true,(46917/500000)⟩,
   ⟨135,true,(346489/1000000)⟩,
   ⟨139,true,(68769/500000)⟩,
   ⟨146,true,(146883/500000)⟩,
   ⟨148,true,(11249/31250)⟩,
   ⟨156,true,(160489/1000000)⟩,
   ⟨159,true,(280783/1000000)⟩,
   ⟨267,true,(107887/1000000)⟩,
   ⟨268,true,(99363/1000000)⟩,
   ⟨357,true,(151219/500000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨469,true,(52211/500000)⟩,
   ⟨567,true,(58219/500000)⟩,
   ⟨569,true,(36783/250000)⟩,
   ⟨589,true,(196447/1000000)⟩,
   ⟨69,false,(23133/31250)⟩,
   ⟨135,false,(386091/500000)⟩,
   ⟨157,false,(74379/250000)⟩,
   ⟨169,false,(109569/250000)⟩,
   ⟨478,false,(16433/25000)⟩]

theorem seedsRootpmmpmmmpmpmp_checked :
    (seedsRootpmmpmmmpmpmp.all (fun (b,v) => b.check inputRootpmmpmmmpmpmp tableRootpmmpmmmpmpmp ancestorsRootpmmpmmmpmpmp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue0 :
    recordAt recordsRootpmmpmmmpmpm 0 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue1 :
    recordAt recordsRootpmmpmmmpmpm 3 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue2 :
    recordAt recordsRootpmmpmmmpmpm 6 = (⟨37,true,(316501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue3 :
    recordAt recordsRootpmmpmmmpmpm 9 = (⟨68,true,(82227/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue4 :
    recordAt recordsRootpmmpmmmpmpm 10 = (⟨126,true,(170401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue5 :
    recordAt recordsRootpmmpmmmpmpm 11 = (⟨128,true,(46917/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue6 :
    recordAt recordsRootpmmpmmmpmpm 12 = (⟨135,true,(346489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue7 :
    recordAt recordsRootpmmpmmmpmpm 14 = (⟨139,true,(68769/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue8 :
    recordAt recordsRootpmmpmmmpmpm 15 = (⟨146,true,(146883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue9 :
    recordAt recordsRootpmmpmmmpmpm 16 = (⟨148,true,(11249/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue10 :
    recordAt recordsRootpmmpmmmpmpm 17 = (⟨156,true,(160489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue11 :
    recordAt recordsRootpmmpmmmpmpm 18 = (⟨159,true,(280783/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue12 :
    recordAt recordsRootpmmpmmmpmpm 21 = (⟨267,true,(107887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue13 :
    recordAt recordsRootpmmpmmmpmpm 22 = (⟨268,true,(99363/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue14 :
    recordAt recordsRootpmmpmmmpmpm 23 = (⟨357,true,(151219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue15 :
    recordAt recordsRootpmmpmmmpmpm 26 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue16 :
    recordAt recordsRootpmmpmmmpmpm 27 = (⟨469,true,(52211/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue17 :
    recordAt recordsRootpmmpmmmpmpm 28 = (⟨567,true,(58219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue18 :
    recordAt recordsRootpmmpmmmpmpm 29 = (⟨569,true,(36783/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue19 :
    recordAt recordsRootpmmpmmmpmpm 30 = (⟨589,true,(196447/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue20 :
    recordAt recordsRootpmmpmmmpmpm 33 = (⟨69,false,(23133/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue21 :
    recordAt recordsRootpmmpmmmpmpm 34 = (⟨135,false,(386091/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue22 :
    recordAt recordsRootpmmpmmmpmpm 36 = (⟨157,false,(74379/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue23 :
    recordAt recordsRootpmmpmmmpmpm 37 = (⟨169,false,(109569/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpValue24 :
    recordAt recordsRootpmmpmmmpmpm 40 = (⟨478,false,(16433/25000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : RecordsHold A ancestorsRootpmmpmmmpmpmp := by
  intro i hi
  have h : i < 25 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue0 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 0)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue1 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 3)
  · change (⟨37,true,(316501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue2 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 6)
  · change (⟨68,true,(82227/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue3 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 9)
  · change (⟨126,true,(170401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue4 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 10)
  · change (⟨128,true,(46917/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue5 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 11)
  · change (⟨135,true,(346489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue6 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 12)
  · change (⟨139,true,(68769/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue7 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 14)
  · change (⟨146,true,(146883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue8 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 15)
  · change (⟨148,true,(11249/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue9 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 16)
  · change (⟨156,true,(160489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue10 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 17)
  · change (⟨159,true,(280783/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue11 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 18)
  · change (⟨267,true,(107887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue12 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 21)
  · change (⟨268,true,(99363/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue13 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 22)
  · change (⟨357,true,(151219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue14 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 23)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue15 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 26)
  · change (⟨469,true,(52211/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue16 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 27)
  · change (⟨567,true,(58219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue17 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 28)
  · change (⟨569,true,(36783/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue18 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 29)
  · change (⟨589,true,(196447/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue19 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 30)
  · change (⟨69,false,(23133/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue20 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 33)
  · change (⟨135,false,(386091/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue21 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 34)
  · change (⟨157,false,(74379/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue22 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 36)
  · change (⟨169,false,(109569/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue23 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 37)
  · change (⟨478,false,(16433/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpValue24 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp)) 40)

def stepsRootpmmpmmmpmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [11,4,1],⟨14,true,(144079/500000)⟩⟩]

def recordsRootpmmpmmmpmpmp : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpmp stepsRootpmmpmmmpmpmp 1

theorem recordsRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : RecordsHold A recordsRootpmmpmmmpmpmp := by
  have hsigns := signsRootpmmpmmmpmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpmp_sound S hp) (ancestorsRootpmmpmmmpmpmp_sound S hp) seedsRootpmmpmmmpmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmp stepsRootpmmpmmmpmpmp 1) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpmpmp.drop 0).take 1) (by decide +kernel)
  exact h0

def factorsRootpmmpmmmpmpmp : List PhysicalFactor := [
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (1,4,7) false 11,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.relation (.quad (0,4,9,1) [7] false) true,[((-449/1000),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),15,25⟩,[((-182882568390651/1000000000000000),[]),((-279/1000),[0,1]),((-116093076669/1000000000000),[0,6]),((395093076669/1000000000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((655493076669/1000000000000),[6,13]),((-655493076669/1000000000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),26,10⟩,[((431249125325337/3125000000000000),[]),((122817/500000),[0]),((1778783161/6250000000),[0,3]),((-3313995661/6250000000),[0,6]),((-146883/500000),[2,3]),((2697/5000),[2,6]),((57254339/6250000000),[3,7]),((-57254339/6250000000),[6]),((-2697/5000),[7])]⟩]

def polynomialsRootpmmpmmmpmpmp : List Polynomial := factorsRootpmmpmmmpmpmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : ∀ p ∈ polynomialsRootpmmpmmmpmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmpmp_sound S hp) (signsRootpmmpmmmpmpmp_sound S hp) (recordsRootpmmpmmmpmpmp_sound S hp)
  decide +kernel

def midRootpmmpmmmpmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmpmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpmpmp : List Cut := [
   ⟨2,3,true,(46171/100000)⟩,
   ⟨4,7,false,(70387/100000)⟩,
   ⟨0,1,true,(46171/100000)⟩,
   ⟨1,9,false,(417553/500000)⟩,
   ⟨3,6,true,(374587/1000000)⟩]

theorem midRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : midRootpmmpmmmpmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmp) : boxRootpmmpmmmpmpmp.Holds x := by
  have hb := midRootpmmpmmmpmpmp_sound S hp
  have hf := factorsRootpmmpmmmpmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpmpmp.drop 0).take 5) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
