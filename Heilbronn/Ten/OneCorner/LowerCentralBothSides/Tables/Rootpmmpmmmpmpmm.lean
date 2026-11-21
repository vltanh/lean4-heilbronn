module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmpm

/-! Exact signed and affine deductions for rootpmmpmmmpmpmm. -/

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

def pathRootpmmpmmmpmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) false,Bracket.fact (0,4,7) false]

def inputRootpmmpmmmpmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmm) : inputRootpmmpmmmpmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp))) (boxRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpmm : List SignStep := [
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
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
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
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(0,4,5),[7],6,Bracket.fact (4,5,6) true⟩ false (72193501397/125000000000) .box]

def tableRootpmmpmmmpmpmm : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpmm) traceRootpmmpmmmpmpmm

theorem signsRootpmmpmmmpmpmm_checked :
    replaySigns inputRootpmmpmmmpmpmm (initial ++ pathRootpmmpmmmpmpmm) traceRootpmmpmmmpmpmm = some tableRootpmmpmmmpmpmm := by decide +kernel

theorem signsRootpmmpmmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmm) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpmm :=
  S.stage_signs hp (inputRootpmmpmmmpmpmm_sound S hp) signsRootpmmpmmmpmpmm_checked

def seedsRootpmmpmmmpmpmm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 1,(310879/1000000)),
   (.cost (0,2,4) true [5,7],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.ancestor ⟨27,true,(76611/250000)⟩ 2,(76611/250000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨37,true,(316501/1000000)⟩ 3,(316501/1000000)),
   (.cost (0,3,9) true [6,7],(347/500)),
   (.cost (0,4,7) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 4,(7339/40000)),
   (.ancestor ⟨57,true,(99759/1000000)⟩ 5,(99759/1000000)),
   (.ancestor ⟨67,true,(130501/1000000)⟩ 6,(130501/1000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(170401/1000000)⟩ 7,(170401/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(160489/1000000)⟩ 8,(160489/1000000)),
   (.ancestor ⟨159,true,(280783/1000000)⟩ 9,(280783/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨237,true,(293887/1000000)⟩ 10,(293887/1000000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(99467/1000000)⟩ 11,(99467/1000000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 12,(123477/1000000)),
   (.ancestor ⟨267,true,(107887/1000000)⟩ 13,(107887/1000000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨357,true,(151219/500000)⟩ 14,(151219/500000)),
   (.ancestor ⟨359,true,(83283/250000)⟩ 15,(83283/250000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.ancestor ⟨457,true,(30431/250000)⟩ 16,(30431/250000)),
   (.ancestor ⟨459,true,(119389/1000000)⟩ 17,(119389/1000000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 18,(53883/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨567,true,(58219/500000)⟩ 19,(58219/500000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 20,(36783/250000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,7) false .box,(2456982731/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,4,5) false .box,(72193501397/125000000000)),
   (.ancestor ⟨46,false,(631859/1000000)⟩ 21,(631859/1000000)),
   (.cap (0,5,9) true .box,(60583227321/100000000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.ancestor ⟨147,false,(324353/1000000)⟩ 22,(324353/1000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨169,false,(109569/250000)⟩ 23,(109569/250000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨279,false,(14303/40000)⟩ 24,(14303/40000)),
   (.ancestor ⟨379,false,(420321/1000000)⟩ 25,(420321/1000000))]

def ancestorsRootpmmpmmmpmpmm : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨27,true,(76611/250000)⟩,
   ⟨37,true,(316501/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨57,true,(99759/1000000)⟩,
   ⟨67,true,(130501/1000000)⟩,
   ⟨126,true,(170401/1000000)⟩,
   ⟨156,true,(160489/1000000)⟩,
   ⟨159,true,(280783/1000000)⟩,
   ⟨237,true,(293887/1000000)⟩,
   ⟨257,true,(99467/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨267,true,(107887/1000000)⟩,
   ⟨357,true,(151219/500000)⟩,
   ⟨359,true,(83283/250000)⟩,
   ⟨457,true,(30431/250000)⟩,
   ⟨459,true,(119389/1000000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨567,true,(58219/500000)⟩,
   ⟨569,true,(36783/250000)⟩,
   ⟨46,false,(631859/1000000)⟩,
   ⟨147,false,(324353/1000000)⟩,
   ⟨169,false,(109569/250000)⟩,
   ⟨279,false,(14303/40000)⟩,
   ⟨379,false,(420321/1000000)⟩]

theorem seedsRootpmmpmmmpmpmm_checked :
    (seedsRootpmmpmmmpmpmm.all (fun (b,v) => b.check inputRootpmmpmmmpmpmm tableRootpmmpmmmpmpmm ancestorsRootpmmpmmmpmpmm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue0 :
    recordAt recordsRootpmmpmmmpmpm 0 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue1 :
    recordAt recordsRootpmmpmmmpmpm 3 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue2 :
    recordAt recordsRootpmmpmmmpmpm 4 = (⟨27,true,(76611/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue3 :
    recordAt recordsRootpmmpmmmpmpm 6 = (⟨37,true,(316501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue4 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue5 :
    recordAt recordsRootpmmpmmmpmpm 7 = (⟨57,true,(99759/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue6 :
    recordAt recordsRootpmmpmmmpmpm 8 = (⟨67,true,(130501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue7 :
    recordAt recordsRootpmmpmmmpmpm 10 = (⟨126,true,(170401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue8 :
    recordAt recordsRootpmmpmmmpmpm 17 = (⟨156,true,(160489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue9 :
    recordAt recordsRootpmmpmmmpmpm 18 = (⟨159,true,(280783/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue10 :
    recordAt recordsRootpmmpmmmpmpm 19 = (⟨237,true,(293887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue11 :
    recordAt recordsRootpmmpmmmpmpm 20 = (⟨257,true,(99467/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue12 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue13 :
    recordAt recordsRootpmmpmmmpmpm 21 = (⟨267,true,(107887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue14 :
    recordAt recordsRootpmmpmmmpmpm 23 = (⟨357,true,(151219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue15 :
    recordAt recordsRootpmmpmmmpmpm 24 = (⟨359,true,(83283/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue16 :
    recordAt recordsRootpmmpmmmpmpm 25 = (⟨457,true,(30431/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue17 :
    recordAt recordsGlobalFinal 139 = (⟨459,true,(119389/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue18 :
    recordAt recordsRootpmmpmmmpmpm 26 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue19 :
    recordAt recordsRootpmmpmmmpmpm 28 = (⟨567,true,(58219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue20 :
    recordAt recordsRootpmmpmmmpmpm 29 = (⟨569,true,(36783/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue21 :
    recordAt recordsRootpmmpmmmpmpm 41 = (⟨46,false,(631859/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue22 :
    recordAt recordsRootpmmpmmmpmpm 35 = (⟨147,false,(324353/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue23 :
    recordAt recordsRootpmmpmmmpmpm 37 = (⟨169,false,(109569/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue24 :
    recordAt recordsRootpmmpmmmpmpm 38 = (⟨279,false,(14303/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmmValue25 :
    recordAt recordsRootpmmpmmmpmpm 39 = (⟨379,false,(420321/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmm) : RecordsHold A ancestorsRootpmmpmmmpmpmm := by
  intro i hi
  have h : i < 26 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue0 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 0)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue1 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 3)
  · change (⟨27,true,(76611/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue2 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 4)
  · change (⟨37,true,(316501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue3 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 6)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 123)
  · change (⟨57,true,(99759/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue5 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 7)
  · change (⟨67,true,(130501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue6 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 8)
  · change (⟨126,true,(170401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue7 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 10)
  · change (⟨156,true,(160489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue8 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 17)
  · change (⟨159,true,(280783/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue9 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 18)
  · change (⟨237,true,(293887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue10 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 19)
  · change (⟨257,true,(99467/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue11 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 20)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 132)
  · change (⟨267,true,(107887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue13 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 21)
  · change (⟨357,true,(151219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue14 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 23)
  · change (⟨359,true,(83283/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue15 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 24)
  · change (⟨457,true,(30431/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue16 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 25)
  · change (⟨459,true,(119389/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 139)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue18 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 26)
  · change (⟨567,true,(58219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue19 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 28)
  · change (⟨569,true,(36783/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue20 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 29)
  · change (⟨46,false,(631859/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue21 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 41)
  · change (⟨147,false,(324353/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue22 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 35)
  · change (⟨169,false,(109569/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue23 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 37)
  · change (⟨279,false,(14303/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue24 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 38)
  · change (⟨379,false,(420321/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmmValue25 ▸ (S.area_record (recordsRootpmmpmmmpmpm_sound S (scope_sound (earlier := pathRootpmmpmmmpmpm) (later := pathRootpmmpmmmpmpmm) (by decide +kernel) hp)) 39)

def stepsRootpmmpmmmpmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,4,5) 7)) [38,15,17],⟨45,true,(314483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,5) 7)) [51,38,15],⟨57,false,(14513/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [40,15,18],⟨46,true,(331267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [12,2,65,1,49],⟨16,true,(233551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [13,2,15,1,49],⟨17,true,(33681/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [13,16,14,15,49],⟨79,true,(74069/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,5,9⟩)) [34,68,13,44,62],⟨57,true,(8831/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [26,16,32,9,50],⟨249,true,(2501/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [20,15,30,2,24,5,52],⟨127,true,(80441/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 5 6 7)) [22,15,42,2,24,63,52],⟨157,true,(13279/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 5 7 9)) [72,16,44,2,23,15,51],⟨179,true,(110701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 5 7 9)) [28,16,44,5,29,15,51],⟨279,true,(163233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 3 5 7 9)) [34,16,44,10,35,15,51],⟨379,true,(8171/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 3 5 7 9)) [34,16,44,10,35,15,62],⟨45,true,(4491/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 5 6 7 9)) [42,16,44,65,43,15,51],⟨679,true,(14253/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [10,74,32,8,16,25,50],⟨247,true,(102873/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [66,74,24,9,67,31,54],⟨67,true,(175737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 4 5 7)) [76,36,38,12,15,33,64],⟨346,true,(147129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 3 4 9)) [10,44,32,69,16,34,50],⟨457,true,(143459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 1 4 7)) [2,44,15,23,67,39,53],⟨147,true,(9991/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [10,77,32,79,16,36,50],⟨467,true,(59157/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 5)) [0,44,19,68,6,73,61],⟨15,true,(5927/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [19,6,84],⟨12,true,(13367/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [57,15,46],⟨14,false,(624471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,76],⟨245,false,(427159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [28,6,69],⟨27,true,(369087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [74,48,68],⟨27,false,(142017/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [36,12,79],⟨37,true,(361737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [75,90,68],⟨39,true,(771347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [81,15,69],⟨45,true,(413079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [81,15,51],⟨57,false,(34109/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [83,15,79],⟨46,true,(387051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [68,79,77],⟨69,true,(437899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [78,71,82],⟨124,true,(233269/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [73,72,44],⟨159,true,(309933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,9))) [24,59,77],⟨179,false,(57813/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,9))) [73,24,77],⟨169,true,(12709/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [80,33,37],⟨345,true,(333129/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,7,0) false) [98,46],⟨19,false,(18779/50000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [97,59],⟨156,true,(3543/20000)⟩⟩,
   ⟨.support (.pentagon (9,6,2,5,1) false) [99,58],⟨569,true,(167553/1000000)⟩⟩,
   ⟨.support (.pentagon (4,3,8,2,5) false) [100,87],⟨234,true,(194029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [5],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [96],⟨234,false,(266731/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,4,false⟩) [45,19,6,84,5,96],⟨245,true,(139499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,0,1,true⟩) [47,107,92,6,85,2],⟨15,true,(11113/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,3,4,true⟩) [47,107,92,6,49,106],⟨345,false,(15049/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,9,true⟩) [47,78,15,88,9,16],⟨79,true,(150391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,4,false⟩) [89,28,69,6,5,78],⟨245,true,(97/625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,9,false⟩) [89,28,69,6,9,74],⟨259,true,(1853/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [48,74,110,88,10,104,32],⟨347,true,(55457/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,1,true⟩) [49,80,94,12,105,2],⟨16,true,(346683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,1,4,false⟩) [49,80,94,12,86,55],⟨146,false,(510239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,3,true⟩) [49,113,15,90,49],⟨37,false,(512859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,5,false⟩) [49,113,15,90,11,92],⟨57,true,(23873/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,9,true⟩) [49,113,15,90,91,16],⟨79,true,(20857/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,3,false⟩) [116,36,79,12,4,25],⟨236,true,(54833/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,4,false⟩) [116,36,79,12,10,113],⟨346,true,(20759/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [116,36,79,12,91,75],⟨369,true,(187287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [116,36,79,12,16,32,41],⟨469,true,(54703/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,0,4,false⟩) [50,121,95,12,49,16],⟨46,false,(565853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,9,false⟩) [50,121,95,12,101,56],⟨169,false,(53509/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,4),7,0,3,true⟩) [51,81,117,15,49,11],⟨37,false,(473841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [123,83,79,15,3,21,99],⟨179,true,(64967/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,9),7,2,4,false⟩) [53,44,118,117,5,111,70],⟨247,true,(55173/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,9),7,2,6,false⟩) [53,44,118,117,7,27,31],⟨267,true,(7597/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,9),7,3,4,false⟩) [53,44,118,117,10,100,32],⟨347,true,(251393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,9),7,4,6,true⟩) [53,44,118,117,94,37,122],⟨467,true,(14331/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [124,77,126,24,85,7,9],⟨27,true,(23991/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,3,false⟩) [124,77,126,24,105,12,91],⟨37,true,(400459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,6,false⟩) [124,77,126,24,114,95],⟨67,true,(187479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,4,false⟩) [124,77,126,24,115,21],⟨147,false,(243273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,5,false⟩) [124,77,126,24,102,97],⟨157,true,(7569/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [124,77,126,24,19,27,112],⟨257,true,(105001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [60,121,31,119,136,34,44],⟨567,true,(118359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,7,9,true⟩) [109,37,33,120,75,41,44],⟨679,true,(29757/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [19,6,108],⟨12,true,(11369/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 7)) [127,131,15],⟨24,true,(174387/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [136,6,117],⟨27,true,(77797/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 7)) [74,141,118],⟨29,true,(359537/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 7)) [48,74,118],⟨27,false,(10987/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [129,132,15],⟨34,true,(186213/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [49,132,15],⟨347,false,(83557/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [125,36,12],⟨67,false,(287841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [75,132,118],⟨39,true,(828787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,5) 7)) [81,15,117],⟨45,true,(427443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [130,15,133],⟨46,true,(423789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,5,9) 7)) [118,117,44],⟨59,true,(11271/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 7)) [118,133,138],⟨69,true,(473363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [74,71,126],⟨129,true,(454049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [126,135,44],⟨159,true,(172019/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [119,31,121],⟨239,true,(389953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [120,33,37],⟨345,true,(44009/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [33,36,137],⟨357,true,(304359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [33,121,103],⟨359,true,(2799/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [12,2,149,105,49],⟨16,true,(377487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [132,2,15,105,49],⟨17,true,(173347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [144,3,16,105,50],⟨14,true,(206691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,7⟩)) [132,148,11,15,49],⟨57,true,(217259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [132,16,147,15,49],⟨79,true,(90947/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,5,7,9⟩)) [74,6,136,142,143],⟨259,true,(6603/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,2,6⟩)) [128,159,24,141,146],⟨127,true,(198881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,4,6⟩)) [130,159,24,15,146],⟨147,true,(116353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,5,6⟩)) [24,161,159,137,146],⟨157,true,(70737/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,6,9⟩)) [24,162,159,138,146],⟨179,true,(130451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,9⟩)) [75,15,41,132,145],⟨79,true,(23023/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,5,6,7⟩)) [168,103,151,44,53],⟨679,true,(30901/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [154,21,32,152,56],⟨249,true,(78169/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [32,153,157,21,56],⟨459,true,(146683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [128,105,24,4,164,12,125],⟨126,true,(139039/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 7)) [130,105,24,144,165,12,125],⟨146,true,(189461/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 5 6 7)) [137,105,24,11,166,12,125],⟨156,true,(219371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 7 9)) [124,125,24,147,167,12,105],⟨679,false,(163731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 7 9)) [24,147,169,105,167,12,124],⟨37,true,(408787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 5 6 7)) [174,15,137,160,24,148,123],⟨157,true,(149539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 5 7 9)) [177,16,44,160,153,15,51],⟨179,true,(68093/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 5 7 9)) [136,16,44,140,163,15,51],⟨279,true,(8613/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 3 5 7 9)) [156,16,44,144,157,15,51],⟨379,true,(144371/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 5 6 7 9)) [137,16,44,149,103,15,51],⟨679,true,(132821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 5 6 7 9)) [137,16,44,149,103,15,175],⟨45,true,(117129/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [179,158,168,172,142,24,124],⟨27,true,(106943/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 5 7 9)) [44,158,168,174,150,24,124],⟨57,true,(34293/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 2 4 7 9)) [41,172,179,173,170,24,124],⟨247,true,(246859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 4 5 7 9)) [44,173,41,174,171,24,124],⟨457,true,(20231/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [158,179,24,142,159,31,54],⟨67,true,(28227/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 5 7 9)) [184,32,44,144,168,155,145],⟨59,true,(477611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 4 5 7)) [182,36,186,12,15,33,93],⟨346,true,(197229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 1 6 7)) [146,58,158,44,24,188,103],⟨17,false,(22251/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 3 4 7)) [144,44,15,157,176,171,53],⟨347,true,(141031/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 4 6 7)) [149,44,187,171,15,103,53],⟨467,true,(145449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [139,36,4,24,105,128,146],⟨123,true,(31941/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [134,15,190],⟨14,false,(506289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [185,183,15],⟨24,true,(767631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [136,6,184],⟨27,true,(94469/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [179,48,168],⟨27,false,(104599/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [179,196,168],⟨29,true,(828789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [191,49,15],⟨37,false,(3621/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [156,199,184],⟨35,true,(63039/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [36,12,187],⟨37,true,(51477/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [180,201,168],⟨39,true,(442371/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [186,15,184],⟨45,true,(66149/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [192,15,187],⟨46,true,(92853/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [168,184,44],⟨59,true,(68941/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [168,187,181],⟨69,true,(542821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [178,177,44],⟨159,true,(15149/40000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [207,124],⟨156,true,(27531/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [195],⟨13,true,(767631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [193],⟨134,false,(30559/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,9,false⟩) [197,136,184,6,198,179],⟨259,true,(98513/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,0,4,false⟩) [48,211,205,6,47,16],⟨45,false,(570011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,1,true⟩) [49,189,204,12,209,160],⟨16,true,(226901/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,5,false⟩) [49,191,15,201,200,203],⟨57,true,(138733/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [199,36,187,12,202,180],⟨369,true,(241113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [50,215,206,12,194,210,21],⟨146,false,(437797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,5,4),7,1,6,true⟩) [212,186,214,15,213,216,208],⟨167,false,(3091/40000)⟩⟩]

def recordsRootpmmpmmmpmpmm : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 155

private theorem areaRootpmmpmmmpmpmmSlice0 :
    runArea tableRootpmmpmmmpmpmm (seedRecords seedsRootpmmpmmmpmpmm) ((stepsRootpmmpmmmpmpmm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 20) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice1 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 20) ((stepsRootpmmpmmmpmpmm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 40) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice2 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 40) ((stepsRootpmmpmmmpmpmm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 60) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice3 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 60) ((stepsRootpmmpmmmpmpmm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 80) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice4 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 80) ((stepsRootpmmpmmmpmpmm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 100) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice5 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 100) ((stepsRootpmmpmmmpmpmm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 120) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice6 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 120) ((stepsRootpmmpmmmpmpmm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 140) := by decide +kernel

private theorem areaRootpmmpmmmpmpmmSlice7 :
    runArea tableRootpmmpmmmpmpmm (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 140) ((stepsRootpmmpmmmpmpmm.drop 140).take 15) =
      some (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 155) := by decide +kernel

theorem recordsRootpmmpmmmpmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmm) : RecordsHold A recordsRootpmmpmmmpmpmm := by
  have hsigns := signsRootpmmpmmmpmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpmm_sound S hp) (ancestorsRootpmmpmmmpmpmm_sound S hp) seedsRootpmmpmmmpmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 20) :=
    S.run_area hsigns hbase areaRootpmmpmmmpmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 40) :=
    S.run_area hsigns h0 areaRootpmmpmmmpmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 60) :=
    S.run_area hsigns h1 areaRootpmmpmmmpmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 80) :=
    S.run_area hsigns h2 areaRootpmmpmmmpmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 100) :=
    S.run_area hsigns h3 areaRootpmmpmmmpmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 120) :=
    S.run_area hsigns h4 areaRootpmmpmmmpmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 140) :=
    S.run_area hsigns h5 areaRootpmmpmmmpmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmm stepsRootpmmpmmmpmpmm 155) :=
    S.run_area hsigns h6 areaRootpmmpmmmpmpmmSlice7
  exact h7

def endRootpmmpmmmpmpmm : ScalarEnd := .interval 24 217

theorem terminalRootpmmpmmmpmpmm_checked : endRootpmmpmmmpmpmm.check tableRootpmmpmmmpmpmm recordsRootpmmpmmmpmpmm = true := by decide +kernel

theorem caseRootpmmpmmmpmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmm) : False :=
  S.scalar_end (signsRootpmmpmmmpmpmm_sound S hp) (recordsRootpmmpmmmpmpmm_sound S hp) terminalRootpmmpmmmpmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
