module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmp

/-! Exact signed and affine deductions for rootpmmpmmmpmpm. -/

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

def pathRootpmmpmmmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) false]

def inputRootpmmpmmmpmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : inputRootpmmpmmmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))) (boxRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpm : List SignStep := [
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

def tableRootpmmpmmmpmpm : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpm) traceRootpmmpmmmpmpm

theorem signsRootpmmpmmmpmpm_checked :
    replaySigns inputRootpmmpmmmpmpm (initial ++ pathRootpmmpmmmpmpm) traceRootpmmpmmmpmpm = some tableRootpmmpmmmpmpm := by decide +kernel

theorem signsRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpm :=
  S.stage_signs hp (inputRootpmmpmmmpmpm_sound S hp) signsRootpmmpmmmpmpm_checked

def seedsRootpmmpmmmpmpm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨16,true,(3897/20000)⟩ 1,(3897/20000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 2,(310879/1000000)),
   (.ancestor ⟨27,true,(76611/250000)⟩ 3,(76611/250000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨37,true,(316501/1000000)⟩ 4,(316501/1000000)),
   (.ancestor ⟨57,true,(99759/1000000)⟩ 5,(99759/1000000)),
   (.ancestor ⟨67,true,(130501/1000000)⟩ 6,(130501/1000000)),
   (.ancestor ⟨68,true,(82227/500000)⟩ 7,(82227/500000)),
   (.ancestor ⟨126,true,(170401/1000000)⟩ 8,(170401/1000000)),
   (.ancestor ⟨128,true,(46917/500000)⟩ 9,(46917/500000)),
   (.ancestor ⟨135,true,(346489/1000000)⟩ 10,(346489/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨139,true,(68769/500000)⟩ 11,(68769/500000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 12,(146883/500000)),
   (.ancestor ⟨148,true,(11249/31250)⟩ 13,(11249/31250)),
   (.ancestor ⟨156,true,(160489/1000000)⟩ 14,(160489/1000000)),
   (.ancestor ⟨159,true,(280783/1000000)⟩ 15,(280783/1000000)),
   (.ancestor ⟨237,true,(293887/1000000)⟩ 16,(293887/1000000)),
   (.ancestor ⟨257,true,(99467/1000000)⟩ 17,(99467/1000000)),
   (.ancestor ⟨267,true,(107887/1000000)⟩ 18,(107887/1000000)),
   (.ancestor ⟨268,true,(99363/1000000)⟩ 19,(99363/1000000)),
   (.ancestor ⟨357,true,(151219/500000)⟩ 20,(151219/500000)),
   (.ancestor ⟨359,true,(83283/250000)⟩ 21,(83283/250000)),
   (.ancestor ⟨457,true,(30431/250000)⟩ 22,(30431/250000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 23,(53883/500000)),
   (.ancestor ⟨469,true,(52211/500000)⟩ 24,(52211/500000)),
   (.ancestor ⟨567,true,(58219/500000)⟩ 25,(58219/500000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 26,(36783/250000)),
   (.ancestor ⟨589,true,(196447/1000000)⟩ 27,(196447/1000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.ancestor ⟨69,false,(23133/31250)⟩ 28,(23133/31250)),
   (.ancestor ⟨135,false,(386091/500000)⟩ 29,(386091/500000)),
   (.ancestor ⟨147,false,(324353/1000000)⟩ 30,(324353/1000000)),
   (.ancestor ⟨157,false,(74379/250000)⟩ 31,(74379/250000)),
   (.ancestor ⟨169,false,(109569/250000)⟩ 32,(109569/250000)),
   (.ancestor ⟨279,false,(14303/40000)⟩ 33,(14303/40000)),
   (.ancestor ⟨379,false,(420321/1000000)⟩ 34,(420321/1000000)),
   (.ancestor ⟨478,false,(16433/25000)⟩ 35,(16433/25000))]

def ancestorsRootpmmpmmmpmpm : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨16,true,(3897/20000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨27,true,(76611/250000)⟩,
   ⟨37,true,(316501/1000000)⟩,
   ⟨57,true,(99759/1000000)⟩,
   ⟨67,true,(130501/1000000)⟩,
   ⟨68,true,(82227/500000)⟩,
   ⟨126,true,(170401/1000000)⟩,
   ⟨128,true,(46917/500000)⟩,
   ⟨135,true,(346489/1000000)⟩,
   ⟨139,true,(68769/500000)⟩,
   ⟨146,true,(146883/500000)⟩,
   ⟨148,true,(11249/31250)⟩,
   ⟨156,true,(160489/1000000)⟩,
   ⟨159,true,(280783/1000000)⟩,
   ⟨237,true,(293887/1000000)⟩,
   ⟨257,true,(99467/1000000)⟩,
   ⟨267,true,(107887/1000000)⟩,
   ⟨268,true,(99363/1000000)⟩,
   ⟨357,true,(151219/500000)⟩,
   ⟨359,true,(83283/250000)⟩,
   ⟨457,true,(30431/250000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨469,true,(52211/500000)⟩,
   ⟨567,true,(58219/500000)⟩,
   ⟨569,true,(36783/250000)⟩,
   ⟨589,true,(196447/1000000)⟩,
   ⟨69,false,(23133/31250)⟩,
   ⟨135,false,(386091/500000)⟩,
   ⟨147,false,(324353/1000000)⟩,
   ⟨157,false,(74379/250000)⟩,
   ⟨169,false,(109569/250000)⟩,
   ⟨279,false,(14303/40000)⟩,
   ⟨379,false,(420321/1000000)⟩,
   ⟨478,false,(16433/25000)⟩]

theorem seedsRootpmmpmmmpmpm_checked :
    (seedsRootpmmpmmmpmpm.all (fun (b,v) => b.check inputRootpmmpmmmpmpm tableRootpmmpmmmpmpm ancestorsRootpmmpmmmpmpm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue0 :
    recordAt recordsRootpmmpmmmpmp 0 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue1 :
    recordAt recordsRootpmmpmmmpmp 103 = (⟨16,true,(3897/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue2 :
    recordAt recordsRootpmmpmmmpmp 6 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue3 :
    recordAt recordsRootpmmpmmmpmp 69 = (⟨27,true,(76611/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue4 :
    recordAt recordsRootpmmpmmmpmp 121 = (⟨37,true,(316501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue5 :
    recordAt recordsRootpmmpmmmpmp 72 = (⟨57,true,(99759/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue6 :
    recordAt recordsRootpmmpmmmpmp 120 = (⟨67,true,(130501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue7 :
    recordAt recordsRootpmmpmmmpmp 65 = (⟨68,true,(82227/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue8 :
    recordAt recordsRootpmmpmmmpmp 119 = (⟨126,true,(170401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue9 :
    recordAt recordsRootpmmpmmmpmp 18 = (⟨128,true,(46917/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue10 :
    recordAt recordsRootpmmpmmmpmp 128 = (⟨135,true,(346489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue11 :
    recordAt recordsRootpmmpmmmpmp 130 = (⟨139,true,(68769/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue12 :
    recordAt recordsRootpmmpmmmpmp 21 = (⟨146,true,(146883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue13 :
    recordAt recordsRootpmmpmmmpmp 23 = (⟨148,true,(11249/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue14 :
    recordAt recordsRootpmmpmmmpmp 122 = (⟨156,true,(160489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue15 :
    recordAt recordsRootpmmpmmmpmp 117 = (⟨159,true,(280783/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue16 :
    recordAt recordsRootpmmpmmmpmp 118 = (⟨237,true,(293887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue17 :
    recordAt recordsRootpmmpmmmpmp 75 = (⟨257,true,(99467/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue18 :
    recordAt recordsRootpmmpmmmpmp 114 = (⟨267,true,(107887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue19 :
    recordAt recordsRootpmmpmmmpmp 31 = (⟨268,true,(99363/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue20 :
    recordAt recordsRootpmmpmmmpmp 81 = (⟨357,true,(151219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue21 :
    recordAt recordsRootpmmpmmmpmp 37 = (⟨359,true,(83283/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue22 :
    recordAt recordsRootpmmpmmmpmp 129 = (⟨457,true,(30431/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue23 :
    recordAt recordsRootpmmpmmmpmp 41 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue24 :
    recordAt recordsRootpmmpmmmpmp 88 = (⟨469,true,(52211/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue25 :
    recordAt recordsRootpmmpmmmpmp 78 = (⟨567,true,(58219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue26 :
    recordAt recordsRootpmmpmmmpmp 43 = (⟨569,true,(36783/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue27 :
    recordAt recordsRootpmmpmmmpmp 45 = (⟨589,true,(196447/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue28 :
    recordAt recordsRootpmmpmmmpmp 66 = (⟨69,false,(23133/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue29 :
    recordAt recordsRootpmmpmmmpmp 124 = (⟨135,false,(386091/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue30 :
    recordAt recordsRootpmmpmmmpmp 74 = (⟨147,false,(324353/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue31 :
    recordAt recordsRootpmmpmmmpmp 58 = (⟨157,false,(74379/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue32 :
    recordAt recordsRootpmmpmmmpmp 67 = (⟨169,false,(109569/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue33 :
    recordAt recordsRootpmmpmmmpmp 76 = (⟨279,false,(14303/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue34 :
    recordAt recordsRootpmmpmmmpmp 77 = (⟨379,false,(420321/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmValue35 :
    recordAt recordsRootpmmpmmmpmp 63 = (⟨478,false,(16433/25000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : RecordsHold A ancestorsRootpmmpmmmpmpm := by
  intro i hi
  have h : i < 36 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue0 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 0)
  · change (⟨16,true,(3897/20000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue1 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 103)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue2 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 6)
  · change (⟨27,true,(76611/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue3 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 69)
  · change (⟨37,true,(316501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue4 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 121)
  · change (⟨57,true,(99759/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue5 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 72)
  · change (⟨67,true,(130501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue6 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 120)
  · change (⟨68,true,(82227/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue7 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 65)
  · change (⟨126,true,(170401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue8 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 119)
  · change (⟨128,true,(46917/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue9 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 18)
  · change (⟨135,true,(346489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue10 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 128)
  · change (⟨139,true,(68769/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue11 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 130)
  · change (⟨146,true,(146883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue12 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 21)
  · change (⟨148,true,(11249/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue13 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 23)
  · change (⟨156,true,(160489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue14 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 122)
  · change (⟨159,true,(280783/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue15 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 117)
  · change (⟨237,true,(293887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue16 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 118)
  · change (⟨257,true,(99467/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue17 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 75)
  · change (⟨267,true,(107887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue18 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 114)
  · change (⟨268,true,(99363/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue19 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 31)
  · change (⟨357,true,(151219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue20 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 81)
  · change (⟨359,true,(83283/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue21 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 37)
  · change (⟨457,true,(30431/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue22 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 129)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue23 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 41)
  · change (⟨469,true,(52211/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue24 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 88)
  · change (⟨567,true,(58219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue25 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 78)
  · change (⟨569,true,(36783/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue26 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 43)
  · change (⟨589,true,(196447/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue27 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 45)
  · change (⟨69,false,(23133/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue28 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 66)
  · change (⟨135,false,(386091/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue29 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 124)
  · change (⟨147,false,(324353/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue30 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 74)
  · change (⟨157,false,(74379/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue31 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 58)
  · change (⟨169,false,(109569/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue32 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 67)
  · change (⟨279,false,(14303/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue33 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 76)
  · change (⟨379,false,(420321/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue34 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 77)
  · change (⟨478,false,(16433/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmValue35 ▸ (S.area_record (recordsRootpmmpmmmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmp) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp)) 63)

def stepsRootpmmpmmmpmpm : List AreaStep := [
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,4,false⟩) [31,13,5,2,1,32],⟨46,false,(631859/1000000)⟩⟩]

def recordsRootpmmpmmmpmpm : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpm stepsRootpmmpmmmpmpm 1

theorem recordsRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : RecordsHold A recordsRootpmmpmmmpmpm := by
  have hsigns := signsRootpmmpmmmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpm_sound S hp) (ancestorsRootpmmpmmmpmpm_sound S hp) seedsRootpmmpmmmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpm stepsRootpmmpmmmpmpm 1) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpmpm.drop 0).take 1) (by decide +kernel)
  exact h0

def factorsRootpmmpmmmpmpm : List PhysicalFactor := [
   ]

def polynomialsRootpmmpmmmpmpm : List Polynomial := factorsRootpmmpmmmpmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : ∀ p ∈ polynomialsRootpmmpmmmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmpm_sound S hp) (signsRootpmmpmmmpmpm_sound S hp) (recordsRootpmmpmmmpmpm_sound S hp)
  decide +kernel

def midRootpmmpmmmpmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((9203/25000),(171459/200000)),((317247/1000000),(720663/1000000)),((3022/15625),(223423/500000)),((236009/500000),(843927/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpmpm : List Cut := [
   ]

theorem midRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : midRootpmmpmmmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpm) : boxRootpmmpmmmpmpm.Holds x := by
  have hb := midRootpmmpmmmpmpm_sound S hp
  exact hb

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
