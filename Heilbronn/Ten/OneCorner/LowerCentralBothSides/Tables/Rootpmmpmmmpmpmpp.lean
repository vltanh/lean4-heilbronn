module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmpmp

/-! Exact signed and affine deductions for rootpmmpmmmpmpmpp. -/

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

def pathRootpmmpmmmpmpmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) false,Bracket.fact (0,4,7) true,Bracket.fact (6,7,8) true]

def inputRootpmmpmmmpmpmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : inputRootpmmpmmmpmpmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))) (boxRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpmpp : List SignStep := [
   .box (0,3,7) true (-39450604943/500000000000),
   .box (0,5,9) true (6049001/625000000),
   .box (0,6,9) true (3776710651/500000000000),
   .box (0,7,8) false (-15526803019/250000000000),
   .box (1,3,5) false (-25724575503/500000000000),
   .box (1,4,5) false (-149271088581/1000000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (2,4,7) true (-929/62500),
   .box (3,5,7) false (14004441247/200000000000),
   .box (3,5,9) false (-157366060749/1000000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,7,8) true (-2943401981/62500000000),
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (6,7,4) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,7),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,0,6,7,9⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmmmpmpmpp : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpmpp) traceRootpmmpmmmpmpmpp

theorem signsRootpmmpmmmpmpmpp_checked :
    replaySigns inputRootpmmpmmmpmpmpp (initial ++ pathRootpmmpmmmpmpmpp) traceRootpmmpmmmpmpmpp = some tableRootpmmpmmmpmpmpp := by decide +kernel

theorem signsRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpmpp :=
  S.stage_signs hp (inputRootpmmpmmmpmpmpp_sound S hp) signsRootpmmpmmmpmpmpp_checked

def seedsRootpmmpmmmpmpmpp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 1,(404027/1000000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 2,(310879/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨37,true,(316501/1000000)⟩ 3,(316501/1000000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨68,true,(82227/500000)⟩ 4,(82227/500000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 5,(428087/1000000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨128,true,(46917/500000)⟩ 6,(46917/500000)),
   (.ancestor ⟨135,true,(346489/1000000)⟩ 7,(346489/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 8,(146883/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 9,(124599/1000000)),
   (.ancestor ⟨159,true,(280783/1000000)⟩ 10,(280783/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 11,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 12,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 13,(123477/1000000)),
   (.ancestor ⟨268,true,(99363/1000000)⟩ 14,(99363/1000000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 15,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨357,true,(151219/500000)⟩ 16,(151219/500000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 17,(53883/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.ancestor ⟨589,true,(196447/1000000)⟩ 18,(196447/1000000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,6) true .box,(61901072893/100000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,5,6) true .box,(394683331907/1000000000000)),
   (.ancestor ⟨69,false,(23133/31250)⟩ 19,(23133/31250)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,5) false .box,(481946238949/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.cap (1,6,8) false .box,(107647319541/200000000000)),
   (.ancestor ⟨169,false,(109569/250000)⟩ 20,(109569/250000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(53829/100000)),
   (.cap (2,3,7) true .box,(140844632199/200000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (3,4,6) true .box,(414413154243/1000000000000)),
   (.cap (3,4,8) true .box,(225606406887/500000000000)),
   (.cap (3,5,7) false .box,(607208666103/1000000000000)),
   (.cap (3,5,9) false .box,(785266397867/1000000000000)),
   (.cap (3,7,8) true .box,(975484803/1562500000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,5,8) true .box,(692228073837/1000000000000)),
   (.cap (5,6,8) false .box,(462997690527/1000000000000)),
   (.cap (5,7,8) false .box,(290547254487/500000000000))]

def ancestorsRootpmmpmmmpmpmpp : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨37,true,(316501/1000000)⟩,
   ⟨68,true,(82227/500000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨128,true,(46917/500000)⟩,
   ⟨135,true,(346489/1000000)⟩,
   ⟨146,true,(146883/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨159,true,(280783/1000000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(99363/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨357,true,(151219/500000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨589,true,(196447/1000000)⟩,
   ⟨69,false,(23133/31250)⟩,
   ⟨169,false,(109569/250000)⟩]

theorem seedsRootpmmpmmmpmpmpp_checked :
    (seedsRootpmmpmmmpmpmpp.all (fun (b,v) => b.check inputRootpmmpmmmpmpmpp tableRootpmmpmmmpmpmpp ancestorsRootpmmpmmmpmpmpp v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue0 :
    recordAt recordsRootpmmpmmmpmpmp 0 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue1 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue2 :
    recordAt recordsRootpmmpmmmpmpmp 2 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue3 :
    recordAt recordsRootpmmpmmmpmpmp 3 = (⟨37,true,(316501/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue4 :
    recordAt recordsRootpmmpmmmpmpmp 5 = (⟨68,true,(82227/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue5 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue6 :
    recordAt recordsRootpmmpmmmpmpmp 7 = (⟨128,true,(46917/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue7 :
    recordAt recordsRootpmmpmmmpmpmp 8 = (⟨135,true,(346489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue8 :
    recordAt recordsRootpmmpmmmpmpmp 10 = (⟨146,true,(146883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue9 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue10 :
    recordAt recordsRootpmmpmmmpmpmp 14 = (⟨159,true,(280783/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue11 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue12 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue13 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue14 :
    recordAt recordsRootpmmpmmmpmpmp 17 = (⟨268,true,(99363/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue15 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue16 :
    recordAt recordsRootpmmpmmmpmpmp 18 = (⟨357,true,(151219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue17 :
    recordAt recordsRootpmmpmmmpmpmp 19 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue18 :
    recordAt recordsRootpmmpmmmpmpmp 23 = (⟨589,true,(196447/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue19 :
    recordAt recordsRootpmmpmmmpmpmp 24 = (⟨69,false,(23133/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmppValue20 :
    recordAt recordsRootpmmpmmmpmpmp 29 = (⟨169,false,(109569/250000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : RecordsHold A ancestorsRootpmmpmmmpmpmpp := by
  intro i hi
  have h : i < 21 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue0 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 0)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue2 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 2)
  · change (⟨37,true,(316501/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue3 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 3)
  · change (⟨68,true,(82227/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue4 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 5)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 121)
  · change (⟨128,true,(46917/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue6 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 7)
  · change (⟨135,true,(346489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue7 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 8)
  · change (⟨146,true,(146883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue8 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 10)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 131)
  · change (⟨159,true,(280783/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue10 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 14)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 130)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue13 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(99363/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue14 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 17)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 127)
  · change (⟨357,true,(151219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue16 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 18)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue17 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 19)
  · change (⟨589,true,(196447/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue18 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 23)
  · change (⟨69,false,(23133/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue19 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 24)
  · change (⟨169,false,(109569/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmppValue20 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp)) 29)

def stepsRootpmmpmmmpmpmpp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,12,47,5,75],⟨38,true,(164961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,86,61],⟨168,true,(31827/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 6 8 9)) [38,24,55,17,40,22,69],⟨269,true,(56493/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 6 9)) [7,29,88,3,9,27,63],⟨127,true,(99117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [1,53,86,27,4,44,67],⟨67,true,(131831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [44,11,90],⟨37,true,(317831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [56,18,6,2,14,87,38],⟨568,true,(55273/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [58,35,13,6,3,89,27],⟨157,true,(19059/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,2,9,true⟩) [58,35,13,6,60,88],⟨259,false,(598211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [67,45,87,21,18,31,36],⟨256,true,(98243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [68,49,27,23,66,77],⟨347,false,(429727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,5,false⟩) [70,51,29,93,65,94],⟨257,false,(115197/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,6,8,true⟩) [70,51,29,93,87,92,55],⟨678,true,(102973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [72,54,29,27,18,95,37],⟨257,true,(100579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [72,54,29,27,25,92,52],⟨578,true,(26351/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,5,7,true⟩) [76,46,88,32,99,43,51],⟨567,true,(60809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,9,false⟩) [79,101,44,42,76,37,39],⟨269,false,(557503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,5,9,false⟩) [79,101,44,42,80,51],⟨569,false,(6631/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [81,98,45,44,96,78],⟨346,false,(37359/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,5,false⟩) [82,55,46,45,20,25,26],⟨156,true,(172979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [82,55,46,45,31,36,37],⟨256,true,(100979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,43,100,51],⟨567,true,(3119/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [106,6,13],⟨26,true,(286979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [42,21,105],⟨135,true,(358979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [29,93,51],⟨159,true,(56259/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,107],⟨357,true,(7769/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [44,45,98],⟨378,true,(288973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [29,105,110,27,72],⟨157,true,(48197/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,91,112,5,75],⟨38,true,(169539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,114,61],⟨168,true,(2573/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [1,98,114,27,4,44,67],⟨67,true,(139187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [44,11,116],⟨37,true,(325187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [29,113,51],⟨159,true,(141197/500000)⟩⟩,
   ⟨.support (.pentagon (0,6,3,8,2) false) [108,59],⟨68,true,(169157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [56,18,6,2,119,115,38],⟨568,true,(13909/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [68,49,27,23,66,104],⟨347,false,(26461/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,6,8,true⟩) [70,51,29,113,115,120,55],⟨678,true,(103371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,5,false⟩) [72,54,29,27,105,118],⟨157,true,(96627/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [72,54,29,27,25,120,52],⟨578,true,(132173/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [81,122,45,44,121,78],⟨346,false,(93089/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,5,false⟩) [82,55,46,45,109,25,118],⟨156,true,(174783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,111,124,51],⟨567,true,(62939/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [42,21,126],⟨135,true,(360783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [29,123,51],⟨159,true,(282627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,127],⟨357,true,(155939/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [44,45,122],⟨378,true,(289371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [29,126,129,27,72],⟨157,true,(4853/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,117,131,5,75],⟨38,true,(170687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,133,61],⟨168,true,(128987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [1,122,133,27,4,44,67],⟨67,true,(34899/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [44,11,135],⟨37,true,(81399/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [29,132,51],⟨159,true,(14153/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [56,18,6,2,119,134,38],⟨568,true,(111313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [68,49,27,23,66,125],⟨347,false,(26449/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,6,8,true⟩) [70,51,29,132,134,138,55],⟨678,true,(25861/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,5,false⟩) [72,54,29,27,126,137],⟨157,true,(1518/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [72,54,29,27,25,138,52],⟨578,true,(132197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [81,140,45,44,139,78],⟨346,false,(14891/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,5,false⟩) [82,55,46,45,128,25,137],⟨156,true,(175099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,130,142,51],⟨567,true,(15753/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [42,21,144],⟨135,true,(361099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [29,141,51],⟨159,true,(17697/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,145],⟨357,true,(39003/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [44,45,140],⟨378,true,(72361/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [29,144,147,27,72],⟨157,true,(48619/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,136,149,5,75],⟨38,true,(170773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,151,61],⟨168,true,(32253/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [1,140,151,27,4,44,67],⟨67,true,(17457/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [44,11,153],⟨37,true,(40707/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [29,150,51],⟨159,true,(141619/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [56,18,6,2,119,152,38],⟨568,true,(27829/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [68,49,27,23,66,143],⟨347,false,(105793/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,6,8,true⟩) [70,51,29,150,152,156,55],⟨678,true,(103449/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,1,5,false⟩) [72,54,29,27,144,155],⟨157,true,(12157/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [72,54,29,27,25,156,52],⟨578,true,(66099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [81,158,45,44,157,78],⟨346,false,(37227/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,5,false⟩) [82,55,46,45,146,25,155],⟨156,true,(175163/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,148,160,51],⟨567,true,(126043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [29,159,51],⟨159,true,(35407/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,163],⟨357,true,(312043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [44,45,158],⟨378,true,(289449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [29,162,164,27,72],⟨157,true,(48637/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,154,166,5,75],⟨38,true,(170783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,168,61],⟨168,true,(25803/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 8)) [1,158,168,27,4,44,67],⟨67,true,(139661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [44,11,170],⟨37,true,(325661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [45,21,169],⟨138,true,(63003/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,8,true⟩) [56,18,6,2,168,172,33],⟨358,true,(32259/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [68,49,27,23,66,161],⟨347,false,(423171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,6,8,true⟩) [70,51,29,167,169,156,55],⟨678,true,(2069/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,165,160,51],⟨567,true,(25209/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,176],⟨357,true,(62409/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [44,45,175],⟨378,true,(5789/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [33,171,178,5,75],⟨38,true,(5337/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [55,1,30,11,28,179,61],⟨168,true,(16127/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [45,21,180],⟨138,true,(39377/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,5,7,true⟩) [82,55,46,45,177,160,51],⟨567,true,(63023/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [42,44,182],⟨357,true,(156023/500000)⟩⟩]

def recordsRootpmmpmmmpmpmpp : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 98

theorem recordsRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : RecordsHold A recordsRootpmmpmmmpmpmpp := by
  have hsigns := signsRootpmmpmmmpmpmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpmpp_sound S hp) (ancestorsRootpmmpmmmpmpmpp_sound S hp) seedsRootpmmpmmmpmpmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmmmpmpmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmmmpmpmpp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmmmpmpmpp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmmmpmpmpp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpp stepsRootpmmpmmmpmpmpp 98) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmmmpmpmpp.drop 96).take 2) (by decide +kernel)
  exact h4

def factorsRootpmmpmmmpmpmpp : List PhysicalFactor := [
   ⟨.quadArea (0,2,8,1) true (.original (.scalar 56)) [5] 8 0 4 19,[((-28911747/1000000000),[]),((-497027/1000000),[0,1]),((497027/1000000),[0,10]),((9671190683/12500000000),[1,11])]⟩,
   ⟨.quadArea (8,9,0,2) false (.original (.scalar 64)) [5] 15 40 8 9,[((-1794151547811/50000000000000),[]),((98882127321/100000000000),[1,11]),((-45625423067/100000000000),[1,13]),((45625423067/100000000000),[10,13]),((-45625423067/100000000000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,72,54,29,27,0,108,9⟩,[((-11427216801/250000000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((109569/250000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (4,5,8) true 83,[((692228073837/1000000000000),[]),((-1),[3,5]),(1,[3,11]),(1,[4]),((-1),[4,11]),(1,[5,10]),((-1),[10])]⟩,
   ⟨.endpoint (1,4,8) false 69,[((5270749661/6250000000),[]),((-1),[0,3]),(1,[0,10]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 33,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,8) false 34,[((-60101/500000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,7,9) false 39,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 36,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,5,9) false 37,[((-123477/1000000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (3,4,6) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 178,[((-5789/20000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 48,[((-279/1000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,5,6) false 42,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 44,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,8) true 45,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 50,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 181,[((-39377/125000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 21,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 23,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 24,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 29,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 27,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 28,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 108,[((-286979/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 10,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) true 11,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,5,6) true 13,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) false 51,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (5,6,8) false 156,[((-27829/250000),[]),((-1),[4,7]),(1,[4,11]),(1,[5,6]),((-1),[5,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (6,7,9) false 54,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 55,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,2) true false (.original (.scalar 74)),[((-48471/100000),[0]),((-53829/100000),[0,1]),((1023/1000),[0,3]),((1023/1000),[1]),((-48471/100000),[1,2])]⟩,
   ⟨.pentagon (2,4,9,7,5) true true (.original (.scalar 97)),[((115197/250000),[1]),((140553/250000),[1,5]),((-1023/1000),[1,9]),((-140553/250000),[3,5]),((1023/1000),[3,9]),((140553/250000),[4]),((-1023/1000),[8])]⟩,
   ⟨.pentagon (5,2,8,6,9) true false (.original (.scalar 94)),[((1023/1000),[1,7]),((-1023/1000),[1,13]),((-424789/1000000),[4,7]),((424789/1000000),[4,13]),((424789/1000000),[5,6]),((-424789/1000000),[5,12]),((598211/1000000),[6,13]),((-598211/1000000),[7,12])]⟩,
   ⟨.pentagon (5,2,8,6,9) true true (.original (.scalar 103)),[((-6631/12500),[1,5]),((1023/1000),[1,7]),((-12313/25000),[1,13]),((-1023/1000),[4,7]),((12313/25000),[4,13]),((1023/1000),[5,6]),((-12313/25000),[5,12])]⟩,
   ⟨.pentagon (9,7,5,2,6) true true (.original (.scalar 102)),[((-1023/1000),[1,9]),((1023/1000),[1,13]),((465497/1000000),[6,9]),((-465497/1000000),[6,13]),((-465497/1000000),[7,8]),((465497/1000000),[7,12]),((-557503/1000000),[8,13]),((557503/1000000),[9,12])]⟩,
   ⟨.pentagon (1,2,8,6,9) true true (.original (.scalar 72)),[((-109569/250000),[0,1]),((1023/1000),[0,6]),((-146181/250000),[0,12]),((1023/1000),[1,7]),((-146181/250000),[1,13])]⟩,
   ⟨.pentagon (5,2,8,6,1) true false (.original (.scalar 65)),[((-1023/1000),[0,1]),((541053761051/1000000000000),[0,4]),((481946238949/1000000000000),[0,6]),((1023/1000),[1,7]),((-541053761051/1000000000000),[4,7]),((541053761051/1000000000000),[5,6])]⟩,
   ⟨.pentagon (2,6,7,1,5) true true (.original (.scalar 65)),[((-1023/1000),[0,1]),((1023/1000),[0,6]),((541053761051/1000000000000),[1,5]),((481946238949/1000000000000),[1,7]),((541053761051/1000000000000),[4,7]),((-541053761051/1000000000000),[5,6])]⟩,
   ⟨.pentagon (8,6,7,1,5) true false (.original (.scalar 84)),[((-462997690527/1000000000000),[0,4]),((1023/1000),[0,6]),((-560002309473/1000000000000),[0,10]),((1023/1000),[4,7]),((-560002309473/1000000000000),[4,11]),((-1023/1000),[5,6]),((560002309473/1000000000000),[5,10])]⟩,
   ⟨.pentagon (4,7,0,2,3) true false (.original (.scalar 174)),[((-599829/1000000),[]),((599829/1000000),[1]),((423171/1000000),[1,2]),((-1023/1000),[1,9]),((599829/1000000),[2,3]),((-1023/1000),[2,8]),((1023/1000),[9])]⟩,
   ⟨.pentagon (6,7,1,0,5) true true (.original (.scalar 62)),[((-628316668093/1000000000000),[4,7]),((628316668093/1000000000000),[4,9]),((628316668093/1000000000000),[5,6]),((-628316668093/1000000000000),[5,8]),((394683331907/1000000000000),[6,9]),((-394683331907/1000000000000),[7,8])]⟩,
   ⟨.pentagon (0,6,4,9,1) true true (.original (.scalar 57)),[((-3889392193/6250000000),[0,6]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.relation (.quad (0,2,3,6) [5] false) true,[((-449/1000),[]),(1,[1,2]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,8,6) [5] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (0,5,3,4) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,6,3,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[2,6]),((-1),[2,12]),((-1),[7]),(1,[13])]⟩,
   ⟨.relation (.quad (1,8,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,10]),(1,[0,12]),(1,[2,10]),((-1),[2,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,9,7,8) [6] false) true,[((-449/1000),[]),(1,[2,10]),((-1),[2,12]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.spread (0,2,3,7) 5 6 2 7 false (1457/250),[((-135501/250000),[]),(1,[1,2]),(1,[1,5]),((-1),[1,7]),((-1),[2,8]),(1,[4,9]),((-1),[5,8]),((-1),[6,9]),(1,[7,8]),(1,[9])]⟩,
   ⟨.quadSupport (3,1,0,2) true (.original (.contact 0)) [5,6] (.opposite [5] [5] 12),[((-279/250),[0]),(1,[0,0]),((279/250),[0,1])]⟩,
   ⟨.quadSupport (5,8,3,7) true (.original (.scalar 85)) [6] (.opposite [6] [6] 12),[((267452745513/500000000000),[2,4]),((-279/250),[2,8]),((290547254487/500000000000),[2,10]),((-267452745513/500000000000),[4,11]),((-267452745513/500000000000),[5]),((267452745513/500000000000),[5,10]),((279/250),[8,11]),((279/250),[9]),((-279/250),[9,10]),((-290547254487/500000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,6,9) [7] true (.opposite [7] [] (149/20)),(1,8,9),(1,6,8),(1,6,9),true,false,true,(13857/20000),30,71⟩,[((-30033602151939/200000000000000),[]),((-8277/20000),[0,6]),((-24877319541/200000000000),[0,10]),((107647319541/200000000000),[0,12]),((-279/1000),[6,11]),((13857/20000),[6,13]),((279/1000),[7,10]),((-13857/20000),[7,12]),((-30922680459/200000000000),[10,13]),((30922680459/200000000000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,8,6) [7] true (.standard 0),(1,6,9),(1,8,9),(6,8,9),true,true,false,(2697/5000),28,73⟩,[((-46328559876423/250000000000000),[]),((-31202185937/250000000000),[0,6]),((-279/1000),[0,10]),((100952185937/250000000000),[0,12]),((-2697/5000),[6,11]),((166052185937/250000000000),[6,13]),((2697/5000),[7,10]),((-166052185937/250000000000),[7,12]),((-651/2500),[10,13]),((651/2500),[11,12])]⟩]

def polynomialsRootpmmpmmmpmpmpp : List Polynomial := factorsRootpmmpmmmpmpmpp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : ∀ p ∈ polynomialsRootpmmpmmmpmpmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmpmpp_sound S hp) (signsRootpmmpmmmpmpmpp_sound S hp) (recordsRootpmmpmmmpmpmpp_sound S hp)
  decide +kernel

def midRootpmmpmmmpmpmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmpmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((105913/250000),(171459/200000)),((4079/12500),(70387/100000)),((3022/15625),(218281/500000)),((264487/500000),(833703/1000000)),((356243/500000),1),((105749/1000000),(11131/25000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpmpmpp : List Cut := [
   ⟨14,11,false,(303219/500000)⟩,
   ⟨20,11,false,(70593/125000)⟩,
   ⟨29,7,true,(4079/12500)⟩,
   ⟨13,11,false,(65113/125000)⟩,
   ⟨57,11,false,(11131/25000)⟩,
   ⟨66,6,true,(420443/1000000)⟩,
   ⟨67,6,true,(105913/250000)⟩,
   ⟨2,9,true,(477241/1000000)⟩,
   ⟨33,8,false,(445903/1000000)⟩,
   ⟨25,9,true,(129193/250000)⟩,
   ⟨22,9,false,(834977/1000000)⟩,
   ⟨33,8,false,(438761/1000000)⟩,
   ⟨25,9,true,(263051/500000)⟩,
   ⟨22,9,false,(417/500)⟩,
   ⟨33,8,false,(109269/250000)⟩,
   ⟨25,9,true,(528303/1000000)⟩,
   ⟨22,9,false,(83377/100000)⟩,
   ⟨33,8,false,(218339/500000)⟩,
   ⟨25,9,true,(528823/1000000)⟩,
   ⟨22,9,false,(166743/200000)⟩,
   ⟨33,8,false,(54573/125000)⟩,
   ⟨25,9,true,(264473/500000)⟩,
   ⟨22,9,false,(833703/1000000)⟩,
   ⟨33,8,false,(218281/500000)⟩,
   ⟨25,9,true,(264487/500000)⟩]

theorem midRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : midRootpmmpmmmpmpmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmpmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmpmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmpmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : boxRootpmmpmmmpmpmpp.Holds x := by
  have hb := midRootpmmpmmmpmpmpp_sound S hp
  have hf := factorsRootpmmpmmmpmpmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((105913/250000),(171459/200000)),((4079/12500),(70387/100000)),((3022/15625),(218281/500000)),((264487/500000),(833703/1000000)),((356243/500000),1),((105749/1000000),(11131/25000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpmpmpp.drop 0).take 25) (by decide +kernel)
  exact b0

def combinationRootpmmpmmmpmpmpp : Combination := ⟨[.coordinate 11 true,.physical 38,.coordinate 10 false,.coordinate 13 false,.coordinate 12 false,.coordinate 0 true,.physical 37,.coordinate 8 true,.coordinate 3 false,.coordinate 9 false,.coordinate 7 false,.coordinate 2 true,.coordinate 3 true,.coordinate 5 true,.coordinate 0 false,.coordinate 1 false,.coordinate 7 true,.coordinate 12 true,.coordinate 4 false,.physical 39,.coordinate 8 false,.coordinate 4 true,.coordinate 2 false,.coordinate 6 true,.coordinate 9 true,.coordinate 10 true,.coordinate 13 true,.coordinate 6 false,.coordinate 5 false,.coordinate 11 false,.physical 27,.physical 7,.coordinate 1 true,.physical 8,.physical 14,.physical 4,.physical 23,.physical 28,.physical 10,.physical 19,.physical 17,.physical 12,.physical 26,.physical 13,.physical 18,.physical 24,.physical 22,.physical 9,.physical 21,.physical 30,.physical 33,.physical 25,.physical 15,.physical 31,.physical 3,.physical 11,.physical 32,.physical 34,.physical 36,.physical 16,.physical 35,.physical 64,.physical 0,.physical 52,.physical 63,.physical 53,.physical 54,.physical 1,.physical 55,.physical 56,.physical 57,.physical 58,.physical 59,.physical 60,.physical 61,.physical 65,.physical 62,.physical 5,.physical 6,.physical 40,.physical 51,.physical 50,.physical 49,.physical 47,.physical 46,.physical 45,.physical 48,.physical 41,.physical 44,.physical 42,.physical 43],
   [(9,[0,1]),
    (5,[2,3]),
    (7,[1,4]),
    (3,[5,5,6]),
    (7,[1,5,7]),
    (38,[0,4,5]),
    (8,[5,8,9]),
    (3,[4,5,8]),
    (5,[1,5,8]),
    (44,[4,5,10]),
    (24,[4,5,9]),
    (33,[2,3,5]),
    (6,[1,2,5]),
    (11,[1,4,5]),
    (11,[2,11,12]),
    (1,[11,13,14]),
    (7,[11,13,15]),
    (10,[11,14,16]),
    (5,[2,7,11]),
    (16,[0,4,11]),
    (26,[2,11,17]),
    (1,[9,11,18]),
    (13,[2,11,18]),
    (2,[6,10,11]),
    (7,[2,2,11]),
    (1,[4,11,19]),
    (6,[1,4,11]),
    (9,[6,11,19]),
    (1,[12,13,20]),
    (13,[3,12,16]),
    (4,[0,1,12]),
    (4,[3,12,20]),
    (9,[3,9,12]),
    (4,[0,2,21]),
    (6,[6,14,21]),
    (7,[1,14,21]),
    (24,[19,20,21]),
    (3,[3,9,21]),
    (7,[1,9,21]),
    (3,[3,19,21]),
    (1,[13,16,20]),
    (21,[9,13,17]),
    (4,[2,13,15]),
    (7,[2,13,22]),
    (5,[6,13,22]),
    (18,[3,13,20]),
    (4,[2,2,13]),
    (14,[1,2,13]),
    (4,[0,3,23]),
    (6,[0,19,23]),
    (5,[2,3,23]),
    (15,[4,19,23]),
    (3,[3,19,23]),
    (14,[6,19,23]),
    (5,[1,19,23]),
    (5,[2,16,17]),
    (6,[3,15,16]),
    (1,[9,16,18]),
    (11,[2,3,16]),
    (15,[6,16,19]),
    (3,[0,7,15]),
    (7,[0,4,7]),
    (2,[2,3,7]),
    (2,[3,7,19]),
    (4,[1,7,19]),
    (3,[4,19,24]),
    (5,[6,25,26]),
    (9,[6,22,25]),
    (10,[10,19,25]),
    (2,[6,10,25]),
    (1,[1,10,25]),
    (14,[4,19,25]),
    (1,[19,19,25]),
    (31,[0,14,27]),
    (13,[0,15,22]),
    (8,[0,15,28]),
    (7,[0,15,27]),
    (7,[0,2,15]),
    (3,[0,8,27]),
    (34,[0,1,18]),
    (9,[0,4,10]),
    (4,[0,2,4]),
    (1,[2,14,17]),
    (1,[8,9,17]),
    (5,[2,9,17]),
    (1,[6,8,26]),
    (12,[6,9,26]),
    (5,[6,26,29]),
    (1,[14,14,18]),
    (1,[8,14,27]),
    (1,[10,14,18]),
    (11,[14,18,20]),
    (7,[9,14,18]),
    (7,[2,14,18]),
    (11,[9,14,27]),
    (20,[3,14,27]),
    (30,[2,10,14]),
    (16,[3,14,20]),
    (1,[6,14,20]),
    (10,[3,15,18]),
    (10,[3,15,28]),
    (3,[6,10,15]),
    (2,[1,3,15]),
    (1,[1,22,28]),
    (3,[9,22,27]),
    (10,[1,10,22]),
    (3,[6,20,22]),
    (5,[6,22,29]),
    (7,[8,9,18]),
    (1,[6,8,10]),
    (3,[8,9,19]),
    (19,[4,8,19]),
    (24,[4,18,19]),
    (2,[6,20,28]),
    (13,[6,9,28]),
    (4,[4,19,28]),
    (8,[1,4,28]),
    (17,[3,27,29]),
    (26,[4,19,20]),
    (4,[19,19,20]),
    (4,[2,2,3]),
    (3,[4,6,29]),
    (10,[21,30]),
    (30,[15,30]),
    (22,[4,30]),
    (6,[1,30]),
    (1,[5,31]),
    (10,[31,32]),
    (5,[12,31]),
    (12,[17,31]),
    (20,[26,31]),
    (9,[18,31]),
    (23,[28,31]),
    (2,[27,31]),
    (39,[10,31]),
    (3,[20,31]),
    (13,[19,31]),
    (5,[19,33]),
    (6,[13,34]),
    (1,[1,35]),
    (95,[7,36]),
    (1,[25,36]),
    (34,[32,37]),
    (8,[24,37]),
    (59,[2,37]),
    (33,[29,37]),
    (51,[38]),
    (14,[5,38]),
    (36,[32,38]),
    (24,[26,38]),
    (2,[20,38]),
    (4,[2,38]),
    (8,[11,39]),
    (11,[7,39]),
    (9,[14,39]),
    (2,[8,39]),
    (2,[9,39]),
    (48,[29,39]),
    (19,[4,39]),
    (1,[6,39]),
    (7,[7,40]),
    (9,[2,40]),
    (1,[3,40]),
    (8,[14,41]),
    (3,[9,41]),
    (3,[6,42]),
    (5,[13,43]),
    (13,[28,44]),
    (29,[45]),
    (11,[5,45]),
    (11,[32,45]),
    (13,[16,45]),
    (6,[25,45]),
    (2,[18,45]),
    (12,[28,45]),
    (7,[27,45]),
    (37,[46]),
    (11,[5,46]),
    (100,[23,46]),
    (17,[26,46]),
    (10,[18,46]),
    (3,[10,46]),
    (2,[14,47]),
    (15,[7,48]),
    (14,[14,48]),
    (7,[8,48]),
    (3,[29,48]),
    (5,[4,48]),
    (22,[23,49]),
    (10,[7,49]),
    (19,[4,49]),
    (45,[50]),
    (10,[32,50]),
    (19,[16,50]),
    (2,[25,50]),
    (8,[14,50]),
    (3,[22,50]),
    (5,[29,50]),
    (45,[51]),
    (15,[5,51]),
    (10,[32,51]),
    (96,[12,51]),
    (34,[21,51]),
    (8,[23,51]),
    (6,[25,51]),
    (14,[26,51]),
    (1,[28,51]),
    (21,[4,51]),
    (27,[52]),
    (3,[25,52]),
    (9,[26,52]),
    (1,[14,52]),
    (13,[53]),
    (6,[12,53]),
    (23,[21,53]),
    (21,[26,53]),
    (32,[14,53]),
    (3,[9,53]),
    (25,[29,53]),
    (6,[3,54]),
    (1,[14,55]),
    (12,[24,56]),
    (16,[0,56]),
    (7,[19,56]),
    (5,[9,57]),
    (31,[58]),
    (41,[5,58]),
    (4,[32,58]),
    (16,[11,58]),
    (3,[12,58]),
    (7,[7,58]),
    (5,[24,58]),
    (5,[2,58]),
    (22,[59]),
    (7,[32,59]),
    (34,[21,59]),
    (8,[23,59]),
    (6,[25,59]),
    (18,[26,59]),
    (14,[4,59]),
    (1,[6,60]),
    (2,[6,61]),
    (7,[1,62]),
    (2,[2,63]),
    (4,[19,64]),
    (3,[6,64]),
    (7,[7,65]),
    (3,[2,66]),
    (5,[1,67]),
    (8,[1,68]),
    (16,[4,69]),
    (9,[11,70]),
    (2,[8,71]),
    (35,[18,71]),
    (8,[27,71]),
    (3,[11,72]),
    (7,[18,72]),
    (12,[27,72]),
    (1,[6,72]),
    (5,[11,73]),
    (5,[25,73]),
    (100,[20,73]),
    (1,[6,73]),
    (5,[13,74]),
    (13,[16,74]),
    (2,[25,74]),
    (5,[3,75]),
    (2,[18,76]),
    (7,[4,77]),
    (7,[1,77]),
    (27,[10,78]),
    (16,[3,79]),
    (7,[1,80]),
    (5,[3,81]),
    (8,[3,82]),
    (7,[3,83]),
    (3,[3,84]),
    (1,[0,85]),
    (10,[3,86]),
    (4,[3,87]),
    (39,[13,88]),
    (37,[0,89]),
    (14,[19,89]),
    (3,[2,90]),
    (1,[19,90])]⟩

theorem terminalRootpmmpmmmpmpmpp_checked : combinationRootpmmpmmmpmpmpp.check polynomialsRootpmmpmmmpmpmpp boxRootpmmpmmmpmpmpp = true := by decide +kernel

theorem caseRootpmmpmmmpmpmpp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpp) : False :=
  Combination.false_of_check (boxRootpmmpmmmpmpmpp_sound S hp) (factorsRootpmmpmmmpmpmpp_sound S hp) terminalRootpmmpmmmpmpmpp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
