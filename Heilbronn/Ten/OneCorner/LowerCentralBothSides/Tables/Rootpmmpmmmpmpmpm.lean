module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmmmpmpmp

/-! Exact signed and affine deductions for rootpmmpmmmpmpmpm. -/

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

def pathRootpmmpmmmpmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) false,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,6) true,Bracket.fact (0,4,6) false,Bracket.fact (0,4,7) true,Bracket.fact (6,7,8) false]

def inputRootpmmpmmmpmpmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : inputRootpmmpmmmpmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmmmpmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))) (boxRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmmmpmpmpm : List SignStep := [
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
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (6,7,4) false⟩,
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
   .extreme 2 8 true ⟨(4,6,7),[],8,Bracket.fact (4,6,8) true⟩,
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
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,9) false),
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (1,8,6) false⟩ true (166052185937/250000000000) .box]

def tableRootpmmpmmmpmpmpm : List SFact := conclusions (initial ++ pathRootpmmpmmmpmpmpm) traceRootpmmpmmmpmpmpm

theorem signsRootpmmpmmmpmpmpm_checked :
    replaySigns inputRootpmmpmmmpmpmpm (initial ++ pathRootpmmpmmmpmpmpm) traceRootpmmpmmmpmpmpm = some tableRootpmmpmmmpmpmpm := by decide +kernel

theorem signsRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : AllHold (SFact.Holds V) tableRootpmmpmmmpmpmpm :=
  S.stage_signs hp (inputRootpmmpmmmpmpmpm_sound S hp) signsRootpmmpmmmpmpmpm_checked

def seedsRootpmmpmmmpmpmpm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(310879/1000000)⟩ 0,(310879/1000000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(144079/500000)⟩ 1,(144079/500000)),
   (.floor (0,1,5) false,(119327924339/1000000000000)),
   (.floor (0,1,6) false,(197857977161/1000000000000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(310879/1000000)⟩ 2,(310879/1000000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,3,4) true [6],(279/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 4,(444837/1000000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨68,true,(82227/500000)⟩ 5,(82227/500000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(170401/1000000)⟩ 6,(170401/1000000)),
   (.floor (1,3,4) true,(12024046171/100000000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 7,(37697/250000)),
   (.ancestor ⟨139,true,(68769/500000)⟩ 8,(68769/500000)),
   (.ancestor ⟨146,true,(146883/500000)⟩ 9,(146883/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(11249/31250)⟩ 10,(11249/31250)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(160489/1000000)⟩ 11,(160489/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 12,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 13,(123477/1000000)),
   (.ancestor ⟨267,true,(107887/1000000)⟩ 14,(107887/1000000)),
   (.ancestor ⟨268,true,(99363/1000000)⟩ 15,(99363/1000000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 16,(119711/1000000)),
   (.ancestor ⟨467,true,(53883/500000)⟩ 17,(53883/500000)),
   (.ancestor ⟨469,true,(52211/500000)⟩ 18,(52211/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 19,(59437/500000)),
   (.ancestor ⟨567,true,(58219/500000)⟩ 20,(58219/500000)),
   (.cost (5,6,8) false [],(93/1000)),
   (.ancestor ⟨569,true,(36783/250000)⟩ 21,(36783/250000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,7) true .box,(367212392767/500000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,8) true .box,(4730537757/6250000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.ancestor ⟨135,false,(386091/500000)⟩ 22,(386091/500000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.ancestor ⟨157,false,(74379/250000)⟩ 23,(74379/250000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,4,8) false .box,(53829/100000)),
   (.cap (2,7,8) false .box,(153541975401/250000000000)),
   (.cap (2,8,9) true .box,(47296437/62500000)),
   (.cap (3,4,6) true .box,(414413154243/1000000000000)),
   (.cap (3,4,8) true .box,(225606406887/500000000000)),
   (.cap (3,5,7) false .box,(607208666103/1000000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000)),
   (.ancestor ⟨478,false,(16433/25000)⟩ 24,(16433/25000))]

def ancestorsRootpmmpmmmpmpmpm : Array Endpoint := #[
   ⟨12,true,(310879/1000000)⟩,
   ⟨14,true,(144079/500000)⟩,
   ⟨23,true,(310879/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨68,true,(82227/500000)⟩,
   ⟨126,true,(170401/1000000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(68769/500000)⟩,
   ⟨146,true,(146883/500000)⟩,
   ⟨148,true,(11249/31250)⟩,
   ⟨156,true,(160489/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨267,true,(107887/1000000)⟩,
   ⟨268,true,(99363/1000000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨467,true,(53883/500000)⟩,
   ⟨469,true,(52211/500000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨567,true,(58219/500000)⟩,
   ⟨569,true,(36783/250000)⟩,
   ⟨135,false,(386091/500000)⟩,
   ⟨157,false,(74379/250000)⟩,
   ⟨478,false,(16433/25000)⟩]

theorem seedsRootpmmpmmmpmpmpm_checked :
    (seedsRootpmmpmmmpmpmpm.all (fun (b,v) => b.check inputRootpmmpmmmpmpmpm tableRootpmmpmmmpmpmpm ancestorsRootpmmpmmmpmpmpm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue0 :
    recordAt recordsRootpmmpmmmpmpmp 0 = (⟨12,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue1 :
    recordAt recordsRootpmmpmmmpmpmp 31 = (⟨14,true,(144079/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue2 :
    recordAt recordsRootpmmpmmmpmpmp 2 = (⟨23,true,(310879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue3 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue4 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue5 :
    recordAt recordsRootpmmpmmmpmpmp 5 = (⟨68,true,(82227/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue6 :
    recordAt recordsRootpmmpmmmpmpmp 6 = (⟨126,true,(170401/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue7 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue8 :
    recordAt recordsRootpmmpmmmpmpmp 9 = (⟨139,true,(68769/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue9 :
    recordAt recordsRootpmmpmmmpmpmp 10 = (⟨146,true,(146883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue10 :
    recordAt recordsRootpmmpmmmpmpmp 12 = (⟨148,true,(11249/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue11 :
    recordAt recordsRootpmmpmmmpmpmp 13 = (⟨156,true,(160489/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue12 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue13 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue14 :
    recordAt recordsRootpmmpmmmpmpmp 16 = (⟨267,true,(107887/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue15 :
    recordAt recordsRootpmmpmmmpmpmp 17 = (⟨268,true,(99363/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue16 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue17 :
    recordAt recordsRootpmmpmmmpmpmp 19 = (⟨467,true,(53883/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue18 :
    recordAt recordsRootpmmpmmmpmpmp 20 = (⟨469,true,(52211/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue19 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue20 :
    recordAt recordsRootpmmpmmmpmpmp 21 = (⟨567,true,(58219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue21 :
    recordAt recordsRootpmmpmmmpmpmp 22 = (⟨569,true,(36783/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue22 :
    recordAt recordsRootpmmpmmmpmpmp 27 = (⟨135,false,(386091/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue23 :
    recordAt recordsRootpmmpmmmpmpmp 28 = (⟨157,false,(74379/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmmmpmpmpmValue24 :
    recordAt recordsRootpmmpmmmpmpmp 30 = (⟨478,false,(16433/25000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : RecordsHold A ancestorsRootpmmpmmmpmpmpm := by
  intro i hi
  have h : i < 25 := hi
  interval_cases i
  · change (⟨12,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue0 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 0)
  · change (⟨14,true,(144079/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue1 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 31)
  · change (⟨23,true,(310879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue2 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 2)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 124)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 143)
  · change (⟨68,true,(82227/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue5 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 5)
  · change (⟨126,true,(170401/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue6 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 6)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(68769/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue8 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 9)
  · change (⟨146,true,(146883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue9 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 10)
  · change (⟨148,true,(11249/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue10 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 12)
  · change (⟨156,true,(160489/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue11 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 13)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue13 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 132)
  · change (⟨267,true,(107887/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue14 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 16)
  · change (⟨268,true,(99363/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue15 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 17)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 138)
  · change (⟨467,true,(53883/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue17 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 19)
  · change (⟨469,true,(52211/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue18 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 20)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue19 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 140)
  · change (⟨567,true,(58219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue20 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 21)
  · change (⟨569,true,(36783/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue21 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 22)
  · change (⟨135,false,(386091/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue22 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 27)
  · change (⟨157,false,(74379/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue23 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 28)
  · change (⟨478,false,(16433/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmmmpmpmpmValue24 ▸ (S.area_record (recordsRootpmmpmmmpmpmp_sound S (scope_sound (earlier := pathRootpmmpmmmpmpmp) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp)) 30)

def stepsRootpmmpmmmpmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,8) 6)) [33,4,19],⟨18,true,(455311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,8) 6)) [65,33,19],⟨16,false,(311153/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [44,23,33],⟨128,true,(90691/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [57,58,61],⟨578,true,(151219/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [21,32,23,28,80],⟨127,true,(98341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,5,8,9⟩)) [35,60,36,96,82],⟨789,true,(123609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 8)) [23,15,33,7,95,14,64],⟨268,true,(20319/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [27,15,33,12,29,14,64],⟨468,true,(59963/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,16,37,14,34,15,64],⟨689,true,(25253/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 1 2 4)) [0,54,8,34,2,45,73],⟨69,true,(213861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [100,17,19],⟨48,true,(18869/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [99,23,33],⟨128,true,(91249/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [46,97,36],⟨129,true,(284341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,98],⟨189,true,(309609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,101],⟨589,true,(366397/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,9) true) [34,79],⟨136,true,(142073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,103,29,39],⟨458,true,(35987/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,108,14,4,66,79],⟨169,false,(432621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,0,2,true⟩) [65,33,19,4,63,68],⟨26,false,(306181/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,0,9,false⟩) [65,33,19,4,6,71],⟨69,false,(682067/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,1,2,true⟩) [65,33,19,4,0,74],⟨126,false,(502527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,4,false⟩) [65,33,19,4,12,24,47],⟨346,true,(58877/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,16,26,52],⟨369,true,(39353/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [111,40,18,9,5,97,32],⟨157,true,(47601/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,8,false⟩) [77,49,31,108,104,38,41],⟨268,true,(62879/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [80,53,32,28,76,88],⟨347,false,(429727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,116,29,109,56],⟨478,true,(17699/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,116,106,107],⟨789,true,(130023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [110,62,36,32,22,40,42],⟨257,true,(99551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,2,true⟩) [86,61,117,43,67,68],⟨26,false,(283991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,5,7,true⟩) [87,101,45,117,121,96,60],⟨567,true,(119831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [114,14,17],⟨34,true,(151877/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [115,14,102],⟨39,true,(464273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [119,28,35],⟨148,true,(36299/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [36,116,60],⟨159,true,(140601/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,120],⟨189,true,(316023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [43,117,61],⟨278,true,(65329/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,115,59],⟨359,true,(49693/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [123,58,61],⟨578,true,(305831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,127,130,30,79],⟨459,true,(125727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,107,128,60,83],⟨789,true,(131257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [45,1,34,7,105,14,70],⟨126,true,(17063/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [27,15,33,124,126,14,64],⟨468,true,(122863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,125,128,14,34,15,64],⟨689,true,(132233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 6 9)) [10,36,45,5,11,32,112],⟨127,true,(5229/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,128,45,93,11,33,74],⟨69,true,(54961/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [27,60,32,132,28,59,83],⟨467,true,(21797/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [115,14,138],⟨39,true,(29391/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [135,17,19],⟨48,true,(380317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [117,134,33],⟨128,true,(97347/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [46,137,36],⟨129,true,(14529/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [139,28,32],⟨146,true,(58997/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,133],⟨189,true,(317257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,136],⟨589,true,(74473/200000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [127,110],⟨156,true,(162283/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [144,76],⟨136,true,(17761/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,141,126,39],⟨458,true,(45163/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,148,14,4,66,79],⟨169,false,(21631/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,140,26,52],⟨369,true,(160099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [122,40,18,9,5,137,32],⟨157,true,(19279/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,136,138,19,124,47,48],⟨346,true,(121183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [77,49,147,148,77],⟨136,false,(516899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,8,false⟩) [77,49,147,148,142,38,41],⟨268,true,(16087/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [83,60,36,152,134,40,45],⟨267,true,(107931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,152,126,149,56],⟨478,true,(17771/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,152,145,146],⟨789,true,(66321/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,5,7,true⟩) [87,136,45,155,121,131,60],⟨567,true,(1203/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [90,159,50,49,38,41,129],⟨268,true,(25757/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [153,14,17],⟨34,true,(307183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [151,14,138],⟨39,true,(472943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [157,28,35],⟨148,true,(36371/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [36,152,60],⟨159,true,(56479/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,158],⟨189,true,(159321/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [156,160,61],⟨278,true,(82429/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,151,59],⟨359,true,(400231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [159,58,61],⟨578,true,(3063/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,164,167,30,79],⟨459,true,(63223/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,146,165,60,83],⟨789,true,(132909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 9)) [45,1,34,7,143,14,70],⟨126,true,(4281/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [144,15,33,161,163,14,64],⟨468,true,(61759/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,162,165,14,34,15,64],⟨689,true,(133427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 6 9)) [45,3,34,9,143,18,113],⟨59,true,(31873/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,165,45,93,11,33,74],⟨69,true,(22081/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [144,60,32,169,28,59,83],⟨467,true,(54679/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [151,14,175],⟨39,true,(473909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [172,17,19],⟨48,true,(95243/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [160,171,33],⟨128,true,(15721/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [176,28,32],⟨146,true,(147679/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,170],⟨189,true,(318909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,173],⟨589,true,(373559/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [164,150],⟨156,true,(40743/250000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [180,76],⟨136,true,(35567/250000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [34,154],⟨139,true,(138027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,178,163,39],⟨458,true,(180817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,184,14,4,66,79],⟨169,false,(432599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,177,185,52],⟨369,true,(160577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [69,42,174,9,64,72,185],⟨135,false,(77213/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,173,175,19,161,47,48],⟨346,true,(1219/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [189,49,183,184,189],⟨136,false,(258079/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,8,false⟩) [189,49,183,184,179,38,41],⟨268,true,(8071/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,2,6,false⟩) [83,60,36,152,171,40,45],⟨267,true,(6753/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,152,163,186,56],⟨478,true,(4447/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,152,181,182],⟨789,true,(13319/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,5,false⟩) [187,62,36,32,3,18,174],⟨57,true,(4243/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,2,true⟩) [86,61,192,193,67,68],⟨26,false,(5679/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,4,8,false⟩) [86,61,192,193,85,92],⟨468,false,(523657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,5,7,true⟩) [87,173,45,192,121,168,60],⟨567,true,(7523/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [90,199,50,49,38,41,166],⟨268,true,(25851/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [197,40,9],⟨56,false,(3819/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [190,14,17],⟨34,true,(3079/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [188,14,175],⟨39,true,(474387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [194,28,35],⟨148,true,(9097/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,195],⟨189,true,(31919/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [193,200,61],⟨278,true,(330303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,188,59],⟨359,true,(400709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [199,58,61],⟨578,true,(4787/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,164,207,30,79],⟨459,true,(63267/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,182,205,60,83],⟨789,true,(33311/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [180,15,33,202,204,14,64],⟨468,true,(123679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,203,205,14,34,15,64],⟨689,true,(133637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,205,45,93,11,33,74],⟨69,true,(55253/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [180,60,32,209,28,59,83],⟨467,true,(54723/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [188,14,213],⟨39,true,(474589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [211,17,19],⟨48,true,(381133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [214,28,32],⟨146,true,(147723/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,210],⟨189,true,(79811/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,212],⟨589,true,(373769/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [164,187],⟨156,true,(162977/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [217,76],⟨136,true,(142311/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [34,191],⟨139,true,(138229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,216,204,39],⟨458,true,(180857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,221,14,4,66,79],⟨169,false,(216297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,215,222,52],⟨369,true,(80343/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,7,true⟩) [197,40,18,9,5,137,32],⟨157,true,(24099/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [69,42,174,9,64,72,222],⟨135,false,(772109/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,212,213,19,202,47,48],⟨346,true,(122043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [227,49,220,221,227],⟨136,false,(129033/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [80,214,32,28,0,8,10],⟨27,true,(156631/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,226,204,223,56],⟨478,true,(556/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,226,218,219],⟨789,true,(66647/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [224,62,36,32,22,40,42],⟨257,true,(3111/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,5,7,true⟩) [87,212,45,200,233,208,60],⟨567,true,(60189/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [90,234,50,49,38,41,206],⟨268,true,(25869/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [228,14,17],⟨34,true,(308043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [225,14,213],⟨39,true,(237349/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [231,28,35],⟨148,true,(4549/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,9) 7)) [36,226,60],⟨159,true,(70599/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,232],⟨189,true,(159647/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [193,235,61],⟨278,true,(330393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,225,59],⟨359,true,(200409/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [234,58,61],⟨578,true,(153189/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,239,242,30,79],⟨459,true,(25311/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,219,240,60,83],⟨789,true,(16663/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [217,15,33,236,238,14,64],⟨468,true,(61857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,237,240,14,34,15,64],⟨689,true,(133681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 7)) [10,35,193,93,230,33,74],⟨67,true,(137769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,240,45,93,11,33,74],⟨69,true,(4421/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [217,60,32,244,28,59,83],⟨467,true,(109467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [50,14,248],⟨37,true,(323769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [225,14,249],⟨39,true,(29671/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [246,17,19],⟨48,true,(23823/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [250,28,32],⟨146,true,(295467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,245],⟨189,true,(39913/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,247],⟨589,true,(373813/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [239,224],⟨156,true,(162979/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [254,76],⟨136,true,(142321/1000000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [34,229],⟨139,true,(34559/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,253,238,39],⟨458,true,(90433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,258,14,4,66,79],⟨169,false,(432593/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,252,259,52],⟨369,true,(160703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,1,3,false⟩) [69,42,174,9,64,72,259],⟨135,false,(193027/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,247,249,19,236,47,48],⟨346,true,(15259/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,1,3,false⟩) [263,49,257,258,263],⟨136,false,(516129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [80,250,32,28,0,8,10],⟨27,true,(313263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,226,238,260,56],⟨478,true,(17793/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,226,255,256],⟨789,true,(66657/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,9),6,5,7,true⟩) [87,247,45,235,233,243,60],⟨567,true,(6019/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [90,269,50,49,38,41,241],⟨268,true,(129359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [264,14,17],⟨34,true,(38509/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [262,14,249],⟨39,true,(474753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [270,171,33],⟨128,true,(393599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [267,28,35],⟨148,true,(36393/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,268],⟨189,true,(159657/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [193,270,61],⟨278,true,(330407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [49,50,269],⟨357,true,(15319/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,262,59],⟨359,true,(80167/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,239,278,30,79],⟨459,true,(63279/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,256,275,60,83],⟨789,true,(33329/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [254,15,33,271,274,14,64],⟨468,true,(61861/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,272,275,14,34,15,64],⟨689,true,(133689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 3 6)) [7,33,14,273,10,25,65],⟨236,true,(12229/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,275,45,93,11,33,74],⟨69,true,(221057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [254,60,32,279,28,59,83],⟨467,true,(3421/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [262,14,284],⟨39,true,(11869/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,8))) [281,17,19],⟨48,true,(47647/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [285,28,32],⟨146,true,(18467/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,280],⟨189,true,(79829/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [58,59,282],⟨589,true,(373821/1000000)⟩⟩,
   ⟨.support (.pentagon (1,5,2,6,9) true) [239,261],⟨156,true,(8149/50000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [34,265],⟨139,true,(138237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [63,22,9,3,287,274,39],⟨458,true,(45217/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,286,292,52],⟨369,true,(80353/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,282,284,19,271,47,48],⟨346,true,(122077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,4,8,true⟩) [83,60,36,226,274,293,56],⟨478,true,(44483/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,8,9,false⟩) [83,60,36,226,289,290],⟨789,true,(66659/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [90,269,50,49,38,41,276],⟨268,true,(129361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [295,14,17],⟨34,true,(308077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [294,14,284],⟨39,true,(474763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,8) 6)) [298,171,33],⟨128,true,(393601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [296,28,35],⟨148,true,(90983/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [35,36,297],⟨189,true,(159659/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [49,294,59],⟨359,true,(200419/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,3,4,5⟩)) [48,239,304,30,79],⟨459,true,(126559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,5,7,8⟩)) [36,290,303,60,83],⟨789,true,(133319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,300,303,14,34,15,64],⟨689,true,(13369/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 2 6 9)) [10,303,45,93,11,33,74],⟨69,true,(221059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 6 7)) [288,60,32,305,28,59,83],⟨467,true,(109473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [294,14,308],⟨39,true,(94953/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [309,28,32],⟨146,true,(295473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,306],⟨189,true,(319319/1000000)⟩⟩,
   ⟨.support (.pentagon (1,6,8,3,4) true) [311,76],⟨136,true,(35581/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [64,313,14,4,66,79],⟨169,false,(27037/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),6,3,9,false⟩) [65,33,19,4,310,292,52],⟨369,true,(160707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [197,40,18,9,2,21,311],⟨145,true,(317777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,307,308,19,299,47,48],⟨346,true,(61039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,9),7,1,6,true⟩) [83,60,36,226,291,314],⟨167,false,(117417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,9,true⟩) [314,62,36,32,75,45],⟨279,false,(17683/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [317,14,17],⟨34,true,(154039/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [315,14,308],⟨39,true,(237383/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [283,45,315],⟨239,true,(375997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [33,321,312,14,34,15,64],⟨689,true,(133691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),6,3,4,false⟩) [71,323,308,19,320,47,48],⟨346,true,(122079/1000000)⟩⟩]

def recordsRootpmmpmmmpmpmpm : Array Endpoint := recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 232

private theorem areaRootpmmpmmmpmpmpmSlice0 :
    runArea tableRootpmmpmmmpmpmpm (seedRecords seedsRootpmmpmmmpmpmpm) ((stepsRootpmmpmmmpmpmpm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 20) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice1 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 20) ((stepsRootpmmpmmmpmpmpm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 40) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice2 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 40) ((stepsRootpmmpmmmpmpmpm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 60) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice3 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 60) ((stepsRootpmmpmmmpmpmpm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 80) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice4 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 80) ((stepsRootpmmpmmmpmpmpm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 100) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice5 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 100) ((stepsRootpmmpmmmpmpmpm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 120) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice6 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 120) ((stepsRootpmmpmmmpmpmpm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 140) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice7 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 140) ((stepsRootpmmpmmmpmpmpm.drop 140).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 160) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice8 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 160) ((stepsRootpmmpmmmpmpmpm.drop 160).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 180) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice9 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 180) ((stepsRootpmmpmmmpmpmpm.drop 180).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 200) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice10 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 200) ((stepsRootpmmpmmmpmpmpm.drop 200).take 20) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 220) := by decide +kernel

private theorem areaRootpmmpmmmpmpmpmSlice11 :
    runArea tableRootpmmpmmmpmpmpm (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 220) ((stepsRootpmmpmmmpmpmpm.drop 220).take 12) =
      some (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 232) := by decide +kernel

theorem recordsRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : RecordsHold A recordsRootpmmpmmmpmpmpm := by
  have hsigns := signsRootpmmpmmmpmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmmmpmpmpm_sound S hp) (ancestorsRootpmmpmmmpmpmpm_sound S hp) seedsRootpmmpmmmpmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 20) :=
    S.run_area hsigns hbase areaRootpmmpmmmpmpmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 40) :=
    S.run_area hsigns h0 areaRootpmmpmmmpmpmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 60) :=
    S.run_area hsigns h1 areaRootpmmpmmmpmpmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 80) :=
    S.run_area hsigns h2 areaRootpmmpmmmpmpmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 100) :=
    S.run_area hsigns h3 areaRootpmmpmmmpmpmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 120) :=
    S.run_area hsigns h4 areaRootpmmpmmmpmpmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 140) :=
    S.run_area hsigns h5 areaRootpmmpmmmpmpmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 160) :=
    S.run_area hsigns h6 areaRootpmmpmmmpmpmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 180) :=
    S.run_area hsigns h7 areaRootpmmpmmmpmpmpmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 200) :=
    S.run_area hsigns h8 areaRootpmmpmmmpmpmpmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 220) :=
    S.run_area hsigns h9 areaRootpmmpmmmpmpmpmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmmmpmpmpm stepsRootpmmpmmmpmpmpm 232) :=
    S.run_area hsigns h10 areaRootpmmpmmmpmpmpmSlice11
  exact h11

def factorsRootpmmpmmmpmpmpm : List PhysicalFactor := [
   ⟨.quadArea (0,2,6,1) true (.original (.scalar 63)) [5] 10 0 4 171,[((-847030000226241/25000000000000000),[]),((-482119/1000000),[0,1]),((482119/1000000),[0,6]),((9671190683/12500000000),[1,7])]⟩,
   ⟨.quadArea (1,0,6,4) false (.original (.scalar 94)) [7] 4 2 311 17,[((-27478989/1000000000),[]),((311153/500000),[0,3]),((-493330977161/1000000000000),[0,6]),((-493330977161/1000000000000),[3,7]),((493330977161/1000000000000),[6])]⟩,
   ⟨.quadArea (0,2,3,6) true (.original (.scalar 197)) [5] 7 10 14 283,[((-1137297/100000000),[]),((5679/10000),[1,2]),((-449/1000),[1,7]),((-449/1000),[2,6]),((449/1000),[7])]⟩,
   ⟨.quadArea (0,2,6,7) true (.original (.scalar 67)) [5] 10 266 248 193,[((-930354057/62500000000),[]),((367212392767/500000000000),[1,7]),((-449/1000),[1,9]),((449/1000),[6,9]),((-449/1000),[7,8])]⟩,
   ⟨.quadArea (3,1,2,8) true (.original (.scalar 78)) [6] 20 25 38 301,[((-36604893/1000000000),[]),((10562476341/50000000000),[0]),((-387005143757/500000000000),[0,1]),((281380380347/500000000000),[0,10]),((10562476341/50000000000),[1,2]),((281380380347/500000000000),[1,11])]⟩,
   ⟨.quadArea (5,4,9,1) false (.original (.scalar 91)) [7] 305 316 239 30,[((-6565707/250000000),[]),((24290882623/100000000000),[0,3]),((-69190882623/100000000000),[0,4]),((449/1000),[0,12]),((-24290882623/100000000000),[3,5]),((24290882623/100000000000),[4]),((449/1000),[4,13]),((-449/1000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,314,62,36,32,0,10,11⟩,[((-5356521/125000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((27037/62500),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,7,9) false 319,[((17683/50000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (3,4,6) true 88,[((-585586845757/1000000000000),[]),(1,[2,3]),((-1),[2,6]),((-1),[3,7]),(1,[6]),(1,[7])]⟩,
   ⟨.endpoint (1,3,4) true 76,[((-2936004339/6250000000),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 38,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 46,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,6) false 40,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 193,[((-6753/62500),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 45,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 47,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 49,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 51,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 55,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 22,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,7) false 28,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 30,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 36,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 32,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) true 33,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 34,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,5) true 9,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 10,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,6) true 14,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,4) false 2,[((-144079/500000),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,8) false 93,[((-455311/1000000),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,5,6) true 18,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) false 60,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 59,[((-36783/250000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (7,6,8,3,4) true true (.original (.scalar 118)),[((1023/1000),[2,6]),((-1023/1000),[2,8]),((593273/1000000),[3,7]),((-593273/1000000),[3,9]),((-593273/1000000),[6]),((-429727/1000000),[6,9]),((-1023/1000),[7]),((429727/1000000),[7,8]),((593273/1000000),[8]),((1023/1000),[9])]⟩,
   ⟨.pentagon (1,5,2,6,9) true false (.original (.scalar 83)),[((107896863497/200000000000),[0,6]),((-107896863497/200000000000),[0,12]),((1023/1000),[4,7]),((-1023/1000),[4,13]),((-1023/1000),[5,6]),((1023/1000),[5,12]),((96703136503/200000000000),[6,13]),((-96703136503/200000000000),[7,12])]⟩,
   ⟨.pentagon (4,9,1,6,8) true true (.original (.scalar 198)),[((-1023/1000),[3,7]),((499343/1000000),[3,11]),((523657/1000000),[3,13]),((1023/1000),[6]),((-1023/1000),[6,13]),((1023/1000),[7,12]),((-499343/1000000),[10]),((499343/1000000),[10,13]),((-499343/1000000),[11,12]),((-523657/1000000),[12])]⟩,
   ⟨.pentagon (1,0,2,6,7) true true (.original (.scalar 318)),[((1023/1000),[0,6]),((-394083/500000),[0,8])]⟩,
   ⟨.pentagon (4,1,0,8,3) true true (.original (.scalar 89)),[((-285893593113/500000000000),[]),((285893593113/500000000000),[0]),((225606406887/500000000000),[0,3]),((-1023/1000),[0,10]),((285893593113/500000000000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.pentagon (4,9,1,0,5) true false (.original (.scalar 91)),[((33109117377/100000000000),[3,5]),((-33109117377/100000000000),[4]),((1023/1000),[4,13]),((-1023/1000),[5,12])]⟩,
   ⟨.pentagon (6,7,1,0,5) true true (.original (.scalar 201)),[((-6411/10000),[4,7]),((6411/10000),[4,9]),((6411/10000),[5,6]),((-6411/10000),[5,8]),((3819/10000),[6,9]),((-3819/10000),[7,8])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,8,6) [5] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,8,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),(1,[4,11]),((-1),[5,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (1,6,8,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,11]),((-1),[7,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.spread (0,2,3,1) 5 6 0 3 false (1457/250),[((-135501/250000),[]),(1,[0]),(1,[1,2]),(1,[2,4]),((-1),[2,6]),((-1),[5]),(1,[7])]⟩,
   ⟨.quadSupport (2,4,1,0) false (.affine 1) [5,7] (.opposite [5] [7] 12),[((279/250),[0,1]),((-279/250),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.quadSupport (6,1,0,2) false (.original (.scalar 94)) [5] (.opposite [5] [5] 12),[((246847/500000),[0,1]),((-246847/500000),[0,6]),((311153/500000),[1,7])]⟩,
   ⟨.quadSupport (0,6,4,1) true (.original (.scalar 94)) [7] (.opposite [7] [7] 12),[((279/250),[0,3]),((-279/250),[0,6]),((-311153/500000),[3,7]),((311153/500000),[6])]⟩,
   ⟨.quadSupport (5,3,7,0) false (.original (.scalar 90)) [6] (.opposite [] [6] (149/20)),[((-85641333897/1000000000000),[2,4]),((13857/20000),[4,9]),((85641333897/1000000000000),[5]),((-13857/20000),[5,8])]⟩,
   ⟨.quadSupport (3,1,2,8) true (.original (.scalar 78)) [6] (.opposite [] [6] (149/20)),[((40580143757/500000000000),[0]),((-387005143757/500000000000),[0,1]),((13857/20000),[0,10]),((40580143757/500000000000),[1,2]),((13857/20000),[1,11])]⟩,
   ⟨.quadSupport (9,1,2,3) true (.original (.scalar 79)) [6,7] (.opposite [6] [6] 12),[((279/250),[0]),((-125516067937/250000000000),[0,1]),((-153483932063/250000000000),[0,12]),((279/250),[1,2]),((-153483932063/250000000000),[1,13])]⟩,
   ⟨.quadSupport (6,3,4,1) false (.original (.scalar 88)) [7] (.opposite [7] [] (149/20)),[((-278436845757/1000000000000),[0]),((13857/20000),[0,3]),((-414413154243/1000000000000),[0,6]),((-278436845757/1000000000000),[2,6]),((-13857/20000),[3,7]),((13857/20000),[6]),((278436845757/1000000000000),[7])]⟩,
   ⟨.quadSupport (5,4,9,1) false (.original (.scalar 91)) [7] (.opposite [7] [] (149/20)),[((-94117377/100000000000),[0,3]),((-69190882623/100000000000),[0,4]),((13857/20000),[0,12]),((94117377/100000000000),[3,5]),((-94117377/100000000000),[4]),((13857/20000),[4,13]),((-13857/20000),[5,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),143,113⟩,[((-7301214783/50000000000),[]),((-100257/1000000),[0,1]),((-40227/100000),[0,6]),((502527/1000000),[0,12]),((14529/50000),[1,7]),((-190323/1000000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),34,75⟩,[((-182882568390651/1000000000000000),[]),((-279/1000),[0,1]),((-116093076669/1000000000000),[0,6]),((395093076669/1000000000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((655493076669/1000000000000),[6,13]),((-655493076669/1000000000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,4,1,6) [7] true (.opposite [] [7] (149/20)),(4,6,8),(1,4,8),(1,6,8),true,false,true,(13857/20000),198,302⟩,[((-47643884831/250000000000),[]),((523657/1000000),[0,3]),((-13857/20000),[0,6]),((169193/1000000),[0,10]),((-164459/500000),[3,7]),((-194739/1000000),[3,11]),((164459/500000),[6]),((90983/250000),[6,11]),((-90983/250000),[7,10]),((194739/1000000),[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,8) [7] true (.standard 0),(1,4,8),(1,4,6),(4,6,8),false,false,true,(2697/5000),81,311⟩,[((-1557364214584653/6250000000000000),[]),((3746205911/6250000000),[0,3]),((-5270749661/6250000000),[0,6]),((243927/1000000),[0,10]),((-1899499661/6250000000),[3,7]),((-295473/1000000),[3,11]),((1899499661/6250000000),[6]),((2697/5000),[6,11]),((-2697/5000),[7,10]),((295473/1000000),[10])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,6,8) [7] true (.standard 0),(1,8,9),(1,6,9),(6,8,9),true,true,true,(2697/5000),84,34⟩,[((-46328559876423/250000000000000),[]),((-166052185937/250000000000),[0,6]),((651/2500),[0,10]),((100952185937/250000000000),[0,12]),((2697/5000),[6,11]),((31202185937/250000000000),[6,13]),((-2697/5000),[7,10]),((-31202185937/250000000000),[7,12]),((279/1000),[10,13]),((-279/1000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,6,0) true,(0,2,8),(0,2,6),(2,6,8),true,true,false,(1023/1000),68,10⟩,[((-5859/50000),[]),((-603/1000),[1,7]),((279/1000),[1,11]),((-1023/1000),[6,11]),((1023/1000),[7,10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (1,5,2,6,9) true,(1,5,9),(1,6,9),(1,5,6),true,true,true,(1023/1000),83,34⟩,[((-26980175084337/200000000000000),[]),((-279/1000),[0,4]),((107896863497/200000000000),[0,6]),((-52096863497/200000000000),[0,12]),((1023/1000),[4,7]),((-93/125),[4,13]),((-1023/1000),[5,6]),((93/125),[5,12]),((96703136503/200000000000),[6,13]),((-96703136503/200000000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (1,6,8,3,4) true,(1,4,6),(1,3,4),(1,3,6),false,true,false,(1023/1000),311,76⟩,[((867510010057347/6250000000000000),[]),((727527/1000000),[0]),((-1233048089/6250000000),[0,3]),((-3313995661/6250000000),[0,6]),((-295473/1000000),[2,3]),((1023/1000),[2,6]),((3079754339/6250000000),[3,7]),((-3079754339/6250000000),[6]),((-1023/1000),[7])]⟩]

def polynomialsRootpmmpmmmpmpmpm : List Polynomial := factorsRootpmmpmmmpmpmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : ∀ p ∈ polynomialsRootpmmpmmmpmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmmmpmpmpm_sound S hp) (signsRootpmmpmmmpmpmpm_sound S hp) (recordsRootpmmpmmmpmpmpm_sound S hp)
  decide +kernel

def midRootpmmpmmmpmpmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(435751/1000000)),((374587/1000000),(171459/200000)),((317247/1000000),(70387/100000)),((3022/15625),(223423/500000)),((236009/500000),(417553/500000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmpmmmpmpmpm : Box := [((528203/1000000),(10997/12500)),((469897/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((229493/1000000),(617011/1000000)),((105749/1000000),(430903/1000000)),((102277/250000),(171459/200000)),((317247/1000000),(296873/500000)),((3022/15625),(220943/500000)),((499501/1000000),(83443/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmpmmmpmpmpm : List Cut := [
   ⟨25,7,false,(21471/31250)⟩,
   ⟨61,6,true,(385929/1000000)⟩,
   ⟨63,7,false,(170931/250000)⟩,
   ⟨64,7,false,(681979/1000000)⟩,
   ⟨50,5,false,(216837/500000)⟩,
   ⟨51,7,false,(76901/125000)⟩,
   ⟨65,7,false,(598739/1000000)⟩,
   ⟨6,9,true,(118513/250000)⟩,
   ⟨28,1,true,(465979/1000000)⟩,
   ⟨33,8,false,(446479/1000000)⟩,
   ⟨48,6,true,(49303/125000)⟩,
   ⟨62,6,true,(407001/1000000)⟩,
   ⟨65,7,false,(594197/1000000)⟩,
   ⟨28,1,true,(469541/1000000)⟩,
   ⟨21,9,false,(52191/62500)⟩,
   ⟨24,9,true,(98237/200000)⟩,
   ⟨32,4,true,(228947/1000000)⟩,
   ⟨62,6,true,(102229/250000)⟩,
   ⟨50,5,false,(215663/500000)⟩,
   ⟨65,7,false,(74223/125000)⟩,
   ⟨28,1,true,(469867/1000000)⟩,
   ⟨33,8,false,(55423/125000)⟩,
   ⟨24,9,true,(248631/500000)⟩,
   ⟨32,4,true,(229447/1000000)⟩,
   ⟨62,6,true,(102273/250000)⟩,
   ⟨50,5,false,(430939/1000000)⟩,
   ⟨65,7,false,(296873/500000)⟩,
   ⟨28,1,true,(469897/1000000)⟩,
   ⟨21,9,false,(104329/125000)⟩,
   ⟨33,8,false,(221143/500000)⟩,
   ⟨24,9,true,(498937/1000000)⟩,
   ⟨32,4,true,(229493/1000000)⟩,
   ⟨62,6,true,(102277/250000)⟩,
   ⟨50,5,false,(430903/1000000)⟩,
   ⟨21,9,false,(417241/500000)⟩,
   ⟨33,8,false,(441983/1000000)⟩,
   ⟨24,9,true,(62421/125000)⟩,
   ⟨21,9,false,(834441/1000000)⟩,
   ⟨33,8,false,(88381/200000)⟩,
   ⟨24,9,true,(19979/40000)⟩,
   ⟨21,9,false,(83443/100000)⟩,
   ⟨33,8,false,(220943/500000)⟩,
   ⟨24,9,true,(499501/1000000)⟩]

theorem midRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : midRootpmmpmmmpmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmmmpmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmmmpmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmmmpmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmmmpmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : boxRootpmmpmmmpmpmpm.Holds x := by
  have hb := midRootpmmpmmmpmpmpm_sound S hp
  have hf := factorsRootpmmpmmmpmpmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((469897/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((229493/1000000),(617011/1000000)),((105749/1000000),(430939/1000000)),((102273/250000),(171459/200000)),((317247/1000000),(296873/500000)),((3022/15625),(221143/500000)),((498937/1000000),(104329/125000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmmmpmpmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(10997/12500)),((469897/1000000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((229493/1000000),(617011/1000000)),((105749/1000000),(430903/1000000)),((102277/250000),(171459/200000)),((317247/1000000),(296873/500000)),((3022/15625),(220943/500000)),((499501/1000000),(83443/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmmmpmpmpm.drop 32).take 11) (by decide +kernel)
  exact b1

def combinationRootpmmpmmmpmpmpm : Combination := ⟨[.physical 37,.physical 35,.coordinate 0 true,.coordinate 3 true,.coordinate 13 false,.coordinate 4 true,.coordinate 6 true,.physical 36,.coordinate 7 true,.coordinate 10 false,.coordinate 13 true,.coordinate 0 false,.coordinate 7 false,.coordinate 12 false,.coordinate 1 true,.coordinate 2 true,.coordinate 4 false,.coordinate 6 false,.coordinate 8 true,.coordinate 12 true,.coordinate 1 false,.coordinate 8 false,.coordinate 9 false,.coordinate 5 true,.coordinate 11 true,.coordinate 3 false,.coordinate 5 false,.coordinate 11 false,.physical 31,.physical 30,.physical 11,.physical 16,.physical 9,.physical 22,.physical 27,.physical 20,.physical 28,.coordinate 9 true,.physical 18,.physical 8,.physical 26,.physical 19,.physical 23,.coordinate 10 true,.physical 21,.physical 15,.physical 12,.physical 7,.physical 33,.physical 24,.physical 17,.physical 29,.physical 32,.physical 13,.physical 34,.physical 14,.physical 25,.physical 52,.physical 53,.physical 45,.physical 0,.physical 54,.physical 55,.physical 1,.physical 2,.physical 46,.physical 3,.physical 47,.physical 56,.physical 57,.physical 4,.physical 58,.physical 59,.physical 60,.physical 5,.physical 49,.physical 51,.physical 66,.physical 67,.physical 68,.physical 10,.physical 42,.physical 41,.physical 43,.physical 44,.physical 39,.physical 40,.physical 38],
   [(16,[0,1]),
    (2,[2,3,4]),
    (6,[0,2,5]),
    (8,[1,2,6]),
    (13,[2,6,7]),
    (15,[2,8,9]),
    (5,[1,2,10]),
    (7,[2,9,11]),
    (52,[1,2,12]),
    (3,[0,2,13]),
    (11,[2,7,13]),
    (2,[0,5,14]),
    (1,[15,15,16]),
    (1,[15,15,17]),
    (7,[11,15,18]),
    (23,[11,15,19]),
    (6,[9,11,15]),
    (3,[9,15,20]),
    (3,[3,4,8]),
    (2,[3,4,21]),
    (1,[5,7,12]),
    (3,[5,7,22]),
    (11,[0,5,13]),
    (1,[0,0,5]),
    (8,[7,20,23]),
    (7,[4,6,18]),
    (15,[6,7,24]),
    (4,[4,6,19]),
    (11,[4,6,11]),
    (1,[4,6,20]),
    (4,[4,6,25]),
    (2,[0,0,6]),
    (3,[8,18,20]),
    (34,[7,8,18]),
    (14,[7,8,19]),
    (4,[8,20,22]),
    (12,[4,8,20]),
    (10,[7,8,20]),
    (7,[7,8,9]),
    (2,[4,18,20]),
    (3,[4,7,18]),
    (2,[4,19,20]),
    (2,[4,7,19]),
    (3,[0,1,10]),
    (4,[1,7,10]),
    (4,[11,11,20]),
    (7,[11,11,16]),
    (6,[11,11,21]),
    (1,[4,11,20]),
    (9,[11,16,22]),
    (2,[9,11,12]),
    (2,[7,9,11]),
    (3,[7,22,25]),
    (3,[4,7,16]),
    (11,[1,4,26]),
    (4,[1,12,21]),
    (6,[1,12,22]),
    (10,[1,12,27]),
    (5,[12,13,13]),
    (5,[7,12,13]),
    (2,[1,28]),
    (12,[4,29]),
    (7,[6,30]),
    (14,[31]),
    (6,[11,31]),
    (11,[9,32]),
    (6,[15,33]),
    (5,[18,33]),
    (4,[17,33]),
    (41,[12,33]),
    (4,[27,33]),
    (11,[34]),
    (3,[19,34]),
    (6,[20,34]),
    (1,[17,34]),
    (1,[12,34]),
    (18,[21,34]),
    (1,[7,34]),
    (2,[14,35]),
    (2,[18,35]),
    (32,[10,35]),
    (1,[12,35]),
    (13,[13,35]),
    (5,[15,36]),
    (29,[18,36]),
    (18,[36,37]),
    (10,[27,36]),
    (8,[7,36]),
    (8,[14,38]),
    (1,[4,39]),
    (14,[15,40]),
    (60,[11,40]),
    (2,[16,40]),
    (6,[12,41]),
    (2,[7,41]),
    (43,[42]),
    (2,[14,42]),
    (15,[3,42]),
    (4,[6,42]),
    (33,[8,42]),
    (1,[42,43]),
    (31,[10,42]),
    (9,[11,42]),
    (12,[26,42]),
    (2,[2,44]),
    (18,[6,44]),
    (15,[13,44]),
    (2,[7,44]),
    (20,[45]),
    (65,[2,45]),
    (5,[18,45]),
    (4,[19,45]),
    (8,[26,45]),
    (5,[0,45]),
    (4,[7,45]),
    (21,[23,46]),
    (1,[9,47]),
    (30,[48]),
    (3,[14,48]),
    (2,[6,48]),
    (8,[8,48]),
    (31,[10,48]),
    (12,[11,48]),
    (39,[49]),
    (4,[15,49]),
    (18,[3,49]),
    (2,[5,49]),
    (1,[43,49]),
    (2,[19,49]),
    (32,[10,49]),
    (7,[2,50]),
    (2,[14,50]),
    (1,[10,50]),
    (11,[13,50]),
    (22,[51]),
    (2,[15,51]),
    (6,[18,51]),
    (4,[37,51]),
    (13,[43,51]),
    (30,[19,51]),
    (25,[10,51]),
    (33,[11,51]),
    (16,[20,51]),
    (2,[18,52]),
    (12,[37,52]),
    (13,[19,53]),
    (8,[10,53]),
    (7,[11,53]),
    (1,[20,53]),
    (28,[22,53]),
    (30,[22,54]),
    (8,[23,55]),
    (8,[56]),
    (3,[43,56]),
    (15,[10,56]),
    (9,[11,56]),
    (9,[25,56]),
    (2,[13,56]),
    (1,[4,57]),
    (1,[4,58]),
    (3,[1,59]),
    (26,[4,60]),
    (7,[9,61]),
    (5,[4,62]),
    (19,[4,63]),
    (14,[9,64]),
    (11,[3,65]),
    (2,[9,66]),
    (1,[67]),
    (3,[43,67]),
    (15,[10,67]),
    (9,[25,67]),
    (2,[13,67]),
    (2,[4,68]),
    (21,[4,69]),
    (4,[9,70]),
    (1,[9,71]),
    (53,[4,72]),
    (9,[4,73]),
    (50,[4,74]),
    (100,[2,75]),
    (23,[21,75]),
    (10,[27,75]),
    (16,[11,76]),
    (8,[77]),
    (3,[78]),
    (46,[79]),
    (2,[2,80]),
    (5,[10,80]),
    (13,[12,80]),
    (1,[7,80]),
    (14,[4,81]),
    (2,[1,82]),
    (2,[4,83]),
    (2,[4,84]),
    (3,[22,85]),
    (3,[7,86]),
    (3,[11,87])]⟩

theorem terminalRootpmmpmmmpmpmpm_checked : combinationRootpmmpmmmpmpmpm.check polynomialsRootpmmpmmmpmpmpm boxRootpmmpmmmpmpmpm = true := by decide +kernel

theorem caseRootpmmpmmmpmpmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmmmpmpmpm) : False :=
  Combination.false_of_check (boxRootpmmpmmmpmpmpm_sound S hp) (factorsRootpmmpmmmpmpmpm_sound S hp) terminalRootpmmpmmmpmpmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
