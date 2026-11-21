module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmppm

/-! Exact signed and affine deductions for rootpmmppmppmp. -/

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

def pathRootpmmppmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) false,Bracket.fact (0,3,6) true]

def inputRootpmmppmppmp : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : inputRootpmmppmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp))) (boxRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmppmp : List SignStep := [
   .box (0,3,7) true (-200046619/10000000000),
   .box (0,4,6) false (-63040132247/500000000000),
   .box (0,6,9) true (-45841347923/250000000000),
   .box (0,7,8) false (-24021210131/250000000000),
   .box (1,4,5) false (-18976337889/500000000000),
   .box (2,3,5) true (769452311/31250000000),
   .box (2,5,6) false (17471561171/250000000000),
   .box (3,5,9) false (-547401857/25000000000),
   .box (4,5,6) true (2147336821/62500000000),
   .box (4,5,8) true (740532571/31250000000),
   .box (4,6,7) false (44809145617/500000000000),
   .extreme 2 8 true ⟨(0,4,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (6,1,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 9 1 true ⟨(2,5,6),[],1,Bracket.fact (5,6,1) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (2,6,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(4,5,6),[],8,Bracket.fact (5,6,8) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (6,9,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 4 9 true ⟨(6,7,8),[],9,Bracket.fact (6,7,9) false⟩,
   .extreme 9 1 true ⟨(6,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(6,7,9),[],2,Bracket.fact (6,7,2) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true)]

def tableRootpmmppmppmp : List SFact := conclusions (initial ++ pathRootpmmppmppmp) traceRootpmmppmppmp

theorem signsRootpmmppmppmp_checked :
    replaySigns inputRootpmmppmppmp (initial ++ pathRootpmmppmppmp) traceRootpmmppmppmp = some tableRootpmmppmppmp := by decide +kernel

theorem signsRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : AllHold (SFact.Holds V) tableRootpmmppmppmp :=
  S.stage_signs hp (inputRootpmmppmppmp_sound S hp) signsRootpmmppmppmp_checked

def seedsRootpmmppmppmp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨27,true,(285971/1000000)⟩ 2,(285971/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(107751939563/250000000000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.floor (0,4,8) false,(203448347591/500000000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨67,true,(6241/20000)⟩ 4,(6241/20000)),
   (.floor (1,2,3) true,(198765377769/500000000000)),
   (.floor (1,2,4) true,(47572349529/125000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(987/5000)⟩ 5,(987/5000)),
   (.floor (1,3,4) true,(81723/500000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨138,true,(341551/1000000)⟩ 6,(341551/1000000)),
   (.ancestor ⟨146,true,(312641/1000000)⟩ 7,(312641/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(67169/200000)⟩ 8,(67169/200000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(132631/1000000)⟩ 9,(132631/1000000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 10,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨234,true,(140849/500000)⟩ 11,(140849/500000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(33491/100000)⟩ 12,(33491/100000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(170827/500000)⟩ 13,(170827/500000)),
   (.ancestor ⟨267,true,(14891/100000)⟩ 14,(14891/100000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 15,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [6],(279/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(290449/1000000)⟩ 16,(290449/1000000)),
   (.ancestor ⟨467,true,(126641/1000000)⟩ 17,(126641/1000000)),
   (.cost (4,6,8) false [],(93/1000)),
   (.ancestor ⟨478,true,(29969/200000)⟩ 18,(29969/200000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨679,true,(47409/500000)⟩ 19,(47409/500000)),
   (.cost (7,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(174955648729/250000000000)),
   (.cap (0,1,3) false .box,(418277/500000)),
   (.cap (0,1,4) false .box,(142248060437/250000000000)),
   (.cap (0,1,8) false .box,(418277/500000)),
   (.cap (0,1,9) false .box,(95254639487/250000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨37,false,(743023/1000000)⟩ 20,(743023/1000000)),
   (.cap (0,3,8) false .box,(362693/500000)),
   (.cap (0,3,9) true .box,(3744709/3906250)),
   (.cap (0,4,8) false .box,(1872099161/1953125000)),
   (.ancestor ⟨78,false,(202337/250000)⟩ 21,(202337/250000)),
   (.ancestor ⟨124,false,(359151/500000)⟩ 22,(359151/500000)),
   (.cap (1,2,9) true .box,(158815015581/250000000000)),
   (.cap (1,3,4) true .box,(289020172443/500000000000)),
   (.cap (1,3,8) false .box,(362693/500000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(548203083441/1000000000000)),
   (.cap (2,3,7) true .box,(5271545031/7812500000)),
   (.cap (3,4,8) true .box,(125420591827/250000000000)),
   (.cap (3,7,8) true .box,(4571019879/7812500000))]

def ancestorsRootpmmppmppmp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨27,true,(285971/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨67,true,(6241/20000)⟩,
   ⟨126,true,(987/5000)⟩,
   ⟨138,true,(341551/1000000)⟩,
   ⟨146,true,(312641/1000000)⟩,
   ⟨148,true,(67169/200000)⟩,
   ⟨156,true,(132631/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨234,true,(140849/500000)⟩,
   ⟨237,true,(33491/100000)⟩,
   ⟨239,true,(170827/500000)⟩,
   ⟨267,true,(14891/100000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨378,true,(290449/1000000)⟩,
   ⟨467,true,(126641/1000000)⟩,
   ⟨478,true,(29969/200000)⟩,
   ⟨679,true,(47409/500000)⟩,
   ⟨37,false,(743023/1000000)⟩,
   ⟨78,false,(202337/250000)⟩,
   ⟨124,false,(359151/500000)⟩]

theorem seedsRootpmmppmppmp_checked :
    (seedsRootpmmppmppmp.all (fun (b,v) => b.check inputRootpmmppmppmp tableRootpmmppmppmp ancestorsRootpmmppmppmp v)) = true := by decide +kernel

private theorem ancestorRootpmmppmppmpValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue2 :
    recordAt recordsRootpmmppmppm 199 = (⟨27,true,(285971/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue4 :
    recordAt recordsRootpmmppmppm 217 = (⟨67,true,(6241/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue5 :
    recordAt recordsRootpmmppmppm 87 = (⟨126,true,(987/5000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue6 :
    recordAt recordsRootpmmppmppm 188 = (⟨138,true,(341551/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue7 :
    recordAt recordsRootpmmppmppm 218 = (⟨146,true,(312641/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue8 :
    recordAt recordsRootpmmppmppm 182 = (⟨148,true,(67169/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue9 :
    recordAt recordsRootpmmppmppm 213 = (⟨156,true,(132631/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue10 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue11 :
    recordAt recordsRootpmmppmppm 189 = (⟨234,true,(140849/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue12 :
    recordAt recordsRootpmmppmppm 227 = (⟨237,true,(33491/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue13 :
    recordAt recordsRootpmmppmppm 231 = (⟨239,true,(170827/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue14 :
    recordAt recordsRootpmmppmppm 225 = (⟨267,true,(14891/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue15 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue16 :
    recordAt recordsRootpmmppmppm 204 = (⟨378,true,(290449/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue17 :
    recordAt recordsRootpmmppmppm 212 = (⟨467,true,(126641/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue18 :
    recordAt recordsRootpmmppmppm 175 = (⟨478,true,(29969/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue19 :
    recordAt recordsRootpmmppmppm 216 = (⟨679,true,(47409/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue20 :
    recordAt recordsRootpmmppmppm 172 = (⟨37,false,(743023/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue21 :
    recordAt recordsRootpmmppmppm 211 = (⟨78,false,(202337/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmpValue22 :
    recordAt recordsRootpmmppmppm 191 = (⟨124,false,(359151/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : RecordsHold A ancestorsRootpmmppmppmp := by
  intro i hi
  have h : i < 23 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 144)
  · change (⟨27,true,(285971/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue2 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 199)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 123)
  · change (⟨67,true,(6241/20000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue4 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 217)
  · change (⟨126,true,(987/5000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue5 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 87)
  · change (⟨138,true,(341551/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue6 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 188)
  · change (⟨146,true,(312641/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue7 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 218)
  · change (⟨148,true,(67169/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue8 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 182)
  · change (⟨156,true,(132631/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue9 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 213)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 131)
  · change (⟨234,true,(140849/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue11 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 189)
  · change (⟨237,true,(33491/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue12 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 227)
  · change (⟨239,true,(170827/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue13 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 231)
  · change (⟨267,true,(14891/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue14 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 225)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 127)
  · change (⟨378,true,(290449/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue16 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 204)
  · change (⟨467,true,(126641/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue17 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 212)
  · change (⟨478,true,(29969/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue18 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 175)
  · change (⟨679,true,(47409/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue19 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 216)
  · change (⟨37,false,(743023/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue20 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 172)
  · change (⟨78,false,(202337/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue21 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 211)
  · change (⟨124,false,(359151/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmpValue22 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmp) (by decide +kernel) hp)) 191)

def stepsRootpmmppmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [56,22,10],⟨16,false,(325277/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [61,46,10],⟨67,false,(557023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [10,2,0,14,75],⟨35,true,(22501/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [77,3,0,15,61],⟨15,true,(25583/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,14,10,15,76],⟨35,true,(32849/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,20,25,71],⟨127,true,(98051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,48,5,72],⟨38,true,(163567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [34,27,45,18,68],⟨249,true,(13319/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,23,8,62],⟨128,true,(23897/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [19,11,29,5,80,79,56],⟨257,true,(110093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [24,81,50,0,26,10,60],⟨168,true,(34119/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,9,82,11,63],⟨247,true,(8391/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [49,81,51,10,50,11,60],⟨678,true,(115181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,24,83,43,69],⟨246,true,(12913/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [5,87,11,40,7,47,72],⟨68,true,(161999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [17,52,34,33,21,41,66],⟨379,true,(54551/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [28,78,14],⟨16,true,(327963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [84,6,15],⟨27,true,(296093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,65],⟨38,false,(700439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,85],⟨138,true,(71319/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,88,43],⟨234,true,(36163/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,87],⟨378,true,(301181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] false)) [57],⟨34,true,(90597/200000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] true)) [56],⟨134,true,(11589/62500)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,9,1) [5,6,7] false)) [59],⟨39,true,(640959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,6,9,1) [5,7] false)) [59],⟨69,true,(362981/1000000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [96,73],⟨478,true,(3837/25000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [95],⟨124,false,(88837/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,78,16,31,39],⟨567,true,(26057/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,4,false⟩) [56,22,10,91,1,60],⟨46,false,(647791/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [56,22,10,91,59,70],⟨169,false,(232291/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [61,46,16,10,99,90],⟨369,true,(2347/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [61,46,16,10,13,45,52],⟨469,true,(26081/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [63,106,100,10,57,68,27],⟨146,false,(64007/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,2,8,false⟩) [63,106,100,10,8,37,42],⟨268,true,(24553/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [102,86,25,80,56,5,60],⟨37,false,(723189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [102,86,25,80,58,8,64],⟨78,false,(797877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,80,24,88,107],⟨467,true,(134107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [108,112,31,25,75,104],⟨67,false,(531899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,2,false⟩) [108,112,31,25,18,20],⟨127,true,(26243/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,53,33,31,83,109,42],⟨278,true,(2127/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,83],⟨126,true,(204391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,36,86,115],⟨267,true,(38473/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,38,82,42],⟨269,true,(78791/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,90,52,54],⟨679,true,(5999/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,103],⟨67,true,(63257/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [41,114,33],⟨129,true,(72743/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [112,25,31],⟨146,true,(320107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [101,25,32],⟨148,true,(8487/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,117,46],⟨237,true,(84973/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,118,106],⟨239,true,(172231/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [79,3,0,15,110],⟨15,true,(107807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,14,10,15,113],⟨35,true,(137603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,116,25,108],⟨127,true,(53121/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,96,5,72],⟨38,true,(41519/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [90,10,46,99,110],⟨369,true,(19291/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,94,8,93],⟨128,true,(10099/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [125,27,45,121,70],⟨249,true,(54421/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [19,11,29,5,128,127,56],⟨257,true,(112167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [122,129,50,0,123,10,60],⟨168,true,(86669/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,132,11,63],⟨247,true,(69023/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [112,129,101,10,50,11,60],⟨678,true,(58691/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 4 6 8)) [50,3,89,25,12,31,104],⟨178,true,(96339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,122,131,43,69],⟨246,true,(52477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [5,136,11,109,92,47,72],⟨68,true,(169269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [17,52,95,33,98,41,102],⟨379,true,(114141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [133,6,15],⟨27,true,(298167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,111],⟨38,false,(86121/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,134],⟨138,true,(179669/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,138,43],⟨234,true,(145477/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [35,118,130],⟨239,true,(347037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,136],⟨378,true,(151691/500000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [146,73],⟨478,true,(77301/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [144],⟨124,false,(354523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,126,120,31,117],⟨567,true,(33013/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [110,46,120,10,99,140],⟨369,true,(97103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [110,46,120,10,13,45,52],⟨469,true,(52317/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [63,150,100,10,57,68,27],⟨146,false,(20481/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [148,135,25,128,56,5,60],⟨37,false,(45171/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [148,135,25,128,58,8,64],⟨78,false,(796851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,128,122,138,151],⟨467,true,(5449/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,6,true⟩) [152,155,31,25,75,104],⟨67,false,(531891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,2,false⟩) [152,155,31,25,18,116],⟨127,true,(106249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,119,33,31,131,109,42],⟨278,true,(108497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,131],⟨126,true,(20779/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,124,135,158],⟨267,true,(156869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,145,132,42],⟨269,true,(8001/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,140,52,54],⟨679,true,(96919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,149],⟨67,true,(79513/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [41,157,33],⟨129,true,(292249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [155,25,31],⟨146,true,(12889/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [147,25,137],⟨148,true,(343941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,160,46],⟨237,true,(342869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,161,150],⟨239,true,(350123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [127,3,0,15,153],⟨15,true,(6797/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [11,14,10,15,156],⟨35,true,(27521/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,159,25,152],⟨127,true,(53433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,146,5,72],⟨38,true,(166591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [140,10,46,99,153],⟨369,true,(24291/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,143,8,142],⟨128,true,(51521/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [168,27,45,164,70],⟨249,true,(110031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [19,11,29,5,171,170,56],⟨257,true,(11227/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [165,172,50,0,166,10,60],⟨168,true,(174421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,175,11,63],⟨247,true,(69453/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [155,172,147,10,50,11,60],⟨678,true,(117993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [167,27,41,98,168,25,148],⟨379,true,(57607/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 4 6 8)) [50,3,139,25,12,31,104],⟨178,true,(97383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,165,174,43,69],⟨246,true,(6593/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [5,179,11,109,141,47,72],⟨68,true,(84849/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [176,6,15],⟨27,true,(29827/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,154],⟨38,false,(343971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,171,33],⟨129,true,(146433/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,177],⟨138,true,(360421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,182,43],⟨234,true,(9109/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [35,161,173],⟨239,true,(43773/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,179],⟨378,true,(303993/1000000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [190,73],⟨478,true,(154913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [188],⟨124,false,(22141/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,169,163,31,160],⟨567,true,(4151/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [153,46,163,10,99,180],⟨369,true,(48651/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [153,46,163,10,13,45,52],⟨469,true,(52321/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [63,194,100,10,57,68,27],⟨146,false,(64003/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [192,178,25,171,56,5,60],⟨37,false,(361301/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [192,178,25,171,58,8,64],⟨78,false,(398291/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,171,165,182,195],⟨467,true,(136619/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,162,33,31,174,109,42],⟨278,true,(108931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,174],⟨126,true,(209081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,167,178,200],⟨267,true,(78927/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,189,175,42],⟨269,true,(20169/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,180,52,54],⟨679,true,(97117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,193],⟨67,true,(19927/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [199,25,31],⟨146,true,(322619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [191,25,181],⟨148,true,(21581/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,202,46],⟨237,true,(171927/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,203,194],⟨239,true,(175827/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [170,3,0,15,197],⟨15,true,(27193/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,201,25,196],⟨127,true,(107101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,190,5,72],⟨38,true,(83367/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [180,10,46,99,197],⟨369,true,(2433/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,187,8,185],⟨128,true,(51671/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [209,27,45,186,70],⟨249,true,(110399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [19,11,29,5,211,170,56],⟨257,true,(112309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [206,212,50,0,207,10,60],⟨168,true,(174697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,215,11,63],⟨247,true,(139173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [199,212,191,10,50,11,60],⟨678,true,(59063/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [208,27,41,98,209,25,192],⟨379,true,(7227/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 4 6 8)) [50,3,183,25,12,31,104],⟨178,true,(19489/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,206,214,43,69],⟨246,true,(105577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [5,219,11,109,184,47,72],⟨68,true,(169743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [216,6,15],⟨27,true,(298309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,198],⟨38,false,(687673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,211,33],⟨129,true,(293101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,217],⟨138,true,(360697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,222,43],⟨234,true,(291577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [35,203,213],⟨239,true,(43959/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,219],⟨378,true,(152063/500000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [230,73],⟨478,true,(154981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [228],⟨124,false,(708423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,210,205,31,202],⟨567,true,(133091/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [197,46,205,10,99,220],⟨369,true,(48687/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,4,9,false⟩) [197,46,205,10,13,45,52],⟨469,true,(26161/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [63,234,100,10,57,68,27],⟨146,false,(512023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [232,218,25,211,56,5,60],⟨37,false,(28903/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [232,218,25,211,58,8,64],⟨78,false,(159303/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,211,206,222,235],⟨467,true,(136691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,204,33,31,214,109,42],⟨278,true,(27249/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,214],⟨126,true,(20927/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,208,218,240],⟨267,true,(158127/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,229,215,42],⟨269,true,(161859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,220,52,54],⟨679,true,(19439/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,233],⟨67,true,(319091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [239,25,31],⟨146,true,(322691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [231,25,221],⟨148,true,(172713/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,242,46],⟨237,true,(344127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,243,234],⟨239,true,(352233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [170,3,0,15,237],⟨15,true,(108777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,241,25,236],⟨127,true,(21427/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,230,5,72],⟨38,true,(33353/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [220,10,46,99,237],⟨369,true,(48689/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,227,8,225],⟨128,true,(5171/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [249,27,45,226,70],⟨249,true,(55269/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [246,252,50,0,247,10,60],⟨168,true,(174737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,255,11,63],⟨247,true,(139273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [239,252,231,10,50,11,60],⟨678,true,(14769/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [248,27,41,98,249,25,232],⟨379,true,(57879/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 4 6 8)) [50,3,223,25,12,31,104],⟨178,true,(97451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,246,254,43,69],⟨246,true,(105597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 7)) [5,258,11,109,224,47,72],⟨68,true,(33951/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,238],⟨38,false,(343803/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,251,33],⟨129,true,(58627/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,256],⟨138,true,(360737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,261,43],⟨234,true,(291597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [35,243,253],⟨239,true,(352237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,258],⟨378,true,(38019/125000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [268,73],⟨478,true,(77497/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [266],⟨124,false,(708403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,250,245,31,242],⟨567,true,(8323/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [237,46,245,10,99,259],⟨369,true,(48697/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [270,257,25,251,56,5,60],⟨37,false,(90321/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [270,257,25,251,58,8,64],⟨78,false,(796493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,251,246,261,235],⟨467,true,(2136/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,244,33,31,254,109,42],⟨278,true,(109013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,254],⟨126,true,(209319/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,248,257,276],⟨267,true,(158207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,267,255,42],⟨269,true,(40513/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,259,52,54],⟨679,true,(48609/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,271],⟨67,true,(4987/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [275,25,31],⟨146,true,(20169/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [269,25,260],⟨148,true,(69089/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,278,46],⟨237,true,(344207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,279,272],⟨239,true,(176223/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [170,3,0,15,273],⟨15,true,(54389/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,277,25,236],⟨127,true,(13393/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,268,5,72],⟨38,true,(166771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,6,7,9⟩)) [259,10,46,99,273],⟨369,true,(19479/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,265,8,263],⟨128,true,(20687/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [285,27,45,264,70],⟨249,true,(110581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [282,288,50,0,283,10,60],⟨168,true,(21843/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,291,11,63],⟨247,true,(27861/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [275,288,269,10,50,11,60],⟨678,true,(118157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [284,27,41,98,285,25,270],⟨379,true,(579/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 4 6 8)) [50,3,262,25,12,31,104],⟨178,true,(97453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,282,290,43,69],⟨246,true,(66/625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [19,6,286],⟨12,true,(147389/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,274],⟨38,false,(21487/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,287,33],⟨129,true,(36643/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,292],⟨138,true,(45093/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,297,43],⟨234,true,(729/2500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [35,279,289],⟨239,true,(352447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,294],⟨378,true,(304157/1000000)⟩⟩,
   ⟨.support (.pentagon (8,7,9,4,3) false) [304,73],⟨478,true,(154997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [302],⟨124,false,(1771/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,286,281,31,278],⟨567,true,(133191/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [273,46,281,10,99,295],⟨369,true,(487/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [306,293,25,287,56,5,60],⟨37,false,(361283/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [306,293,25,287,58,8,64],⟨78,false,(796487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [67,41,33,287,282,297,235],⟨467,true,(136707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,280,33,31,290,109,42],⟨278,true,(13627/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,290],⟨126,true,(209329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,284,293,312],⟨267,true,(158229/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,303,291,42],⟨269,true,(81059/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,295,52,54],⟨679,true,(48613/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [309,170,15],⟨357,false,(491961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,307],⟨67,true,(319191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [311,25,31],⟨146,true,(322707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [305,25,296],⟨148,true,(6909/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,314,46],⟨237,true,(344229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,315,308],⟨239,true,(176259/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,313,25,236],⟨127,true,(53573/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,304,5,72],⟨38,true,(41693/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,301,8,299],⟨128,true,(1293/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [322,27,45,300,70],⟨249,true,(55297/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [319,324,50,0,320,10,60],⟨168,true,(34949/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,326,11,63],⟨247,true,(69657/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 7 8)) [311,324,305,10,50,11,60],⟨678,true,(59079/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [321,27,41,98,322,25,306],⟨379,true,(28953/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [17,50,37,319,325,43,69],⟨246,true,(105601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,8))) [74,11,310],⟨38,false,(343789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,323,33],⟨129,true,(146573/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [47,22,327],⟨138,true,(72149/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [35,331,43],⟨234,true,(291601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [46,47,329],⟨378,true,(152079/500000)⟩⟩,
   ⟨.support (.pentagon (3,8,2,5,7) false) [336,317],⟨358,true,(2467/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [335],⟨124,false,(708399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,286,318,31,314],⟨567,true,(133197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [309,46,318,10,99,330],⟨369,true,(48701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [338,328,25,323,58,8,64],⟨78,false,(398243/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [105,316,33,31,325,109,42],⟨278,true,(54509/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,321,328,342],⟨267,true,(39559/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,322,326,42],⟨269,true,(162139/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,339],⟨67,true,(319197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,343,46],⟨237,true,(86059/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,344,340],⟨239,true,(352541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [37,11,336,5,72],⟨38,true,(166773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,4,334,8,332],⟨128,true,(103441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [347,27,45,333,70],⟨249,true,(110599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 6 8)) [319,348,50,0,320,10,60],⟨168,true,(87373/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [52,5,41,97,350,11,63],⟨247,true,(69659/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 7 1 3 5 8)) [337,3,30,11,334,15,341],⟨135,true,(170939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [346,27,41,98,347,25,338],⟨379,true,(115817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,286,345,31,343],⟨567,true,(133199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,9,false⟩) [309,46,345,10,99,354],⟨369,true,(97403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [156,355,15,14,1,319,25],⟨145,true,(39809/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [73,50,47,43,17,18,349],⟨126,true,(209333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [73,50,47,43,353,357,30],⟨156,true,(13961/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,346,352,342],⟨267,true,(79119/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,347,350,42],⟨269,true,(81073/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [359,286,14],⟨16,true,(85347/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,355],⟨67,true,(319199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,360,46],⟨237,true,(172119/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,361,356],⟨239,true,(352549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [18,31,358,25,236],⟨127,true,(107147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [365,27,45,333,70],⟨249,true,(553/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [19,11,29,5,366,170,56],⟨257,true,(112317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [368,6,15],⟨27,true,(298317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [41,366,33],⟨129,true,(293147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [55,19,6,286,363,31,360],⟨567,true,(333/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,7,false⟩) [156,371,15,14,11,46],⟨357,true,(190057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [73,50,47,43,364,352,342],⟨267,true,(158239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,365,367,42],⟨269,true,(40537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [35,373,46],⟨237,true,(344239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,374,356],⟨239,true,(352551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [376,27,45,370,70],⟨249,true,(110601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,376,377,42],⟨269,true,(162149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,378,356],⟨239,true,(44069/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [73,50,47,43,379,377,42],⟨269,true,(3243/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,380,356],⟨239,true,(352553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 7 9)) [375,27,41,98,381,25,338],⟨379,true,(115819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,7,9,true⟩) [73,50,47,43,382,52,54],⟨679,true,(9723/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [33,31,383],⟨169,true,(28323/100000)⟩⟩]

def recordsRootpmmppmppmp : Array Endpoint := recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 310

private theorem areaRootpmmppmppmpSlice0 :
    runArea tableRootpmmppmppmp (seedRecords seedsRootpmmppmppmp) ((stepsRootpmmppmppmp.drop 0).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 12) := by decide +kernel

private theorem areaRootpmmppmppmpSlice1 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 12) ((stepsRootpmmppmppmp.drop 12).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 24) := by decide +kernel

private theorem areaRootpmmppmppmpSlice2 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 24) ((stepsRootpmmppmppmp.drop 24).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 36) := by decide +kernel

private theorem areaRootpmmppmppmpSlice3 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 36) ((stepsRootpmmppmppmp.drop 36).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 48) := by decide +kernel

private theorem areaRootpmmppmppmpSlice4 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 48) ((stepsRootpmmppmppmp.drop 48).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 60) := by decide +kernel

private theorem areaRootpmmppmppmpSlice5 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 60) ((stepsRootpmmppmppmp.drop 60).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 72) := by decide +kernel

private theorem areaRootpmmppmppmpSlice6 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 72) ((stepsRootpmmppmppmp.drop 72).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 84) := by decide +kernel

private theorem areaRootpmmppmppmpSlice7 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 84) ((stepsRootpmmppmppmp.drop 84).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 96) := by decide +kernel

private theorem areaRootpmmppmppmpSlice8 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 96) ((stepsRootpmmppmppmp.drop 96).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 108) := by decide +kernel

private theorem areaRootpmmppmppmpSlice9 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 108) ((stepsRootpmmppmppmp.drop 108).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 120) := by decide +kernel

private theorem areaRootpmmppmppmpSlice10 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 120) ((stepsRootpmmppmppmp.drop 120).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 132) := by decide +kernel

private theorem areaRootpmmppmppmpSlice11 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 132) ((stepsRootpmmppmppmp.drop 132).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 144) := by decide +kernel

private theorem areaRootpmmppmppmpSlice12 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 144) ((stepsRootpmmppmppmp.drop 144).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 156) := by decide +kernel

private theorem areaRootpmmppmppmpSlice13 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 156) ((stepsRootpmmppmppmp.drop 156).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 168) := by decide +kernel

private theorem areaRootpmmppmppmpSlice14 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 168) ((stepsRootpmmppmppmp.drop 168).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 180) := by decide +kernel

private theorem areaRootpmmppmppmpSlice15 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 180) ((stepsRootpmmppmppmp.drop 180).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 192) := by decide +kernel

private theorem areaRootpmmppmppmpSlice16 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 192) ((stepsRootpmmppmppmp.drop 192).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 204) := by decide +kernel

private theorem areaRootpmmppmppmpSlice17 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 204) ((stepsRootpmmppmppmp.drop 204).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 216) := by decide +kernel

private theorem areaRootpmmppmppmpSlice18 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 216) ((stepsRootpmmppmppmp.drop 216).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 228) := by decide +kernel

private theorem areaRootpmmppmppmpSlice19 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 228) ((stepsRootpmmppmppmp.drop 228).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 240) := by decide +kernel

private theorem areaRootpmmppmppmpSlice20 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 240) ((stepsRootpmmppmppmp.drop 240).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 252) := by decide +kernel

private theorem areaRootpmmppmppmpSlice21 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 252) ((stepsRootpmmppmppmp.drop 252).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 264) := by decide +kernel

private theorem areaRootpmmppmppmpSlice22 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 264) ((stepsRootpmmppmppmp.drop 264).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 276) := by decide +kernel

private theorem areaRootpmmppmppmpSlice23 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 276) ((stepsRootpmmppmppmp.drop 276).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 288) := by decide +kernel

private theorem areaRootpmmppmppmpSlice24 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 288) ((stepsRootpmmppmppmp.drop 288).take 12) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 300) := by decide +kernel

private theorem areaRootpmmppmppmpSlice25 :
    runArea tableRootpmmppmppmp (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 300) ((stepsRootpmmppmppmp.drop 300).take 10) =
      some (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 310) := by decide +kernel

theorem recordsRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : RecordsHold A recordsRootpmmppmppmp := by
  have hsigns := signsRootpmmppmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmppmp_sound S hp) (ancestorsRootpmmppmppmp_sound S hp) seedsRootpmmppmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 12) :=
    S.run_area hsigns hbase areaRootpmmppmppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 24) :=
    S.run_area hsigns h0 areaRootpmmppmppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 36) :=
    S.run_area hsigns h1 areaRootpmmppmppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 48) :=
    S.run_area hsigns h2 areaRootpmmppmppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 60) :=
    S.run_area hsigns h3 areaRootpmmppmppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 72) :=
    S.run_area hsigns h4 areaRootpmmppmppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 84) :=
    S.run_area hsigns h5 areaRootpmmppmppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 96) :=
    S.run_area hsigns h6 areaRootpmmppmppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 108) :=
    S.run_area hsigns h7 areaRootpmmppmppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 120) :=
    S.run_area hsigns h8 areaRootpmmppmppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 132) :=
    S.run_area hsigns h9 areaRootpmmppmppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 144) :=
    S.run_area hsigns h10 areaRootpmmppmppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 156) :=
    S.run_area hsigns h11 areaRootpmmppmppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 168) :=
    S.run_area hsigns h12 areaRootpmmppmppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 180) :=
    S.run_area hsigns h13 areaRootpmmppmppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 192) :=
    S.run_area hsigns h14 areaRootpmmppmppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 204) :=
    S.run_area hsigns h15 areaRootpmmppmppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 216) :=
    S.run_area hsigns h16 areaRootpmmppmppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 228) :=
    S.run_area hsigns h17 areaRootpmmppmppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 240) :=
    S.run_area hsigns h18 areaRootpmmppmppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 252) :=
    S.run_area hsigns h19 areaRootpmmppmppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 264) :=
    S.run_area hsigns h20 areaRootpmmppmppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 276) :=
    S.run_area hsigns h21 areaRootpmmppmppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 288) :=
    S.run_area hsigns h22 areaRootpmmppmppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 300) :=
    S.run_area hsigns h23 areaRootpmmppmppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmppmppmp stepsRootpmmppmppmp 310) :=
    S.run_area hsigns h24 areaRootpmmppmppmpSlice25
  exact h25

def factorsRootpmmppmppmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,55,19,286,6,298,0,0⟩,[((151705648729/250000000000),[0,1]),((-174955648729/250000000000),[0,4]),((-174955648729/250000000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),6,0,1,false⟩,56,22,362,10,0,56,0⟩,[((64658513491/250000000000),[]),((85347/250000),[0]),((-418277/500000),[0,6])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,309,372,15,170,0,0,3⟩,[((-93/1000),[0]),((361283/500000),[0,4]),((-27521/200000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,2,false⟩,309,372,15,170,0,5,369⟩,[((-93/1000),[1,2]),((361283/500000),[1,5]),((-27521/200000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,0,1,true⟩,236,311,25,31,0,362,1⟩,[((-93/1000),[0,3]),((-93/1000),[0,6]),((512023/1000000),[0,8])]⟩,
   ⟨.endpoint (2,7,9) false 41,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,4,8) true 44,[((721/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 52,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) false 50,[((-93/1000),[]),((-1),[3,7]),(1,[3,11]),(1,[6]),((-1),[6,11]),(1,[7,10]),((-1),[10])]⟩,
   ⟨.endpoint (1,2,5) false 19,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 27,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 319,[((-322707/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,9) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 31,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) false 351,[((-87373/500000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (1,6,9) true 384,[((-28323/100000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,3,7) true 11,[((-347/500),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 170,[((-27521/200000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 10,[((-93/1000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.pentagon (0,2,8,6,4) true true (.original (.scalar 104)),[((-375209/1000000),[1]),((1023/1000),[1,7])]⟩,
   ⟨.pentagon (0,2,8,6,7) true true (.original (.scalar 156)),[((1023/1000),[1,7]),((-491109/1000000),[1,9])]⟩,
   ⟨.relation (.quad (0,2,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,4,9,1) [7] true (.opposite [7] [] (149/20)),(1,4,6),(4,6,9),(1,6,9),false,false,true,(13857/20000),236,235⟩,[((-13395033703/250000000000),[]),((-294103/500000),[0,3]),((-26161/250000),[0,6]),((13857/20000),[0,12]),((76183/1000000),[3,7]),((512023/1000000),[3,13]),((-76183/1000000),[6]),((180827/1000000),[6,13]),((-180827/1000000),[7,12]),((-512023/1000000),[12])]⟩]

def polynomialsRootpmmppmppmp : List Polynomial := factorsRootpmmppmppmp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : ∀ p ∈ polynomialsRootpmmppmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmppmp_sound S hp) (signsRootpmmppmppmp_sound S hp) (recordsRootpmmppmppmp_sound S hp)
  decide +kernel

def midRootpmmppmppmp : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmppmp : Box := [((347/500),(376893/500000)),((214627/500000),(418277/500000)),((93/250),(92133/125000)),((508513/1000000),(675023/1000000)),((8277/50000),(106219/200000)),((38749/200000),(558649/1000000)),((325903/500000),(853573/1000000)),((183853/500000),(142511/250000)),((330059/1000000),(38321/100000)),((765947/1000000),(104383/125000)),((356243/500000),1),((1737/15625),(281189/1000000)),((1737/15625),(138839/500000)),((478779/500000),1)]

def cutsRootpmmppmppmp : List Cut := [
   ⟨20,0,true,(347/500)⟩,
   ⟨11,3,true,(415089/1000000)⟩,
   ⟨11,12,false,(376241/1000000)⟩,
   ⟨11,13,true,(176149/200000)⟩,
   ⟨16,7,false,(638457/1000000)⟩,
   ⟨12,7,false,(121047/200000)⟩,
   ⟨5,8,false,(64951/125000)⟩,
   ⟨18,5,true,(193171/1000000)⟩,
   ⟨14,9,true,(521221/1000000)⟩,
   ⟨8,6,true,(325903/500000)⟩,
   ⟨19,2,false,(785871/1000000)⟩,
   ⟨19,7,true,(335471/1000000)⟩,
   ⟨17,2,false,(92133/125000)⟩,
   ⟨17,8,false,(38321/100000)⟩,
   ⟨17,9,true,(765947/1000000)⟩,
   ⟨15,11,false,(220237/500000)⟩,
   ⟨23,1,true,(214627/500000)⟩,
   ⟨24,7,false,(142511/250000)⟩,
   ⟨25,11,false,(281189/1000000)⟩,
   ⟨26,13,true,(882591/1000000)⟩,
   ⟨0,4,false,(532213/1000000)⟩,
   ⟨1,6,false,(853573/1000000)⟩,
   ⟨2,4,true,(8277/50000)⟩,
   ⟨3,5,true,(38749/200000)⟩,
   ⟨4,8,true,(96891/500000)⟩,
   ⟨21,7,true,(366773/1000000)⟩,
   ⟨22,7,true,(183853/500000)⟩,
   ⟨6,3,false,(675023/1000000)⟩,
   ⟨11,0,false,(104383/125000)⟩,
   ⟨11,12,false,(185551/500000)⟩,
   ⟨9,4,false,(106219/200000)⟩,
   ⟨9,5,false,(558649/1000000)⟩,
   ⟨16,13,true,(220989/250000)⟩,
   ⟨7,3,true,(508513/1000000)⟩,
   ⟨7,9,false,(104383/125000)⟩,
   ⟨7,12,false,(138839/500000)⟩,
   ⟨13,0,false,(376893/500000)⟩,
   ⟨13,8,true,(330059/1000000)⟩,
   ⟨13,13,true,(478779/500000)⟩]

theorem midRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : midRootpmmppmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : boxRootpmmppmppmp.Holds x := by
  have hb := midRootpmmppmppmp_sound S hp
  have hf := factorsRootpmmppmppmp_sound S hp
  have b0 : Box.Holds [((347/500),(104383/125000)),((214627/500000),(418277/500000)),((93/250),(92133/125000)),((415089/1000000),(675023/1000000)),((8277/50000),(106219/200000)),((38749/200000),(558649/1000000)),((325903/500000),(853573/1000000)),((183853/500000),(142511/250000)),((96891/500000),(38321/100000)),((765947/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(281189/1000000)),((1737/15625),(185551/500000)),((882591/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(376893/500000)),((214627/500000),(418277/500000)),((93/250),(92133/125000)),((508513/1000000),(675023/1000000)),((8277/50000),(106219/200000)),((38749/200000),(558649/1000000)),((325903/500000),(853573/1000000)),((183853/500000),(142511/250000)),((330059/1000000),(38321/100000)),((765947/1000000),(104383/125000)),((356243/500000),1),((1737/15625),(281189/1000000)),((1737/15625),(138839/500000)),((478779/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmppmp.drop 32).take 7) (by decide +kernel)
  exact b1

theorem terminalRootpmmppmppmp_checked : emptyBox polynomialsRootpmmppmppmp[10]! boxRootpmmppmppmp = true := by decide +kernel

theorem caseRootpmmppmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmppmp) : False :=
  by
  apply emptyBox_sound terminalRootpmmppmppmp_checked (boxRootpmmppmppmp_sound S hp)
  apply factorsRootpmmppmppmp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmppmppmp) (n := 10) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
