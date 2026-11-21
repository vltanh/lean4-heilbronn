module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmppm

/-! Exact signed and affine deductions for rootpmmppmppmm. -/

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

def pathRootpmmppmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) false,Bracket.fact (0,3,6) false]

def inputRootpmmppmppmm : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : inputRootpmmppmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp))) (boxRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmppmm : List SignStep := [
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
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 8 3 true ⟨(0,6,7),[],3,Bracket.fact (6,7,3) false⟩,
   .extreme 8 3 true ⟨(0,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (6,1,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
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
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (167253090491/250000000000) .box]

def tableRootpmmppmppmm : List SFact := conclusions (initial ++ pathRootpmmppmppmm) traceRootpmmppmppmm

theorem signsRootpmmppmppmm_checked :
    replaySigns inputRootpmmppmppmm (initial ++ pathRootpmmppmppmm) traceRootpmmppmppmm = some tableRootpmmppmppmm := by decide +kernel

theorem signsRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : AllHold (SFact.Holds V) tableRootpmmppmppmm :=
  S.stage_signs hp (inputRootpmmppmppmm_sound S hp) signsRootpmmppmppmm_checked

def seedsRootpmmppmppmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(162829/1000000)⟩ 1,(162829/1000000)),
   (.ancestor ⟨27,true,(285971/1000000)⟩ 2,(285971/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(107751939563/250000000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.floor (0,3,9) true,(113663860513/250000000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(6241/20000)⟩ 4,(6241/20000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 5,(428087/1000000)),
   (.floor (1,2,3) true,(198765377769/500000000000)),
   (.floor (1,2,4) true,(47572349529/125000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(987/5000)⟩ 6,(987/5000)),
   (.floor (1,3,4) true,(81723/500000)),
   (.ancestor ⟨146,true,(312641/1000000)⟩ 7,(312641/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(67169/200000)⟩ 8,(67169/200000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 9,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨168,true,(155551/1000000)⟩ 10,(155551/1000000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.ancestor ⟨234,true,(140849/500000)⟩ 11,(140849/500000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(33491/100000)⟩ 12,(33491/100000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(170827/500000)⟩ 13,(170827/500000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 14,(60101/500000)),
   (.ancestor ⟨256,true,(52219/500000)⟩ 15,(52219/500000)),
   (.ancestor ⟨258,true,(9431/100000)⟩ 16,(9431/100000)),
   (.ancestor ⟨267,true,(14891/100000)⟩ 17,(14891/100000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(77827/500000)⟩ 18,(77827/500000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 19,(18341/125000)),
   (.cost (3,4,8) true [6],(279/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,8) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 20,(59437/500000)),
   (.ancestor ⟨568,true,(51889/500000)⟩ 21,(51889/500000)),
   (.ancestor ⟨679,true,(47409/500000)⟩ 22,(47409/500000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(174955648729/250000000000)),
   (.cap (0,1,3) false .box,(418277/500000)),
   (.cap (0,1,8) false .box,(418277/500000)),
   (.cap (0,2,3) true .box,(174955648729/250000000000)),
   (.cap (0,2,4) true .box,(418277/500000)),
   (.cap (0,2,8) true .box,(187927255053/500000000000)),
   (.cap (0,2,9) true .box,(418277/500000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,8) false .box,(362693/500000)),
   (.cap (0,3,9) true .box,(3744709/3906250)),
   (.ancestor ⟨67,false,(634291/1000000)⟩ 23,(634291/1000000)),
   (.cap (1,2,3) true .box,(418277/500000)),
   (.ancestor ⟨124,false,(359151/500000)⟩ 24,(359151/500000)),
   (.cap (1,2,9) true .box,(158815015581/250000000000)),
   (.cap (1,3,4) true .box,(289020172443/500000000000)),
   (.cap (1,3,8) false .box,(362693/500000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(548203083441/1000000000000)),
   (.cap (1,4,8) false .box,(75544835967/100000000000)),
   (.cap (1,6,9) true .box,(500718805341/1000000000000)),
   (.cap (1,8,9) true .box,(66174059517/100000000000)),
   (.cap (2,3,4) true .box,(77427650471/125000000000)),
   (.cap (2,3,7) true .box,(5271545031/7812500000)),
   (.cap (2,3,8) false .box,(52729396419/125000000000)),
   (.cap (2,8,9) true .box,(7195985097/10000000000)),
   (.cap (3,4,8) true .box,(125420591827/250000000000)),
   (.cap (3,4,9) true .box,(102471482797/250000000000)),
   (.cap (3,6,8) true .box,(146572583239/500000000000)),
   (.cap (3,7,8) true .box,(4571019879/7812500000)),
   (.cap (3,8,9) false .box,(172934825599/250000000000))]

def ancestorsRootpmmppmppmm : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨26,true,(162829/1000000)⟩,
   ⟨27,true,(285971/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨67,true,(6241/20000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨126,true,(987/5000)⟩,
   ⟨146,true,(312641/1000000)⟩,
   ⟨148,true,(67169/200000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨168,true,(155551/1000000)⟩,
   ⟨234,true,(140849/500000)⟩,
   ⟨237,true,(33491/100000)⟩,
   ⟨239,true,(170827/500000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨256,true,(52219/500000)⟩,
   ⟨258,true,(9431/100000)⟩,
   ⟨267,true,(14891/100000)⟩,
   ⟨269,true,(77827/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨568,true,(51889/500000)⟩,
   ⟨679,true,(47409/500000)⟩,
   ⟨67,false,(634291/1000000)⟩,
   ⟨124,false,(359151/500000)⟩]

theorem seedsRootpmmppmppmm_checked :
    (seedsRootpmmppmppmm.all (fun (b,v) => b.check inputRootpmmppmppmm tableRootpmmppmppmm ancestorsRootpmmppmppmm v)) = true := by decide +kernel

private theorem ancestorRootpmmppmppmmValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue1 :
    recordAt recordsRootpmmppmppm 86 = (⟨26,true,(162829/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue2 :
    recordAt recordsRootpmmppmppm 199 = (⟨27,true,(285971/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue4 :
    recordAt recordsRootpmmppmppm 217 = (⟨67,true,(6241/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue5 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue6 :
    recordAt recordsRootpmmppmppm 87 = (⟨126,true,(987/5000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue7 :
    recordAt recordsRootpmmppmppm 218 = (⟨146,true,(312641/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue8 :
    recordAt recordsRootpmmppmppm 182 = (⟨148,true,(67169/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue9 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue10 :
    recordAt recordsRootpmmppmppm 186 = (⟨168,true,(155551/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue11 :
    recordAt recordsRootpmmppmppm 189 = (⟨234,true,(140849/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue12 :
    recordAt recordsRootpmmppmppm 227 = (⟨237,true,(33491/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue13 :
    recordAt recordsRootpmmppmppm 231 = (⟨239,true,(170827/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue14 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue15 :
    recordAt recordsRootpmmppmppm 224 = (⟨256,true,(52219/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue16 :
    recordAt recordsRootpmmppmppm 132 = (⟨258,true,(9431/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue17 :
    recordAt recordsRootpmmppmppm 225 = (⟨267,true,(14891/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue18 :
    recordAt recordsRootpmmppmppm 230 = (⟨269,true,(77827/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue19 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue20 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue21 :
    recordAt recordsRootpmmppmppm 193 = (⟨568,true,(51889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue22 :
    recordAt recordsRootpmmppmppm 216 = (⟨679,true,(47409/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue23 :
    recordAt recordsRootpmmppmppm 173 = (⟨67,false,(634291/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppmmValue24 :
    recordAt recordsRootpmmppmppm 191 = (⟨124,false,(359151/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : RecordsHold A ancestorsRootpmmppmppmm := by
  intro i hi
  have h : i < 25 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 135)
  · change (⟨26,true,(162829/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue1 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 86)
  · change (⟨27,true,(285971/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue2 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 199)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 123)
  · change (⟨67,true,(6241/20000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue4 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 217)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 121)
  · change (⟨126,true,(987/5000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue6 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 87)
  · change (⟨146,true,(312641/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue7 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 218)
  · change (⟨148,true,(67169/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue8 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 182)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 131)
  · change (⟨168,true,(155551/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue10 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 186)
  · change (⟨234,true,(140849/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue11 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 189)
  · change (⟨237,true,(33491/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue12 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 227)
  · change (⟨239,true,(170827/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue13 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 231)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 136)
  · change (⟨256,true,(52219/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue15 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 224)
  · change (⟨258,true,(9431/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue16 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 132)
  · change (⟨267,true,(14891/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue17 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 225)
  · change (⟨269,true,(77827/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue18 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 230)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue19 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 127)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue20 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 140)
  · change (⟨568,true,(51889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue21 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 193)
  · change (⟨679,true,(47409/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue22 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 216)
  · change (⟨67,false,(634291/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue23 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 173)
  · change (⟨124,false,(359151/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppmmValue24 ▸ (S.area_record (recordsRootpmmppmppm_sound S (scope_sound (earlier := pathRootpmmppmppm) (later := pathRootpmmppmppmm) (by decide +kernel) hp)) 191)

def stepsRootpmmppmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,8,13],⟨23,true,(348829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [64,38,13],⟨26,false,(513823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 6)) [69,54,13],⟨68,false,(269693/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,43,52],⟨235,true,(145219/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,8) 6)) [86,54,55],⟨346,false,(315683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,8) 6)) [52,54,58],⟨358,true,(144889/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,25,28,78],⟨127,true,(98051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [37,24,94,23,72],⟨245,true,(163447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,22,13,64],⟨136,true,(123021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [37,13,38,11,64],⟨346,true,(11839/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [41,13,38,15,64],⟨369,true,(52911/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [37,30,51,23,75],⟨249,true,(13319/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,6⟩)) [46,4,33,10,93],⟨128,true,(96481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,3,4,5⟩)) [50,31,96,29,76],⟨458,true,(182087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,91,46,11,42,13,69],⟨246,true,(115391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,97,18,22,14,24,61],⟨357,true,(51467/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [27,40,55,22,29,38,82],⟨168,true,(157049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,9,16,39,70],⟨247,true,(133653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 2 3 5 6)) [94,55,52,42,38,104,86],⟨256,true,(109877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [91,55,11,46,6,54,82],⟨68,true,(179913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [22,56,37,35,26,48,73],⟨379,true,(54551/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [106,12,18],⟨37,true,(144467/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,25,99],⟨123,true,(413421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [48,97,35],⟨129,true,(284051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,105,100],⟨234,true,(303103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [38,109,52],⟨235,true,(295877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,47,101],⟨239,true,(88619/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [91],⟨12,true,(348829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [115],⟨124,false,(696897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,7,2,20,32,45],⟨567,true,(129539/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,7,2,21,36,49],⟨589,true,(40339/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,0,1,false⟩) [64,38,13,8,61,62],⟨16,false,(353607/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,0,8,true⟩) [64,38,13,8,10,69],⟨68,false,(520233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,8,0,113],⟨136,true,(125133/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,8,true⟩) [64,38,13,8,66,84],⟨268,false,(359667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,8,11,115],⟨346,true,(24389/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,8,15,117],⟨369,true,(53763/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,3),6,4,9,false⟩) [69,54,110,13,16,51,57],⟨469,true,(26979/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [71,120,18,17,1,27,28],⟨145,true,(73233/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,2,true⟩) [74,48,35,97,61,67],⟨27,false,(694069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,97,27,105,128],⟨467,true,(138981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [74,48,35,97,29,42,57],⟨478,true,(9427/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,54,107,124,24,116,44],⟨256,true,(137149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [78,131,32,28,62,68,13],⟨37,false,(86633/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,131,32,28,24,98,133],⟨257,true,(2811/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,59,35,32,103,46,49],⟨278,true,(51819/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,126,105,38,48,111,56],⟨679,true,(95999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,45,38,130,134],⟨67,false,(299093/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,126,91,6,10],⟨26,true,(100379/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,126,113,23,103],⟨126,true,(207899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,3,false⟩) [86,55,54,126,26,76],⟨136,false,(426149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,126,116,98,44],⟨256,true,(36123/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,126,39,108,136],⟨267,true,(76037/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,126,117,102,49],⟨269,true,(160323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,139,13],⟨23,true,(193379/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [135,7,18],⟨27,true,(7461/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,120],⟨67,true,(315539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,140,124],⟨123,true,(26627/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [131,28,32],⟨146,true,(324981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [132,28,34],⟨148,true,(5263/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,105,126],⟨234,true,(305947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,142,52],⟨235,true,(82623/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,143,53],⟨237,true,(169037/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,144,127],⟨239,true,(360849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,140,28,78],⟨127,true,(12479/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [40,118,148,10,64],⟨128,true,(102971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [151,24,152,23,72],⟨245,true,(36873/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,148,13,64],⟨136,true,(126809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [151,13,38,11,64],⟨346,true,(48967/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [154,13,38,15,64],⟨369,true,(108373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [154,30,51,114,77],⟨249,true,(1726/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,145,46,11,42,13,69],⟨246,true,(60127/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,155,18,148,112,24,61],⟨357,true,(108279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [145,129,151,2,11,24,65],⟨135,true,(74821/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [149,40,55,148,150,38,82],⟨168,true,(163329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,146,16,153,70],⟨247,true,(135469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [145,55,11,46,6,54,82],⟨68,true,(23201/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [148,56,151,35,26,48,119],⟨379,true,(119493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [163,12,18],⟨37,true,(294279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,167],⟨38,true,(46451/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,140,158],⟨123,true,(106927/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,162,159],⟨234,true,(77797/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,144,160],⟨239,true,(11303/31250)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [145],⟨12,true,(193379/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [171],⟨134,false,(143073/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [172],⟨124,false,(172203/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,7,2,147,32,143],⟨567,true,(130423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,7,2,167,165,46],⟨568,true,(28663/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,139,0,171],⟨136,true,(127031/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,139,11,172],⟨346,true,(98631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,139,15,173],⟨369,true,(21697/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [138,177,18,17,1,149,28],⟨145,true,(30353/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,2,8,false⟩) [138,177,18,17,10,46,136],⟨258,true,(94653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [176,166,28,155,62,145,68],⟨37,false,(343923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,155,149,162,128],⟨467,true,(141499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [74,48,35,155,150,42,57],⟨478,true,(2359/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,54,165,179,24,152,183],⟨256,true,(146763/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,185,32,28,24,157,187],⟨257,true,(5881/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,6,false⟩) [78,185,32,28,141,95],⟨367,false,(67023/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,137,35,32,156,46,49],⟨278,true,(10489/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,137,35,32,31,178,121],⟨578,true,(5309/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,180,162,38,48,168,56],⟨679,true,(98143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,143,38,130,184],⟨67,false,(119401/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,180,145,6,10],⟨26,true,(207789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,180,171,23,156],⟨126,true,(214631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,180,164,182,31],⟨156,true,(134277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,180,152,157,183],⟨256,true,(77501/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,180,153,166,190],⟨267,true,(30757/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,180,173,161,49],⟨269,true,(32833/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,194,13],⟨23,true,(393789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [188,7,18],⟨27,true,(15181/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,177],⟨67,true,(316423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,19,191],⟨78,true,(12749/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,195,179],⟨123,true,(217331/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [185,28,32],⟨146,true,(327499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [186,28,34],⟨148,true,(21061/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,162,180],⟨234,true,(62377/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,197,52],⟨235,true,(170501/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,198,53],⟨237,true,(67957/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,199,181],⟨239,true,(7313/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [200,18,201,12,184],⟨25,true,(23573/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [170,18,12,203,184],⟨58,true,(11667/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,195,28,78],⟨127,true,(50487/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,8⟩)) [40,174,204,10,64],⟨128,true,(109159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [207,24,208,23,72],⟨245,true,(94903/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,204,13,64],⟨136,true,(25591/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [207,13,38,11,64],⟨346,true,(98723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [210,13,38,15,64],⟨369,true,(109011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [207,30,51,23,175],⟨249,true,(7033/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,200,46,11,42,13,69],⟨246,true,(30289/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,213,18,204,169,24,61],⟨357,true,(6893/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [200,182,207,2,11,24,65],⟨135,true,(154027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [205,40,55,204,206,38,82],⟨168,true,(5157/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,201,16,209,70],⟨247,true,(136299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [200,55,11,46,6,54,82],⟨68,true,(186663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [204,56,207,35,26,48,176],⟨379,true,(61431/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [188,211,18],⟨27,true,(19057/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [221,12,18],⟨37,true,(9259/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,225],⟨38,true,(372663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,212,191],⟨78,true,(319061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,195,216],⟨123,true,(217793/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,220,217],⟨234,true,(312879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,199,218],⟨239,true,(11443/31250)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [200],⟨12,true,(393789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [231],⟨134,false,(282207/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [232],⟨124,false,(687121/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,211,2,202,32,198],⟨567,true,(8173/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,211,2,225,223,46],⟨568,true,(115151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,211,2,21,36,49],⟨589,true,(201939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,196,17,2,10,214,46],⟨258,true,(23781/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,194,0,231],⟨136,true,(64039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,194,11,232],⟨346,true,(19771/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,194,15,233],⟨369,true,(2727/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [184,221,18,12,200,227],⟨25,true,(94467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [184,221,18,12,229,230],⟨58,true,(23381/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [193,237,18,17,1,205,28],⟨145,true,(76167/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [236,224,28,213,62,200,68],⟨37,false,(343219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,213,205,220,128],⟨467,true,(71/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [74,48,35,213,206,42,57],⟨478,true,(150997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,248,32,28,24,215,197],⟨257,true,(119941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,192,35,32,214,46,49],⟨278,true,(53073/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,192,35,32,31,238,239],⟨578,true,(66561/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,242,220,38,48,226,56],⟨679,true,(2471/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,198,38,130,247],⟨67,false,(596669/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,242,200,6,10],⟨26,true,(209093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,242,231,23,214],⟨126,true,(43997/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,242,222,246,31],⟨156,true,(27039/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,242,208,215,240],⟨256,true,(31651/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,242,209,224,251],⟨267,true,(77523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,242,233,219,49],⟨269,true,(166287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,255,13],⟨23,true,(395093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [250,244,18],⟨27,true,(19213/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,237],⟨67,true,(9899/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,245,252],⟨78,true,(159823/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,256,241],⟨123,true,(441063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [248,28,32],⟨146,true,(41/125)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [249,28,34],⟨148,true,(336997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,220,242],⟨234,true,(313011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,258,52],⟨235,true,(68851/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,259,53],⟨237,true,(170523/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,260,243],⟨239,true,(368367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [261,18,262,12,247],⟨25,true,(11897/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [229,18,12,264,247],⟨58,true,(18759/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,256,28,78],⟨127,true,(50941/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,234,256,10,92],⟨128,true,(11109/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [268,24,269,23,72],⟨245,true,(191411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,265,13,64],⟨136,true,(64403/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [268,13,38,11,64],⟨346,true,(98873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [271,13,38,15,64],⟨369,true,(27343/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [268,30,51,23,235],⟨249,true,(28571/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,261,46,11,42,13,69],⟨246,true,(121323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,274,18,265,228,24,61],⟨357,true,(55763/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [261,246,268,2,11,24,65],⟨135,true,(77329/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [266,40,55,265,267,38,82],⟨168,true,(10379/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,262,16,270,70],⟨247,true,(136907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [261,55,11,46,6,54,82],⟨68,true,(186859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [265,56,268,35,26,48,236],⟨379,true,(124183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [250,272,18],⟨27,true,(308117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [282,12,18],⟨37,true,(148763/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,286],⟨38,true,(372859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,273,252],⟨78,true,(319917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,256,277],⟨123,true,(441791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,281,278],⟨234,true,(78299/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,260,279],⟨239,true,(368659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [261],⟨12,true,(395093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [292],⟨134,false,(558209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [293],⟨124,false,(171701/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,272,2,263,32,259],⟨567,true,(65491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,272,2,286,284,46],⟨568,true,(115409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,272,2,21,36,49],⟨589,true,(202107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,257,17,2,10,275,46],⟨258,true,(47689/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,255,0,292],⟨136,true,(128903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,255,11,293],⟨346,true,(98897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,255,15,294],⟨369,true,(10941/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [247,282,18,12,261,288],⟨25,true,(11909/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [247,282,18,12,290,291],⟨58,true,(46929/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [254,298,18,17,1,266,28],⟨145,true,(152483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [297,285,28,274,62,261,68],⟨37,false,(686159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,274,266,281,128],⟨467,true,(71049/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [74,48,35,274,267,42,57],⟨478,true,(151/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,309,32,28,24,276,258],⟨257,true,(24153/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,253,35,32,275,46,49],⟨278,true,(106549/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,253,35,32,31,299,300],⟨578,true,(5333/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,303,281,38,48,287,56],⟨679,true,(99107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,259,38,130,308],⟨67,false,(59659/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,303,261,6,10],⟨26,true,(104667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,303,292,23,275],⟨126,true,(4447/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,303,283,307,31],⟨156,true,(6767/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,303,269,276,301],⟨256,true,(39829/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,303,270,285,312],⟨267,true,(77823/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,303,294,280,49],⟨269,true,(83917/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,316,13],⟨23,true,(197667/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [311,305,18],⟨27,true,(309037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,298],⟨67,true,(158491/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,306,313],⟨78,true,(320183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,317,302],⟨123,true,(444253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [309,28,32],⟨146,true,(164049/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [310,28,34],⟨148,true,(337/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,281,303],⟨234,true,(15661/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,319,52],⟨235,true,(86329/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,320,53],⟨237,true,(170823/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,321,304],⟨239,true,(92561/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [322,18,323,12,308],⟨25,true,(23867/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [290,18,12,325,308],⟨58,true,(23483/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,317,28,78],⟨127,true,(102283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,295,317,10,92],⟨128,true,(55877/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [329,24,330,23,72],⟨245,true,(191917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,326,13,64],⟨136,true,(12923/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [329,13,38,11,64],⟨346,true,(98901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [332,13,38,15,64],⟨369,true,(109621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [329,30,51,23,296],⟨249,true,(115589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,322,46,11,42,13,69],⟨246,true,(60677/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,335,18,326,289,24,61],⟨357,true,(14021/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [322,307,329,2,11,24,65],⟨135,true,(30959/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [327,40,55,326,328,38,82],⟨168,true,(83279/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,323,16,331,70],⟨247,true,(6859/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [322,55,11,46,6,54,82],⟨68,true,(37379/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [326,56,329,35,26,48,297],⟨379,true,(124701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [311,333,18],⟨27,true,(309233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [343,12,18],⟨37,true,(37271/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,347],⟨38,true,(74579/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,334,313],⟨78,true,(320257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,317,338],⟨123,true,(22229/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,342,339],⟨234,true,(62651/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,321,340],⟨239,true,(74091/200000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [322],⟨12,true,(197667/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [353],⟨134,false,(27771/50000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [354],⟨124,false,(137349/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,333,2,324,32,320],⟨567,true,(13109/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,333,2,347,345,46],⟨568,true,(14439/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,333,2,21,36,49],⟨589,true,(101081/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,318,17,2,10,336,46],⟨258,true,(47733/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,316,0,353],⟨136,true,(129273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,316,11,354],⟨346,true,(19781/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,316,15,355],⟨369,true,(109649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,316,16,341,51],⟨469,true,(4321/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [308,343,18,12,322,349],⟨25,true,(47747/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [308,343,18,12,351,352],⟨58,true,(93947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [315,359,18,17,1,327,28],⟨145,true,(6101/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [358,346,28,335,62,322,68],⟨37,false,(686101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,335,327,342,366],⟨467,true,(71097/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [74,48,35,335,328,42,57],⟨478,true,(151001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,371,32,28,24,337,319],⟨257,true,(12103/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,314,35,32,336,46,49],⟨278,true,(106691/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,314,35,32,31,360,361],⟨578,true,(33351/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,364,342,38,48,348,56],⟨679,true,(9921/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,320,38,130,370],⟨67,false,(59657/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,364,322,6,10],⟨26,true,(209379/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,364,353,23,336],⟨126,true,(44657/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,364,344,369,31],⟨156,true,(135373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,364,330,337,362],⟨256,true,(159661/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,364,331,346,374],⟨267,true,(77949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,364,355,341,49],⟨269,true,(84487/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,378,13],⟨23,true,(395379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [373,367,18],⟨27,true,(77381/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,359],⟨67,true,(31709/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,368,375],⟨78,true,(320351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,379,363],⟨123,true,(222779/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [371,28,32],⟨146,true,(164097/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [372,28,34],⟨148,true,(337001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,342,364],⟨234,true,(313259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,381,52],⟨235,true,(345661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,382,53],⟨237,true,(170949/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,383,365],⟨239,true,(371623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [384,18,385,12,370],⟨25,true,(23887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [351,18,12,387,370],⟨58,true,(5873/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,379,28,78],⟨127,true,(51221/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,356,379,10,92],⟨128,true,(111967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [391,24,392,23,72],⟨245,true,(96039/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,388,13,64],⟨136,true,(129403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,6⟩)) [391,13,38,11,64],⟨346,true,(49453/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [394,13,38,15,64],⟨369,true,(27451/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [391,30,51,23,357],⟨249,true,(7261/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,384,46,11,42,13,69],⟨246,true,(121359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,397,18,388,350,24,61],⟨357,true,(112447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [384,369,391,2,11,24,65],⟨135,true,(38707/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [389,40,55,388,390,38,82],⟨168,true,(10423/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,385,16,393,70],⟨247,true,(34319/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [384,55,11,46,6,54,82],⟨68,true,(93451/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [388,56,391,35,26,48,358],⟨379,true,(62447/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [373,395,18],⟨27,true,(154789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [405,12,18],⟨37,true,(298447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,409],⟨38,true,(186451/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,396,375],⟨78,true,(80093/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,379,400],⟨123,true,(55711/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,404,401],⟨234,true,(62653/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,383,402],⟨239,true,(185889/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [384],⟨12,true,(395379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [415],⟨134,false,(69289/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [416],⟨124,false,(137347/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,395,2,386,32,382],⟨567,true,(65569/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,395,2,409,407,46],⟨568,true,(2311/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,395,2,21,36,49],⟨589,true,(202177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,380,17,2,10,398,46],⟨258,true,(47747/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,378,0,415],⟨136,true,(129421/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,4,false⟩) [64,38,13,378,11,416],⟨346,true,(98907/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,378,15,417],⟨369,true,(4393/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,378,16,403,51],⟨469,true,(108103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [370,405,18,12,384,411],⟨25,true,(19111/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [370,405,18,12,413,414],⟨58,true,(23493/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [377,421,18,17,1,389,28],⟨145,true,(3051/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [420,408,28,397,62,384,68],⟨37,false,(686089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,3,4,false⟩) [74,48,35,397,26,416,51],⟨347,true,(135559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,397,389,404,428],⟨467,true,(17783/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,434,32,28,24,399,381],⟨257,true,(30279/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,376,35,32,398,46,49],⟨278,true,(106737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,376,35,32,31,422,423],⟨578,true,(16679/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,426,404,38,48,410,56],⟨679,true,(6203/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,382,38,130,432],⟨67,false,(149141/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,426,384,6,10],⟨26,true,(209387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,415,23,398],⟨126,true,(1789/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,426,406,431,31],⟨156,true,(16923/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,392,399,424],⟨256,true,(159773/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,426,393,408,436],⟨267,true,(155991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,417,403,49],⟨269,true,(169581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,440,13],⟨23,true,(395387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [435,429,18],⟨27,true,(309671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,421],⟨67,true,(158569/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,430,437],⟨78,true,(80101/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,441,425],⟨123,true,(223023/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [434,28,32],⟨146,true,(41033/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 6)) [38,404,426],⟨234,true,(156633/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,443,52],⟨235,true,(345773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,444,53],⟨237,true,(341991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,445,427],⟨239,true,(186203/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,8) 6)) [426,54,55],⟨348,true,(284907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [446,18,447,12,432],⟨25,true,(95571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [413,18,12,449,432],⟨58,true,(46989/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,441,28,78],⟨127,true,(41/400)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,418,441,10,92],⟨128,true,(112037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [452,24,453,23,72],⟨245,true,(19213/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,450,13,64],⟨136,true,(32367/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [455,13,38,15,64],⟨369,true,(27477/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [452,30,51,23,419],⟨249,true,(11641/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,446,46,11,42,13,69],⟨246,true,(1517/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,459,18,450,412,24,61],⟨357,true,(112557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [446,431,452,2,11,24,65],⟨135,true,(77421/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [451,40,55,450,390,38,82],⟨168,true,(41713/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,447,16,454,70],⟨247,true,(34327/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [446,55,11,46,6,54,82],⟨68,true,(186903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [450,56,452,35,26,48,420],⟨379,true,(124963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [435,457,18],⟨27,true,(309687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [466,12,18],⟨37,true,(298557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,470],⟨38,true,(372903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,458,437],⟨78,true,(32041/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,441,462],⟨123,true,(446093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,465,426],⟨234,true,(313267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,445,463],⟨239,true,(372489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [446],⟨12,true,(395387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [476],⟨134,false,(553907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [477],⟨124,false,(686733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,457,2,448,32,444],⟨567,true,(32789/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,457,2,470,468,46],⟨568,true,(28891/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,457,2,21,36,49],⟨589,true,(202181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,442,17,2,10,460,46],⟨258,true,(95503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,440,0,476],⟨136,true,(64737/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,440,15,478],⟨369,true,(109919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,440,16,464,51],⟨469,true,(54067/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [432,466,18,12,446,472],⟨25,true,(95573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [432,466,18,12,474,475],⟨58,true,(93979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [432,466,18,12,64,83],⟨235,false,(150391/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [439,482,18,17,1,451,28],⟨145,true,(30513/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [481,469,28,459,62,446,68],⟨37,false,(686087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,459,451,465,488],⟨467,true,(17787/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,494,32,28,24,461,443],⟨257,true,(15143/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,438,35,32,460,46,49],⟨278,true,(1668/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,438,35,32,31,483,484],⟨578,true,(66721/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,426,465,38,48,471,56],⟨679,true,(49631/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,444,38,130,493],⟨67,false,(596563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,0,2,false⟩) [86,55,54,426,446,6,10],⟨26,true,(209389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,476,23,460],⟨126,true,(3496/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,426,467,492,31],⟨156,true,(135389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,453,461,485],⟨256,true,(159809/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,426,454,469,496],⟨267,true,(19503/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,478,464,49],⟨269,true,(84929/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [38,500,13],⟨23,true,(395389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [495,489,18],⟨27,true,(309717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,482],⟨67,true,(79289/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,490,497],⟨78,true,(320421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,501,486],⟨123,true,(223109/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [494,28,32],⟨146,true,(41037/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,503,52],⟨235,true,(345809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,504,53],⟨237,true,(42753/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,505,487],⟨239,true,(372777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [506,18,507,12,493],⟨25,true,(47789/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [474,18,12,509,493],⟨58,true,(4699/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,501,28,78],⟨127,true,(2563/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,479,501,10,92],⟨128,true,(5603/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [477,24,512,23,72],⟨245,true,(192147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,510,13,64],⟨136,true,(129491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [514,13,38,15,64],⟨369,true,(54979/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [477,30,51,23,480],⟨249,true,(23299/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 6 8)) [55,506,46,11,42,13,69],⟨246,true,(121361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,517,18,510,473,24,61],⟨357,true,(112597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [506,492,477,2,11,24,65],⟨135,true,(154849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [511,40,55,510,390,38,82],⟨168,true,(166883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,507,16,513,70],⟨247,true,(137319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 4)) [506,55,11,46,6,54,82],⟨68,true,(23363/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [510,56,477,35,26,48,481],⟨379,true,(62493/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [524,12,18],⟨37,true,(298597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [54,13,528],⟨38,true,(46613/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [18,516,497],⟨78,true,(160211/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,501,520],⟨123,true,(89247/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,6))) [38,523,426],⟨234,true,(78317/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,505,521],⟨239,true,(23301/62500)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [506],⟨12,true,(395389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [533],⟨134,false,(110753/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [534],⟨124,false,(171683/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,515,2,508,32,504],⟨567,true,(131163/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,515,2,528,526,46],⟨568,true,(115569/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [61,24,515,2,21,36,49],⟨589,true,(202183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,502,17,2,10,518,46],⟨258,true,(47753/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,500,0,533],⟨136,true,(129493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,500,15,535],⟨369,true,(109963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,500,16,522,51],⟨469,true,(21629/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,8,false⟩) [493,524,18,12,531,532],⟨58,true,(93981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [499,539,18,17,1,511,28],⟨145,true,(152571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,3,true⟩) [538,527,28,517,62,506,68],⟨37,false,(343043/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,517,511,523,545],⟨467,true,(142309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,549,32,28,24,519,503],⟨257,true,(121153/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,498,35,32,518,46,49],⟨278,true,(106757/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,498,35,32,31,540,541],⟨578,true,(66723/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,426,523,38,48,529,56],⟨679,true,(49633/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [83,53,504,38,130,548],⟨67,false,(298281/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,533,23,518],⟨126,true,(44757/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,426,525,547,31],⟨156,true,(135391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,512,519,542],⟨256,true,(159821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,426,513,527,551],⟨267,true,(31207/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,535,522,49],⟨269,true,(169971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [550,515,18],⟨27,true,(309731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,539],⟨67,true,(317163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,546,552],⟨78,true,(320427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,555,543],⟨123,true,(223139/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [549,28,32],⟨146,true,(328309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,557,52],⟨235,true,(345821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,558,53],⟨237,true,(68407/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,559,544],⟨239,true,(186467/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,7⟩)) [506,18,560,12,548],⟨25,true,(4779/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,7,8⟩)) [531,18,12,562,548],⟨58,true,(46991/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,555,28,78],⟨127,true,(102527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,536,555,10,92],⟨128,true,(28017/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [534,24,565,23,72],⟨245,true,(24019/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,563,13,64],⟨136,true,(129499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [567,13,38,15,64],⟨369,true,(109979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [534,30,51,23,537],⟨249,true,(4661/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,570,18,563,530,24,61],⟨357,true,(112611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 3 4)) [506,547,534,2,11,24,65],⟨135,true,(38713/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [564,40,55,563,390,38,82],⟨168,true,(83447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,560,16,566,70],⟨247,true,(68661/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [576,12,18],⟨37,true,(298611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,555,573],⟨123,true,(111571/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,559,574],⟨239,true,(7459/20000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [581],⟨134,false,(138429/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,568,2,561,32,558],⟨567,true,(26233/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [61,24,568,2,528,578,46],⟨568,true,(115571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [122,556,17,2,10,571,46],⟨258,true,(95507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [64,38,13,500,0,581],⟨136,true,(259/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [64,38,13,500,15,582],⟨369,true,(109981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,500,16,575,51],⟨469,true,(108149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,4,true⟩) [554,584,18,17,1,564,28],⟨145,true,(76287/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,1,8,true⟩) [74,48,35,570,571,81],⟨178,false,(451581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,570,564,523,589],⟨467,true,(142313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,592,32,28,24,572,557],⟨257,true,(30289/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [80,553,35,32,571,46,49],⟨278,true,(106759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,5,8,false⟩) [80,553,35,32,31,585,541],⟨578,true,(133447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,4,false⟩) [491,52,557,38,82,572],⟨246,false,(199097/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,581,23,571],⟨126,true,(223799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,5,false⟩) [86,55,54,426,577,590,31],⟨156,true,(135393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,565,572,586],⟨256,true,(9989/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,426,566,579,594],⟨267,true,(156039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,582,575,49],⟨269,true,(85007/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [598,2,17],⟨16,true,(321393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [593,568,18],⟨27,true,(38717/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,584],⟨67,true,(63433/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,8) 5)) [18,569,595],⟨78,true,(320429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,597,587],⟨123,true,(446299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [592,28,32],⟨146,true,(328313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,599,52],⟨235,true,(10807/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,600,53],⟨237,true,(342039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,601,588],⟨239,true,(74599/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,597,28,78],⟨127,true,(102529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,536,597,10,92],⟨128,true,(11207/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [534,24,608,23,72],⟨245,true,(96077/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,606,13,64],⟨136,true,(64751/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [610,13,38,15,64],⟨369,true,(109987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [534,30,51,23,583],⟨249,true,(23307/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,611,18,606,580,24,61],⟨357,true,(14077/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,603,16,609,70],⟨247,true,(137323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 4)) [606,56,534,35,26,48,538],⟨379,true,(62499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [617,12,18],⟨37,true,(37327/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,597,614],⟨123,true,(446301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,601,615],⟨239,true,(373001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [621],⟨134,false,(553699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,568,2,604,32,600],⟨567,true,(65583/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,500,16,616,51],⟨469,true,(2163/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,611,607,523,625],⟨467,true,(28463/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [78,626,32,28,24,613,599],⟨257,true,(121157/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),6,7,9,true⟩) [82,426,523,38,48,619,56],⟨679,true,(99269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,621,23,612],⟨126,true,(223803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,608,613,586],⟨256,true,(6393/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,7,true⟩) [86,55,54,426,609,618,594],⟨267,true,(3901/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,622,616,49],⟨269,true,(17003/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [627,568,18],⟨27,true,(309737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,624],⟨67,true,(158583/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,629,614],⟨123,true,(89261/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [626,28,32],⟨146,true,(65663/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [35,32,628],⟨169,true,(285269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,630,52],⟨235,true,(13833/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [38,631,53],⟨237,true,(8551/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,632,615],⟨239,true,(373017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [23,32,629,28,78],⟨127,true,(10253/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [46,536,629,10,92],⟨128,true,(112071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [38,0,635,13,64],⟨136,true,(129503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [640,13,38,15,64],⟨369,true,(10999/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [534,30,51,23,623],⟨249,true,(116539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,641,18,635,620,24,61],⟨357,true,(56309/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [636,40,55,635,390,38,82],⟨168,true,(83449/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [11,48,51,633,16,639,70],⟨247,true,(34331/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 8)) [0,55,531,636,4,426,76],⟨46,true,(72897/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [646,12,18],⟨37,true,(149309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [38,629,643],⟨123,true,(223153/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [48,641,35],⟨129,true,(28853/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,632,644],⟨239,true,(18651/50000)⟩⟩,
   ⟨.support (.pentagon (1,9,4,3,6) false) [637,141],⟨139,true,(33287/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [651],⟨134,false,(276847/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [61,24,568,2,634,32,631],⟨567,true,(131167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,9,false⟩) [64,38,13,500,16,645,51],⟨469,true,(108151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,6,8,true⟩) [538,648,28,641,647,46,55],⟨678,true,(107777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,6,true⟩) [74,48,35,641,636,523,657],⟨467,true,(35579/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,1,2,false⟩) [86,55,54,426,651,23,642],⟨126,true,(44761/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,5,true⟩) [86,55,54,426,638,613,586],⟨256,true,(79913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,653,645,49],⟨269,true,(42509/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [18,17,656],⟨67,true,(317167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,660,643],⟨123,true,(111577/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [659,28,32],⟨146,true,(82079/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,661,52],⟨235,true,(172913/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,662,644],⟨239,true,(186513/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [53,54,658],⟨378,true,(293777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [667,13,38,15,64],⟨369,true,(109991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [534,30,51,23,655],⟨249,true,(5827/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [12,641,18,664,650,24,61],⟨357,true,(112619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 6 8)) [665,40,55,664,390,38,82],⟨168,true,(166899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [671,12,18],⟨37,true,(298619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [54,643,672],⟨138,true,(194701/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [38,662,669],⟨239,true,(373027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [54,669,60],⟨389,true,(295991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [664],⟨134,false,(138423/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,4,true⟩) [78,659,32,28,677,95],⟨347,false,(52423/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,8),6,2,9,true⟩) [86,55,54,426,675,670,49],⟨269,true,(85019/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [38,679,669],⟨239,true,(373029/1000000)⟩⟩]

def recordsRootpmmppmppmm : Array Endpoint := recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 590

private theorem areaRootpmmppmppmmSlice0 :
    runArea tableRootpmmppmppmm (seedRecords seedsRootpmmppmppmm) ((stepsRootpmmppmppmm.drop 0).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 12) := by decide +kernel

private theorem areaRootpmmppmppmmSlice1 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 12) ((stepsRootpmmppmppmm.drop 12).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 24) := by decide +kernel

private theorem areaRootpmmppmppmmSlice2 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 24) ((stepsRootpmmppmppmm.drop 24).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 36) := by decide +kernel

private theorem areaRootpmmppmppmmSlice3 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 36) ((stepsRootpmmppmppmm.drop 36).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 48) := by decide +kernel

private theorem areaRootpmmppmppmmSlice4 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 48) ((stepsRootpmmppmppmm.drop 48).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 60) := by decide +kernel

private theorem areaRootpmmppmppmmSlice5 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 60) ((stepsRootpmmppmppmm.drop 60).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 72) := by decide +kernel

private theorem areaRootpmmppmppmmSlice6 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 72) ((stepsRootpmmppmppmm.drop 72).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 84) := by decide +kernel

private theorem areaRootpmmppmppmmSlice7 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 84) ((stepsRootpmmppmppmm.drop 84).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 96) := by decide +kernel

private theorem areaRootpmmppmppmmSlice8 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 96) ((stepsRootpmmppmppmm.drop 96).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 108) := by decide +kernel

private theorem areaRootpmmppmppmmSlice9 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 108) ((stepsRootpmmppmppmm.drop 108).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 120) := by decide +kernel

private theorem areaRootpmmppmppmmSlice10 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 120) ((stepsRootpmmppmppmm.drop 120).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 132) := by decide +kernel

private theorem areaRootpmmppmppmmSlice11 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 132) ((stepsRootpmmppmppmm.drop 132).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 144) := by decide +kernel

private theorem areaRootpmmppmppmmSlice12 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 144) ((stepsRootpmmppmppmm.drop 144).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 156) := by decide +kernel

private theorem areaRootpmmppmppmmSlice13 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 156) ((stepsRootpmmppmppmm.drop 156).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 168) := by decide +kernel

private theorem areaRootpmmppmppmmSlice14 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 168) ((stepsRootpmmppmppmm.drop 168).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 180) := by decide +kernel

private theorem areaRootpmmppmppmmSlice15 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 180) ((stepsRootpmmppmppmm.drop 180).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 192) := by decide +kernel

private theorem areaRootpmmppmppmmSlice16 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 192) ((stepsRootpmmppmppmm.drop 192).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 204) := by decide +kernel

private theorem areaRootpmmppmppmmSlice17 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 204) ((stepsRootpmmppmppmm.drop 204).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 216) := by decide +kernel

private theorem areaRootpmmppmppmmSlice18 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 216) ((stepsRootpmmppmppmm.drop 216).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 228) := by decide +kernel

private theorem areaRootpmmppmppmmSlice19 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 228) ((stepsRootpmmppmppmm.drop 228).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 240) := by decide +kernel

private theorem areaRootpmmppmppmmSlice20 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 240) ((stepsRootpmmppmppmm.drop 240).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 252) := by decide +kernel

private theorem areaRootpmmppmppmmSlice21 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 252) ((stepsRootpmmppmppmm.drop 252).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 264) := by decide +kernel

private theorem areaRootpmmppmppmmSlice22 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 264) ((stepsRootpmmppmppmm.drop 264).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 276) := by decide +kernel

private theorem areaRootpmmppmppmmSlice23 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 276) ((stepsRootpmmppmppmm.drop 276).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 288) := by decide +kernel

private theorem areaRootpmmppmppmmSlice24 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 288) ((stepsRootpmmppmppmm.drop 288).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 300) := by decide +kernel

private theorem areaRootpmmppmppmmSlice25 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 300) ((stepsRootpmmppmppmm.drop 300).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 312) := by decide +kernel

private theorem areaRootpmmppmppmmSlice26 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 312) ((stepsRootpmmppmppmm.drop 312).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 324) := by decide +kernel

private theorem areaRootpmmppmppmmSlice27 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 324) ((stepsRootpmmppmppmm.drop 324).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 336) := by decide +kernel

private theorem areaRootpmmppmppmmSlice28 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 336) ((stepsRootpmmppmppmm.drop 336).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 348) := by decide +kernel

private theorem areaRootpmmppmppmmSlice29 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 348) ((stepsRootpmmppmppmm.drop 348).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 360) := by decide +kernel

private theorem areaRootpmmppmppmmSlice30 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 360) ((stepsRootpmmppmppmm.drop 360).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 372) := by decide +kernel

private theorem areaRootpmmppmppmmSlice31 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 372) ((stepsRootpmmppmppmm.drop 372).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 384) := by decide +kernel

private theorem areaRootpmmppmppmmSlice32 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 384) ((stepsRootpmmppmppmm.drop 384).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 396) := by decide +kernel

private theorem areaRootpmmppmppmmSlice33 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 396) ((stepsRootpmmppmppmm.drop 396).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 408) := by decide +kernel

private theorem areaRootpmmppmppmmSlice34 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 408) ((stepsRootpmmppmppmm.drop 408).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 420) := by decide +kernel

private theorem areaRootpmmppmppmmSlice35 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 420) ((stepsRootpmmppmppmm.drop 420).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 432) := by decide +kernel

private theorem areaRootpmmppmppmmSlice36 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 432) ((stepsRootpmmppmppmm.drop 432).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 444) := by decide +kernel

private theorem areaRootpmmppmppmmSlice37 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 444) ((stepsRootpmmppmppmm.drop 444).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 456) := by decide +kernel

private theorem areaRootpmmppmppmmSlice38 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 456) ((stepsRootpmmppmppmm.drop 456).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 468) := by decide +kernel

private theorem areaRootpmmppmppmmSlice39 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 468) ((stepsRootpmmppmppmm.drop 468).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 480) := by decide +kernel

private theorem areaRootpmmppmppmmSlice40 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 480) ((stepsRootpmmppmppmm.drop 480).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 492) := by decide +kernel

private theorem areaRootpmmppmppmmSlice41 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 492) ((stepsRootpmmppmppmm.drop 492).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 504) := by decide +kernel

private theorem areaRootpmmppmppmmSlice42 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 504) ((stepsRootpmmppmppmm.drop 504).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 516) := by decide +kernel

private theorem areaRootpmmppmppmmSlice43 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 516) ((stepsRootpmmppmppmm.drop 516).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 528) := by decide +kernel

private theorem areaRootpmmppmppmmSlice44 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 528) ((stepsRootpmmppmppmm.drop 528).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 540) := by decide +kernel

private theorem areaRootpmmppmppmmSlice45 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 540) ((stepsRootpmmppmppmm.drop 540).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 552) := by decide +kernel

private theorem areaRootpmmppmppmmSlice46 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 552) ((stepsRootpmmppmppmm.drop 552).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 564) := by decide +kernel

private theorem areaRootpmmppmppmmSlice47 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 564) ((stepsRootpmmppmppmm.drop 564).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 576) := by decide +kernel

private theorem areaRootpmmppmppmmSlice48 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 576) ((stepsRootpmmppmppmm.drop 576).take 12) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 588) := by decide +kernel

private theorem areaRootpmmppmppmmSlice49 :
    runArea tableRootpmmppmppmm (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 588) ((stepsRootpmmppmppmm.drop 588).take 2) =
      some (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 590) := by decide +kernel

theorem recordsRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : RecordsHold A recordsRootpmmppmppmm := by
  have hsigns := signsRootpmmppmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmppmm_sound S hp) (ancestorsRootpmmppmppmm_sound S hp) seedsRootpmmppmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 12) :=
    S.run_area hsigns hbase areaRootpmmppmppmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 24) :=
    S.run_area hsigns h0 areaRootpmmppmppmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 36) :=
    S.run_area hsigns h1 areaRootpmmppmppmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 48) :=
    S.run_area hsigns h2 areaRootpmmppmppmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 60) :=
    S.run_area hsigns h3 areaRootpmmppmppmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 72) :=
    S.run_area hsigns h4 areaRootpmmppmppmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 84) :=
    S.run_area hsigns h5 areaRootpmmppmppmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 96) :=
    S.run_area hsigns h6 areaRootpmmppmppmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 108) :=
    S.run_area hsigns h7 areaRootpmmppmppmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 120) :=
    S.run_area hsigns h8 areaRootpmmppmppmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 132) :=
    S.run_area hsigns h9 areaRootpmmppmppmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 144) :=
    S.run_area hsigns h10 areaRootpmmppmppmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 156) :=
    S.run_area hsigns h11 areaRootpmmppmppmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 168) :=
    S.run_area hsigns h12 areaRootpmmppmppmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 180) :=
    S.run_area hsigns h13 areaRootpmmppmppmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 192) :=
    S.run_area hsigns h14 areaRootpmmppmppmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 204) :=
    S.run_area hsigns h15 areaRootpmmppmppmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 216) :=
    S.run_area hsigns h16 areaRootpmmppmppmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 228) :=
    S.run_area hsigns h17 areaRootpmmppmppmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 240) :=
    S.run_area hsigns h18 areaRootpmmppmppmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 252) :=
    S.run_area hsigns h19 areaRootpmmppmppmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 264) :=
    S.run_area hsigns h20 areaRootpmmppmppmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 276) :=
    S.run_area hsigns h21 areaRootpmmppmppmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 288) :=
    S.run_area hsigns h22 areaRootpmmppmppmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 300) :=
    S.run_area hsigns h23 areaRootpmmppmppmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 312) :=
    S.run_area hsigns h24 areaRootpmmppmppmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 324) :=
    S.run_area hsigns h25 areaRootpmmppmppmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 336) :=
    S.run_area hsigns h26 areaRootpmmppmppmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 348) :=
    S.run_area hsigns h27 areaRootpmmppmppmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 360) :=
    S.run_area hsigns h28 areaRootpmmppmppmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 372) :=
    S.run_area hsigns h29 areaRootpmmppmppmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 384) :=
    S.run_area hsigns h30 areaRootpmmppmppmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 396) :=
    S.run_area hsigns h31 areaRootpmmppmppmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 408) :=
    S.run_area hsigns h32 areaRootpmmppmppmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 420) :=
    S.run_area hsigns h33 areaRootpmmppmppmmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 432) :=
    S.run_area hsigns h34 areaRootpmmppmppmmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 444) :=
    S.run_area hsigns h35 areaRootpmmppmppmmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 456) :=
    S.run_area hsigns h36 areaRootpmmppmppmmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 468) :=
    S.run_area hsigns h37 areaRootpmmppmppmmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 480) :=
    S.run_area hsigns h38 areaRootpmmppmppmmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 492) :=
    S.run_area hsigns h39 areaRootpmmppmppmmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 504) :=
    S.run_area hsigns h40 areaRootpmmppmppmmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 516) :=
    S.run_area hsigns h41 areaRootpmmppmppmmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 528) :=
    S.run_area hsigns h42 areaRootpmmppmppmmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 540) :=
    S.run_area hsigns h43 areaRootpmmppmppmmSlice44
  have h45 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 552) :=
    S.run_area hsigns h44 areaRootpmmppmppmmSlice45
  have h46 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 564) :=
    S.run_area hsigns h45 areaRootpmmppmppmmSlice46
  have h47 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 576) :=
    S.run_area hsigns h46 areaRootpmmppmppmmSlice47
  have h48 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 588) :=
    S.run_area hsigns h47 areaRootpmmppmppmmSlice48
  have h49 : RecordsHold A (recordsThrough seedsRootpmmppmppmm stepsRootpmmppmppmm 590) :=
    S.run_area hsigns h48 areaRootpmmppmppmmSlice49
  exact h49

def factorsRootpmmppmppmm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 23 6 536 1,[((-9742023313892649/125000000000000000),[]),((96995974529/125000000000),[0,1]),((-96995974529/125000000000),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.quadArea (0,2,6,1) true (.original (.scalar 61)) [5] 500 536 602 660,[((-14385872073/200000000000),[]),((-309597/500000),[0,1]),((309597/500000),[0,6]),((174955648729/250000000000),[1,7])]⟩,
   ⟨.quadArea (0,2,8,1) true (.original (.scalar 61)) [5] 10 536 4 642,[((-36771177/1000000000),[]),((-25373/50000),[0,1]),((25373/50000),[0,10]),((174955648729/250000000000),[1,11])]⟩,
   ⟨.quadArea (6,7,1,0) true (.original (.scalar 554)) [5] 32 663 602 3,[((-29496531/1000000000),[]),((-73781/500000),[0,6]),((298281/500000),[0,8]),((73781/500000),[6,9]),((-73781/500000),[7,8])]⟩,
   ⟨.quadArea (1,0,8,6) false (.original (.scalar 63)) [5] 4 602 672 528,[((-3899261337/125000000000),[]),((418277/500000),[0,6]),((-285463/500000),[0,10]),((-285463/500000),[6,11]),((285463/500000),[7,10])]⟩,
   ⟨.quadArea (3,7,0,6) true (.original (.scalar 189)) [5] 673 53 13 663,[((-27771567/1000000000),[]),((22777/200000),[2,8]),((449/1000),[6,9]),((-449/1000),[7,8]),((-22777/200000),[9])]⟩,
   ⟨.quadArea (3,7,0,8) true (.original (.scalar 89)) [5,6] 673 668 531 605,[((-87727393963/1000000000000),[]),((1241480121/7812500000),[2,8]),((-93/125),[8,11]),((-1241480121/7812500000),[9]),((93/125),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,61,24,2,568,536,0,0⟩,[((151705648729/250000000000),[0,1]),((-174955648729/250000000000),[0,4]),((-174955648729/250000000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,548,671,18,12,0,0,3⟩,[((-93/1000),[0]),((343043/500000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,0,2,false⟩,86,55,54,426,506,6,10⟩,[((-5040027289911/250000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((125420591827/250000000000),[1,7]),((-98907/1000000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(3,4,8),6,4,8,false⟩,86,55,54,426,456,0,0⟩,[((-93/1000),[]),((93/1000),[2,3]),((-93/1000),[2,10]),((-125420591827/250000000000),[3,7]),((102170591827/250000000000),[3,11]),((125420591827/250000000000),[6]),((-125420591827/250000000000),[6,11]),((125420591827/250000000000),[7,10]),((-102170591827/250000000000),[10]),((93/1000),[11])]⟩,
   ⟨.endpoint (2,4,6) false 596,[((199097/500000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (3,6,8) true 88,[((146572583239/500000000000),[]),(1,[2,6]),((-1),[2,10]),((-1),[6,11]),((-1),[7]),(1,[7,10]),(1,[11])]⟩,
   ⟨.endpoint (0,6,8) false 123,[((520233/1000000),[]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,4) true 534,[((171683/250000),[]),((-1),[1]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 40,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 680,[((-373029/1000000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,5) true 666,[((-172913/500000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 38,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 48,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,8) false 46,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,8) true 456,[((715093/1000000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 51,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,6,7) false 53,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (3,6,8) true 54,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,9) false 669,[((-109991/1000000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,7,9) false 56,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) false 55,[((-93/1000),[]),((-1),[3,7]),(1,[3,11]),(1,[6]),((-1),[6,11]),(1,[7,10]),((-1),[10])]⟩,
   ⟨.endpoint (1,2,3) true 664,[((-111577/250000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 24,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,8) false 674,[((-194701/500000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,4,7) false 28,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 30,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 35,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 32,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 637,[((-285269/1000000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 506,[((-395389/1000000),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,8) false 531,[((-46613/125000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 12,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) false 13,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,4,6) false 649,[((-72897/250000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,8,9) true 21,[((-428087/1000000),[]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (0,5,7) true 18,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 17,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,2) true false (.original (.scalar 82)),[((-50447349529/125000000000),[0]),((-77427650471/125000000000),[0,1]),((1023/1000),[0,3]),((1023/1000),[1]),((-50447349529/125000000000),[1,2])]⟩,
   ⟨.pentagon (1,2,8,6,9) true true (.original (.scalar 80)),[((-500718805341/1000000000000),[0,1]),((1023/1000),[0,6]),((-522281194659/1000000000000),[0,12]),((1023/1000),[1,7]),((-522281194659/1000000000000),[1,13])]⟩,
   ⟨.pentagon (4,1,0,2,8) true false (.original (.scalar 79)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((26755164033/100000000000),[1]),((75544835967/100000000000),[1,11]),((26755164033/100000000000),[3,11]),((-26755164033/100000000000),[10])]⟩,
   ⟨.pentagon (7,1,0,2,8) true false (.original (.scalar 591)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((571419/1000000),[1,9]),((451581/1000000),[1,11]),((571419/1000000),[8,11]),((-571419/1000000),[9,10])]⟩,
   ⟨.pentagon (9,1,0,2,8) true false (.original (.scalar 81)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((66174059517/100000000000),[1,11]),((36125940483/100000000000),[1,13]),((-36125940483/100000000000),[10,13]),((36125940483/100000000000),[11,12])]⟩,
   ⟨.pentagon (9,1,0,2,8) true true (.original (.scalar 85)),[((-1023/1000),[0,1]),((3034014903/10000000000),[0,10]),((7195985097/10000000000),[0,12]),((1023/1000),[1,13]),((-3034014903/10000000000),[10,13]),((3034014903/10000000000),[11,12])]⟩,
   ⟨.pentagon (8,6,1,0,2) true false (.original (.scalar 125)),[((1023/1000),[1,7]),((-663333/1000000),[1,11])]⟩,
   ⟨.pentagon (8,6,4,9,0) true false (.original (.scalar 123)),[((1023/1000),[6,13]),((-1023/1000),[7,12]),((-502767/1000000),[10,13]),((502767/1000000),[11,12])]⟩,
   ⟨.pentagon (4,9,0,6,3) true false (.original (.scalar 87)),[((-153278517203/250000000000),[]),((153278517203/250000000000),[2,3]),((102471482797/250000000000),[2,6]),((-1023/1000),[2,12]),((-153278517203/250000000000),[3,7]),((153278517203/250000000000),[6]),((-1023/1000),[6,13]),((-102471482797/250000000000),[7]),((1023/1000),[7,12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.quadSupport (2,6,4,1) false (.original (.scalar 596)) [7] (.opposite [7] [7] 12),[((-199097/500000),[0,1]),((279/250),[0,3]),((-358903/500000),[0,6]),((279/250),[1]),((-358903/500000),[1,7])]⟩,
   ⟨.quadSupport (8,9,1,2) false (.original (.scalar 81)) [7] (.opposite [] [7] (149/20)),[((-13857/20000),[0,1]),((13857/20000),[0,10]),((66174059517/100000000000),[1,11]),((3110940483/100000000000),[1,13]),((-3110940483/100000000000),[10,13]),((3110940483/100000000000),[11,12])]⟩,
   ⟨.quadSupport (3,4,1,6) true (.original (.scalar 95)) [7] (.opposite [] [7] (149/20)),[((-377167/1000000),[]),((377167/1000000),[0]),((315683/1000000),[0,3]),((-13857/20000),[0,6]),((377167/1000000),[2,3]),((-13857/20000),[3,7]),((13857/20000),[6])]⟩,
   ⟨.quadSupport (3,9,1,8) true (.original (.scalar 90)) [6,7] (.opposite [6] [7] 12),[((106065174401/250000000000),[0]),((-279/250),[0,10]),((172934825599/250000000000),[0,12]),((106065174401/250000000000),[2,12]),((279/250),[10,13]),((-279/250),[11,12]),((-106065174401/250000000000),[13])]⟩,
   ⟨.quadSupport (3,4,7,2) false (.original (.scalar 678)) [6] (.opposite [6] [] (149/20)),[((-136733/500000),[]),((136733/500000),[1]),((52423/125000),[1,2]),((-13857/20000),[1,9]),((136733/500000),[2,3]),((-13857/20000),[2,8]),((13857/20000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [6] true (.standard 0),(0,3,8),(0,2,3),(2,3,8),false,true,false,(2697/5000),531,64⟩,[((-8155207654204877/31250000000000000),[]),((-5203/31250),[1,2]),((2697/5000),[1,11]),((174955648729/250000000000),[2,10]),((-174955648729/250000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,6,4,9) [7] true (.standard 0),(1,6,9),(1,4,6),(1,4,9),true,false,true,(2697/5000),637,78⟩,[((-156385345410130629/1000000000000000000),[]),((-254131/1000000),[0,3]),((-294072083441/1000000000000),[0,6]),((548203083441/1000000000000),[0,12]),((-285269/1000000),[3,7]),((2697/5000),[3,13]),((285269/1000000),[6]),((8803083441/1000000000000),[6,13]),((-8803083441/1000000000000),[7,12]),((-2697/5000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (3,4,9,7,2) true,(2,3,4),(2,3,7),(3,4,7),true,true,true,(1023/1000),82,639⟩,[((406791160822479/3125000000000000),[]),((2128/3125),[1]),((-7692349529/125000000000),[1,2]),((-77427650471/125000000000),[1,9]),((-8551/25000),[2,3]),((50447349529/125000000000),[2,8]),((1023/1000),[3,9]),((-1023/1000),[8]),((-50447349529/125000000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (3,4,9,7,2) true,(2,3,4),(2,3,7),(3,4,7),true,true,true,(1023/1000),534,83⟩,[((905034665557173/1953125000000000),[]),((2720642469/7812500000),[1]),((-273236219/7812500000),[1,2]),((-78317/250000),[1,9]),((-5271545031/7812500000),[2,3]),((177433/250000),[2,8]),((1023/1000),[3,9]),((-1023/1000),[8]),((-177433/250000),[9])]⟩]

def polynomialsRootpmmppmppmm : List Polynomial := factorsRootpmmppmppmm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : ∀ p ∈ polynomialsRootpmmppmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmppmm_sound S hp) (signsRootpmmppmppmm_sound S hp) (recordsRootpmmppmppmm_sound S hp)
  decide +kernel

def midRootpmmppmppmm : Box := [((528203/1000000),(418277/500000)),((104617/250000),(418277/500000)),((93/250),(418277/500000)),((46647/125000),(340081/500000)),((37343/250000),(140423/250000)),((40923/250000),(36001/62500)),((595877/1000000),(171459/200000)),((3961/12500),(690713/1000000)),((3022/15625),(11153/20000)),((486509/1000000),(418277/500000)),((356243/500000),1),((1737/15625),(449289/1000000)),((1737/15625),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmppmm : Box := [((528203/1000000),(833991/1000000)),((118521/250000),(833991/1000000)),((518719/1000000),(833991/1000000)),((46647/125000),(16793/25000)),((20221/125000),(26547/50000)),((88453/500000),(140179/250000)),((9722/15625),(171459/200000)),((21981/62500),(621977/1000000)),((3022/15625),(131893/250000)),((105601/200000),(833991/1000000)),((356243/500000),1),((11151/100000),(444589/1000000)),((11151/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmppmm : List Cut := [
   ⟨38,1,true,(1477/3125)⟩,
   ⟨38,2,true,(1477/3125)⟩,
   ⟨40,2,true,(60509/125000)⟩,
   ⟨23,3,false,(336009/500000)⟩,
   ⟨32,11,false,(27947/62500)⟩,
   ⟨34,0,false,(834181/1000000)⟩,
   ⟨31,4,false,(56091/100000)⟩,
   ⟨31,5,false,(574063/1000000)⟩,
   ⟨28,9,false,(834181/1000000)⟩,
   ⟨46,4,true,(149439/1000000)⟩,
   ⟨41,5,true,(165339/1000000)⟩,
   ⟨42,7,false,(312087/500000)⟩,
   ⟨19,4,false,(535321/1000000)⟩,
   ⟨50,2,false,(834181/1000000)⟩,
   ⟨49,1,false,(834181/1000000)⟩,
   ⟨66,2,true,(499771/1000000)⟩,
   ⟨68,8,false,(135279/250000)⟩,
   ⟨7,5,false,(8967/15625)⟩,
   ⟨8,4,true,(20221/125000)⟩,
   ⟨9,7,true,(348111/1000000)⟩,
   ⟨10,6,true,(119489/200000)⟩,
   ⟨39,11,true,(55743/500000)⟩,
   ⟨38,1,true,(7406/15625)⟩,
   ⟨44,12,true,(55743/500000)⟩,
   ⟨23,3,false,(671741/1000000)⟩,
   ⟨32,11,false,(444779/1000000)⟩,
   ⟨34,0,false,(166801/200000)⟩,
   ⟨31,5,false,(112157/200000)⟩,
   ⟨28,9,false,(166801/200000)⟩,
   ⟨41,5,true,(86923/500000)⟩,
   ⟨47,5,true,(174167/1000000)⟩,
   ⟨36,9,true,(520753/1000000)⟩,
   ⟨29,6,true,(621367/1000000)⟩,
   ⟨42,2,true,(257269/500000)⟩,
   ⟨42,7,false,(31107/50000)⟩,
   ⟨19,4,false,(106217/200000)⟩,
   ⟨50,2,false,(166801/200000)⟩,
   ⟨49,1,false,(166801/200000)⟩,
   ⟨68,8,false,(530009/1000000)⟩,
   ⟨9,7,true,(175461/500000)⟩,
   ⟨39,11,true,(11151/100000)⟩,
   ⟨38,1,true,(118521/250000)⟩,
   ⟨44,12,true,(11151/100000)⟩,
   ⟨23,3,false,(16793/25000)⟩,
   ⟨32,11,false,(444603/1000000)⟩,
   ⟨34,0,false,(833991/1000000)⟩,
   ⟨31,5,false,(140179/250000)⟩,
   ⟨28,9,false,(833991/1000000)⟩,
   ⟨41,5,true,(35247/200000)⟩,
   ⟨36,9,true,(526657/1000000)⟩,
   ⟨29,6,true,(12443/20000)⟩,
   ⟨42,2,true,(517817/1000000)⟩,
   ⟨42,7,false,(621989/1000000)⟩,
   ⟨19,4,false,(10619/20000)⟩,
   ⟨50,2,false,(833991/1000000)⟩,
   ⟨49,1,false,(833991/1000000)⟩,
   ⟨68,8,false,(528033/1000000)⟩,
   ⟨9,7,true,(70307/200000)⟩,
   ⟨32,11,false,(444589/1000000)⟩,
   ⟨41,5,true,(88383/500000)⟩,
   ⟨36,9,true,(263871/500000)⟩,
   ⟨29,6,true,(9722/15625)⟩,
   ⟨42,2,true,(129633/250000)⟩,
   ⟨42,7,false,(621977/1000000)⟩,
   ⟨19,4,false,(26547/50000)⟩,
   ⟨68,8,false,(527663/1000000)⟩,
   ⟨9,7,true,(87917/250000)⟩,
   ⟨41,5,true,(176881/1000000)⟩,
   ⟨36,9,true,(13199/25000)⟩,
   ⟨42,2,true,(518687/1000000)⟩,
   ⟨68,8,false,(527587/1000000)⟩,
   ⟨9,7,true,(21981/62500)⟩,
   ⟨41,5,true,(88453/500000)⟩,
   ⟨36,9,true,(105601/200000)⟩,
   ⟨42,2,true,(518719/1000000)⟩,
   ⟨68,8,false,(131893/250000)⟩]

theorem midRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : midRootpmmppmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : boxRootpmmppmppmm.Holds x := by
  have hb := midRootpmmppmppmm_sound S hp
  have hf := factorsRootpmmppmppmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(166801/200000)),((7406/15625),(834181/1000000)),((499771/1000000),(834181/1000000)),((46647/125000),(671741/1000000)),((20221/125000),(535321/1000000)),((174167/1000000),(112157/200000)),((119489/200000),(171459/200000)),((348111/1000000),(312087/500000)),((3022/15625),(135279/250000)),((520753/1000000),(166801/200000)),((356243/500000),1),((55743/500000),(444779/1000000)),((55743/500000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(833991/1000000)),((118521/250000),(833991/1000000)),((129633/250000),(833991/1000000)),((46647/125000),(16793/25000)),((20221/125000),(10619/20000)),((88383/500000),(140179/250000)),((9722/15625),(171459/200000)),((70307/200000),(621977/1000000)),((3022/15625),(528033/1000000)),((263871/500000),(833991/1000000)),((356243/500000),1),((11151/100000),(444589/1000000)),((11151/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528203/1000000),(833991/1000000)),((118521/250000),(833991/1000000)),((518719/1000000),(833991/1000000)),((46647/125000),(16793/25000)),((20221/125000),(26547/50000)),((88453/500000),(140179/250000)),((9722/15625),(171459/200000)),((21981/62500),(621977/1000000)),((3022/15625),(131893/250000)),((105601/200000),(833991/1000000)),((356243/500000),1),((11151/100000),(444589/1000000)),((11151/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmppmm.drop 64).take 12) (by decide +kernel)
  exact b2

def combinationRootpmmppmppmm : Combination := ⟨[.coordinate 11 true,.coordinate 1 false,.coordinate 0 true,.coordinate 12 false,.physical 49,.coordinate 1 true,.coordinate 6 true,.coordinate 13 false,.coordinate 12 true,.coordinate 9 false,.coordinate 2 true,.coordinate 0 false,.coordinate 6 false,.coordinate 3 true,.coordinate 7 true,.coordinate 8 true,.coordinate 10 true,.coordinate 3 false,.coordinate 7 false,.physical 48,.physical 50,.coordinate 2 false,.coordinate 9 true,.coordinate 13 true,.coordinate 10 false,.coordinate 11 false,.physical 39,.physical 45,.physical 17,.physical 16,.physical 18,.physical 30,.physical 24,.physical 22,.physical 26,.physical 12,.physical 37,.physical 20,.coordinate 8 false,.physical 28,.physical 35,.physical 33,.physical 21,.physical 36,.physical 29,.physical 42,.physical 43,.physical 13,.physical 25,.physical 27,.physical 11,.physical 0,.physical 1,.physical 2,.physical 3,.physical 4,.physical 5,.physical 6,.physical 61,.physical 62,.physical 63,.physical 64,.physical 60,.physical 67,.physical 65,.physical 69,.physical 14,.physical 15,.physical 53,.physical 55,.physical 56,.physical 51,.physical 57,.physical 54,.physical 59,.physical 58,.physical 52],
   [(12,[0,1]),
    (1,[2,3,4]),
    (10,[5,6,7]),
    (1,[5,7,8]),
    (1,[5,7,9]),
    (4,[10,11,12]),
    (3,[1,4,10]),
    (5,[3,13,14]),
    (7,[11,13,15]),
    (19,[7,13,16]),
    (19,[0,13,17]),
    (7,[0,13,18]),
    (3,[7,8,13]),
    (1,[7,13,17]),
    (4,[7,13,19]),
    (34,[6,14,20]),
    (1,[6,7,15]),
    (8,[6,16,20]),
    (3,[6,11,20]),
    (23,[6,17,20]),
    (10,[6,12,20]),
    (34,[4,6,18]),
    (8,[6,7,19]),
    (20,[1,12,14]),
    (4,[1,4,14]),
    (37,[11,12,15]),
    (1,[7,15,21]),
    (1,[7,15,20]),
    (2,[8,21,22]),
    (11,[11,12,22]),
    (3,[12,21,22]),
    (30,[12,17,22]),
    (1,[3,4,22]),
    (19,[8,11,16]),
    (11,[11,12,16]),
    (7,[11,16,20]),
    (2,[0,1,23]),
    (6,[0,17,23]),
    (3,[0,1,21]),
    (3,[0,1,12]),
    (3,[0,1,18]),
    (3,[0,1,4]),
    (4,[8,8,11]),
    (3,[8,11,12]),
    (1,[7,8,21]),
    (11,[8,19,21]),
    (1,[1,7,23]),
    (8,[1,11,18]),
    (16,[1,9,11]),
    (11,[11,17,20]),
    (18,[11,12,19]),
    (5,[11,19,20]),
    (3,[1,9,21]),
    (1,[1,9,17]),
    (41,[1,18,18]),
    (10,[1,9,18]),
    (25,[1,18,24]),
    (1,[1,7,20]),
    (24,[17,17,18]),
    (5,[9,17,17]),
    (8,[17,18,18]),
    (15,[3,17,20]),
    (8,[4,9,12]),
    (7,[7,18,19]),
    (1,[7,9,19]),
    (6,[3,20,25]),
    (1,[7,7,19]),
    (4,[26]),
    (32,[6,26]),
    (9,[23,26]),
    (7,[1,26]),
    (16,[17,26]),
    (3,[18,26]),
    (3,[3,26]),
    (8,[20,27]),
    (60,[18,28]),
    (52,[0,29]),
    (3,[4,30]),
    (2,[7,31]),
    (4,[32]),
    (6,[2,32]),
    (4,[13,32]),
    (4,[6,32]),
    (1,[25,32]),
    (25,[33]),
    (5,[2,33]),
    (4,[5,33]),
    (43,[10,33]),
    (3,[8,33]),
    (10,[12,33]),
    (41,[18,33]),
    (34,[18,34]),
    (7,[7,35]),
    (5,[17,36]),
    (41,[37]),
    (6,[13,37]),
    (64,[6,37]),
    (3,[22,37]),
    (14,[37,38]),
    (100,[25,37]),
    (15,[3,37]),
    (4,[6,39]),
    (1,[14,39]),
    (5,[40]),
    (11,[6,40]),
    (1,[8,40]),
    (3,[23,40]),
    (2,[21,40]),
    (2,[17,40]),
    (12,[18,40]),
    (9,[41]),
    (26,[6,41]),
    (15,[14,41]),
    (15,[23,41]),
    (5,[17,41]),
    (7,[42]),
    (6,[6,42]),
    (1,[8,42]),
    (3,[23,42]),
    (16,[11,42]),
    (1,[17,42]),
    (14,[18,42]),
    (20,[43]),
    (11,[5,43]),
    (1,[8,43]),
    (6,[23,43]),
    (30,[44]),
    (16,[5,44]),
    (51,[10,44]),
    (19,[13,44]),
    (10,[6,44]),
    (7,[14,44]),
    (10,[23,44]),
    (3,[3,44]),
    (8,[45]),
    (54,[6,45]),
    (8,[16,45]),
    (7,[23,45]),
    (52,[1,45]),
    (13,[17,45]),
    (14,[38,45]),
    (6,[25,45]),
    (19,[3,45]),
    (6,[20,46]),
    (5,[4,47]),
    (2,[4,48]),
    (3,[4,49]),
    (3,[7,50]),
    (7,[7,51]),
    (4,[20,52]),
    (1,[4,53]),
    (3,[7,54]),
    (5,[7,55]),
    (12,[7,56]),
    (1,[20,57]),
    (5,[7,58]),
    (1,[20,59]),
    (28,[7,60]),
    (1,[7,61]),
    (3,[2,62]),
    (11,[10,62]),
    (16,[22,62]),
    (19,[16,62]),
    (3,[8,62]),
    (1,[23,62]),
    (10,[12,62]),
    (9,[19,62]),
    (33,[63]),
    (1,[7,64]),
    (3,[65]),
    (2,[6,66]),
    (11,[38,66]),
    (10,[3,66]),
    (16,[20,67]),
    (9,[7,68]),
    (5,[20,69]),
    (5,[7,70]),
    (9,[7,71]),
    (10,[20,72]),
    (1,[20,73]),
    (10,[4,74]),
    (1,[4,75]),
    (4,[20,76])]⟩

theorem terminalRootpmmppmppmm_checked : combinationRootpmmppmppmm.check polynomialsRootpmmppmppmm boxRootpmmppmppmm = true := by decide +kernel

theorem caseRootpmmppmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmppmm) : False :=
  Combination.false_of_check (boxRootpmmppmppmm_sound S hp) (factorsRootpmmppmppmm_sound S hp) terminalRootpmmppmppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
