module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmppp

/-! Exact signed and affine deductions for rootpmmppmpppp. -/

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

def pathRootpmmppmpppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) true,Bracket.fact (1,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,6) true]

def inputRootpmmppmpppp : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : inputRootpmmppmpppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmppp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp))) (boxRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmpppp : List SignStep := [
   .box (0,5,8) false (52697194307/1000000000000),
   .box (0,6,8) false (9662621211/1000000000000),
   .box (0,6,9) true (-44654791573/500000000000),
   .box (0,7,8) false (-143041777541/1000000000000),
   .box (1,4,5) false (-1379817817/250000000000),
   .box (2,3,5) true (-1920274033/1000000000000),
   .box (2,4,5) true (1707/20000),
   .box (2,4,7) true (38273/500000),
   .box (3,5,9) false (2959965903/125000000000),
   .box (4,5,8) true (344352667/200000000000),
   .box (4,7,8) true (5353426887/125000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,5,7,8⟩ (Bracket.fact (6,5,8) true),
   .plucker ⟨6,1,4,7,8⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,8) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true),
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (166052185937/250000000000) .box]

def tableRootpmmppmpppp : List SFact := conclusions (initial ++ pathRootpmmppmpppp) traceRootpmmppmpppp

theorem signsRootpmmppmpppp_checked :
    replaySigns inputRootpmmppmpppp (initial ++ pathRootpmmppmpppp) traceRootpmmppmpppp = some tableRootpmmppmpppp := by decide +kernel

theorem signsRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : AllHold (SFact.Holds V) tableRootpmmppmpppp :=
  S.stage_signs hp (inputRootpmmppmpppp_sound S hp) signsRootpmmppmpppp_checked

def seedsRootpmmppmpppp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.floor (0,2,3) true,(48916233/250000000)),
   (.floor (0,2,4) true,(525981/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(310377/1000000)⟩ 1,(310377/1000000)),
   (.ancestor ⟨69,true,(171651/500000)⟩ 2,(171651/500000)),
   (.floor (1,2,4) true,(525981/1000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(173331/1000000)⟩ 3,(173331/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.ancestor ⟨146,true,(142869/500000)⟩ 4,(142869/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(31973/250000)⟩ 5,(31973/250000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 6,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(319001/1000000)⟩ 7,(319001/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 9,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.ancestor ⟨378,true,(56917/200000)⟩ 10,(56917/200000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.ancestor ⟨467,true,(49869/500000)⟩ 11,(49869/500000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.ancestor ⟨469,true,(125557/1000000)⟩ 12,(125557/1000000)),
   (.ancestor ⟨478,true,(291323/1000000)⟩ 13,(291323/1000000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(311557/1000000)⟩ 14,(311557/1000000)),
   (.ancestor ⟨678,true,(19717/200000)⟩ 15,(19717/200000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.ancestor ⟨789,true,(50087/500000)⟩ 16,(50087/500000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 17,(12089/15625)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,3,4) true .box,(201083767/250000000)),
   (.ancestor ⟨37,false,(76267/100000)⟩ 18,(76267/100000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,8) false .box,(944378035231/1000000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,9) true .box,(271470765393/500000000000)),
   (.cap (1,4,6) false .box,(3732086459/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(474019/1000000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(843756194689/1000000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootpmmppmpppp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨67,true,(310377/1000000)⟩,
   ⟨69,true,(171651/500000)⟩,
   ⟨126,true,(173331/1000000)⟩,
   ⟨146,true,(142869/500000)⟩,
   ⟨156,true,(31973/250000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨189,true,(319001/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨378,true,(56917/200000)⟩,
   ⟨467,true,(49869/500000)⟩,
   ⟨469,true,(125557/1000000)⟩,
   ⟨478,true,(291323/1000000)⟩,
   ⟨489,true,(311557/1000000)⟩,
   ⟨678,true,(19717/200000)⟩,
   ⟨789,true,(50087/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(76267/100000)⟩]

theorem seedsRootpmmppmpppp_checked :
    (seedsRootpmmppmpppp.all (fun (b,v) => b.check inputRootpmmppmpppp tableRootpmmppmpppp ancestorsRootpmmppmpppp v)) = true := by decide +kernel

private theorem ancestorRootpmmppmppppValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue1 :
    recordAt recordsRootpmmppmppp 215 = (⟨67,true,(310377/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue2 :
    recordAt recordsRootpmmppmppp 20 = (⟨69,true,(171651/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue3 :
    recordAt recordsRootpmmppmppp 108 = (⟨126,true,(173331/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue4 :
    recordAt recordsRootpmmppmppp 211 = (⟨146,true,(142869/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue5 :
    recordAt recordsRootpmmppmppp 180 = (⟨156,true,(31973/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue6 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue7 :
    recordAt recordsRootpmmppmppp 171 = (⟨189,true,(319001/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue9 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue10 :
    recordAt recordsRootpmmppmppp 187 = (⟨378,true,(56917/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue11 :
    recordAt recordsRootpmmppmppp 210 = (⟨467,true,(49869/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue12 :
    recordAt recordsRootpmmppmppp 204 = (⟨469,true,(125557/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue13 :
    recordAt recordsRootpmmppmppp 213 = (⟨478,true,(291323/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue14 :
    recordAt recordsRootpmmppmppp 209 = (⟨489,true,(311557/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue15 :
    recordAt recordsRootpmmppmppp 176 = (⟨678,true,(19717/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue16 :
    recordAt recordsRootpmmppmppp 146 = (⟨789,true,(50087/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue17 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmppppValue18 :
    recordAt recordsRootpmmppmppp 157 = (⟨37,false,(76267/100000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : RecordsHold A ancestorsRootpmmppmpppp := by
  intro i hi
  have h : i < 19 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 135)
  · change (⟨67,true,(310377/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue1 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 215)
  · change (⟨69,true,(171651/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue2 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 20)
  · change (⟨126,true,(173331/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue3 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 108)
  · change (⟨146,true,(142869/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue4 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 211)
  · change (⟨156,true,(31973/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue5 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 180)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 131)
  · change (⟨189,true,(319001/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue7 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 171)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 136)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 127)
  · change (⟨378,true,(56917/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue10 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 187)
  · change (⟨467,true,(49869/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue11 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 210)
  · change (⟨469,true,(125557/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue12 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 204)
  · change (⟨478,true,(291323/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue13 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 213)
  · change (⟨489,true,(311557/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue14 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 209)
  · change (⟨678,true,(19717/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue15 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 176)
  · change (⟨789,true,(50087/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue16 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 146)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(76267/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmppppValue18 ▸ (S.area_record (recordsRootpmmppmppp_sound S (scope_sound (earlier := pathRootpmmppmppp) (later := pathRootpmmppmpppp) (by decide +kernel) hp)) 157)

def stepsRootpmmppmpppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [51,18,8],⟨16,false,(2168/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [56,35,8],⟨67,false,(57667/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [8,1,0,10,70],⟨35,true,(105499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [72,2,0,11,56],⟨15,true,(98757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [9,10,8,11,71],⟨35,true,(3173/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [15,26,17,20,63],⟨127,true,(108913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [30,9,38,4,67],⟨38,true,(531/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,8,9⟩)) [31,22,45,15,64],⟨249,true,(103787/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,4⟩)) [31,3,21,7,58],⟨128,true,(14971/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [48,0,29,8,27,76,57],⟨168,true,(147413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [23,73,10],⟨16,true,(319649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [32,75,28],⟨129,true,(294913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] false)) [52],⟨34,true,(124141/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] true)) [51],⟨134,true,(71109/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [83],⟨123,false,(428891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,1,9,false⟩) [51,18,8,80,54,62],⟨169,false,(470511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [53,25,12,73,13,26,46],⟨567,true,(124413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,2,8,false⟩) [57,37,14,8,7,30,33],⟨268,true,(98201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [60,32,28,75,79,87,48],⟨678,true,(101457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [63,40,26,20,21,79],⟨178,true,(26209/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [64,43,89,20,51,55,76],⟨37,false,(752283/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [64,43,89,20,84,66,30],⟨237,false,(346649/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,8,false⟩) [85,47,28,26,78,87,33],⟨278,true,(22411/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [69,48,42,41,15,78,81],⟨126,true,(195733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [90,35,8],⟨67,false,(566283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,86],⟨67,true,(310413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [89,28,49],⟨189,true,(324219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [35,36,88],⟨378,true,(287457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [74,2,0,11,90],⟨15,true,(10303/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [9,10,8,11,94],⟨35,true,(4039/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [15,26,93,20,63],⟨127,true,(56201/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [30,9,97,4,91],⟨38,true,(174221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [48,0,96,8,27,101,57],⟨168,true,(149167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 4 7 9)) [44,4,32,82,77,9,57],⟨247,true,(19293/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [92,22,33,20,32,21,59],⟨789,true,(20151/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [19,104,26,45,20,48,65],⟨467,true,(24997/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [32,100,28],⟨129,true,(149201/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [105,20,26],⟨146,true,(71497/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [105,41,88],⟨478,true,(58889/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [53,25,12,98,95,26,88],⟨567,true,(62391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [60,32,28,100,102,87,48],⟨678,true,(50853/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [63,105,26,20,21,102],⟨178,true,(65659/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [64,108,111,20,51,55,101],⟨37,false,(93973/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [64,108,111,20,84,66,30],⟨237,false,(346587/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [69,48,42,41,15,78,106],⟨126,true,(196189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [112,35,8],⟨67,false,(70723/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,109],⟨67,true,(155391/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [111,28,104],⟨189,true,(325073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [35,36,110],⟨378,true,(143853/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [99,2,0,11,112],⟨15,true,(20683/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [9,10,8,11,115],⟨35,true,(64681/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [15,26,114,20,63],⟨127,true,(112473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [30,9,118,4,113],⟨38,true,(87161/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [48,0,117,8,27,122,57],⟨168,true,(149279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [107,104,26,45,20,48,65],⟨467,true,(50013/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [32,121,28],⟨129,true,(298473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [124,20,26],⟨146,true,(143013/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [124,41,110],⟨478,true,(73683/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [53,25,12,119,116,26,110],⟨567,true,(124867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [60,32,28,121,123,87,48],⟨678,true,(50861/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [63,124,26,20,21,123],⟨178,true,(26267/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [64,127,130,20,51,55,122],⟨37,false,(187943/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [64,127,130,20,84,66,30],⟨237,false,(346583/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),6,1,2,false⟩) [69,48,42,41,15,78,125],⟨126,true,(98099/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,128],⟨67,true,(310867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [130,28,104],⟨189,true,(32509/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [35,36,129],⟨378,true,(143861/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [120,2,0,11,131],⟨15,true,(12929/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,6,7⟩)) [15,26,133,20,63],⟨127,true,(4499/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [30,9,136,4,132],⟨38,true,(174329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [48,0,135,8,27,139,57],⟨168,true,(149283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [126,104,26,45,20,48,65],⟨467,true,(1563/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [16,6,137],⟨12,true,(36179/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [36,18,140],⟨138,true,(335283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [141,20,26],⟨146,true,(17877/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [141,41,129],⟨478,true,(147377/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [53,25,12,137,134,26,129],⟨567,true,(124881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,6,8,true⟩) [60,32,28,138,140,87,48],⟨678,true,(101723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,8,false⟩) [63,141,26,20,21,140],⟨178,true,(16417/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,3,true⟩) [64,145,148,20,51,55,139],⟨37,false,(751771/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,4,8,false⟩) [64,145,148,20,64],⟨478,false,(77373/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [149,35,8],⟨67,false,(565771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,146],⟨67,true,(310881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 7)) [148,28,104],⟨189,true,(325091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [35,36,147],⟨378,true,(287723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [9,10,8,11,151],⟨35,true,(25873/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [16,9,24,4,138,155,51],⟨257,true,(55293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 4 6 7)) [144,104,26,45,20,48,65],⟨467,true,(100033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [156,6,11],⟨27,true,(148293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [157,20,26],⟨146,true,(286033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [41,64,159],⟨168,false,(464287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,6,7,false⟩) [53,25,12,137,152,26,147],⟨567,true,(124883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,7,false⟩) [151,161,11,10,9,35],⟨357,true,(84237/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [11,10,161],⟨67,true,(310883/1000000)⟩⟩]

def recordsRootpmmppmpppp : Array Endpoint := recordsThrough seedsRootpmmppmpppp stepsRootpmmppmpppp 94

theorem recordsRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : RecordsHold A recordsRootpmmppmpppp := by
  have hsigns := signsRootpmmppmpppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmpppp_sound S hp) (ancestorsRootpmmppmpppp_sound S hp) seedsRootpmmppmpppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmpppp stepsRootpmmppmpppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmppmpppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmpppp stepsRootpmmppmpppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmppmpppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmpppp stepsRootpmmppmpppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmppmpppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmpppp stepsRootpmmppmpppp 94) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmppmpppp.drop 72).take 22) (by decide +kernel)
  exact h3

def factorsRootpmmppmpppp : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,4) true (.original (.scalar 59)) [6,7] 78 15 21 31,[((-7874461551/125000000000),[]),((-820898497/12500000000),[0,1]),((820898497/12500000000),[0,10]),((-101721/125000),[1]),((10992998497/12500000000),[1,11]),((-101721/125000),[3,11]),((101721/125000),[10])]⟩,
   ⟨.quadArea (4,1,2,8) false (.original (.contact 1)) [6,7] 15 21 31 78,[((-899772071/62500000000),[]),(1,[0,1,3]),((-1),[0,1,10]),((-101721/125000),[0,3]),((101721/125000),[0,10]),((-101721/125000),[1]),((-1),[1,3,11]),(1,[1,10]),((101721/125000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,50,16,137,6,142,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,3,7),5,0,1,true⟩,149,162,11,155,0,0,2⟩,[((-93/1000),[0]),((751771/1000000),[0,4]),((-25873/200000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,1,4,true⟩,59,103,20,138,0,15,0⟩,[((93/1000),[0,1]),((9830498497/12500000000),[0,3]),((-10992998497/12500000000),[0,8]),((-93/1000),[1]),((-10992998497/12500000000),[3,9]),((10992998497/12500000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),7,4,9,false⟩,60,32,28,138,22,77,0⟩,[((93/1000),[0,3]),((-93/1000),[0,12]),((-93/1000),[1]),((93/1000),[1,13]),((-655493076669/1000000000000),[3,9]),((469493076669/1000000000000),[3,13]),((655493076669/1000000000000),[8]),((-655493076669/1000000000000),[8,13]),((655493076669/1000000000000),[9,12]),((-469493076669/1000000000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(4,7,8),6,0,2,false⟩,150,147,41,157,5,158,7⟩,[((-7538301/250000000),[]),((-101723/1000000),[1]),((77373/125000),[1,7]),((-93/1000),[1,9]),((-100033/1000000),[1,11])]⟩,
   ⟨.endpoint (2,3,8) false 30,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) false 32,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (3,6,7) false 35,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,7) false 20,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 21,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 28,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,9) true 27,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,3,7) true 9,[((-347/500),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 155,[((-25873/200000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,5,7) true 11,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 163,[((-310883/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,8) true 147,[((-101723/1000000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 47,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 48,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.relation (.quad (0,3,9,1) [5,6,7] false) true,[((-93/91),[]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,3,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[2,6]),((-1),[2,12]),((-1),[7]),(1,[13])]⟩,
   ⟨.relation (.quad (1,8,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,10]),(1,[0,12]),(1,[2,10]),((-1),[2,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.relation (.quad (1,8,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,7,5,8) [6] false) true,[((-449/1000),[]),((-1),[2,8]),(1,[2,10]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,9,7,8) [6] false) true,[((-449/1000),[]),(1,[2,10]),((-1),[2,12]),(1,[8,11]),((-1),[8,13]),((-1),[9,10]),(1,[9,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.quadSupport (4,1,2,8) false (.original (.contact 1)) [6,7] (.standard 1),[(1,[0,1,3]),((-1),[0,1,10]),((-53103/62500),[0,3]),((53103/62500),[0,10]),((-53103/62500),[1]),((-1),[1,3,11]),(1,[1,10]),((53103/62500),[1,11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,1,2,8) [6] true (.standard 0),(1,3,8),(1,2,3),(2,3,8),false,true,false,(2697/5000),143,84⟩,[((-143799861153/500000000000),[]),((130733/200000),[0]),((-335283/1000000),[0,1]),((-159191/500000),[0,10]),((-204117/1000000),[1,2]),((2697/5000),[1,11]),((428891/500000),[2,10]),((-428891/500000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,1,6) [7] true (.opposite [] [7] (149/20)),(3,4,6),(1,3,4),(1,3,6),true,true,false,(13857/20000),34,61⟩,[((-591680914347/12500000000000),[]),((11997/20000),[0]),((93/1000),[0,3]),((-13857/20000),[0,6]),((-116477079/12500000000),[2,3]),((7614602079/12500000000),[2,6]),((-1046022921/12500000000),[3,7]),((1046022921/12500000000),[6]),((-7614602079/12500000000),[7])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),61,159⟩,[((1397385023537393/12500000000000000),[]),((253367/1000000),[0]),((4447514579/12500000000),[0,3]),((-7614602079/12500000000),[0,6]),((-286033/1000000),[2,3]),((2697/5000),[2,6]),((-872102079/12500000000),[3,7]),((872102079/12500000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,6,3) [7] true (.standard 0),(1,3,9),(1,6,9),(3,6,9),true,true,false,(2697/5000),62,27⟩,[((-75740343544647/500000000000000),[]),((651/2500),[0]),((-271470765393/500000000000),[0,6]),((141270765393/500000000000),[0,12]),((2697/5000),[2,6]),((-279/1000),[2,12]),((1770765393/500000000000),[6,13]),((-2697/5000),[7]),((-1770765393/500000000000),[7,12]),((279/1000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,4,9) [6,7] true (.standard 1),(1,8,9),(1,4,8),(1,4,9),true,false,true,(53103/62500),65,21⟩,[((-57620108520139/125000000000000),[]),((-46359814063/250000000000),[0,3]),((-127140185937/250000000000),[0,10]),((347/500),[0,12]),((-166052185937/250000000000),[3,11]),((53103/62500),[3,13]),((166052185937/250000000000),[10]),((-2432/15625),[10,13]),((2432/15625),[11,12]),((-53103/62500),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,6,9) [7] true (.opposite [7] [] (149/20)),(1,8,9),(1,6,8),(1,6,9),true,false,true,(13857/20000),65,140⟩,[((-24788768473233171/250000000000000000),[]),((-7160314063/250000000000),[0,6]),((-30160435937/250000000000),[0,10]),((149283/1000000),[0,12]),((-166052185937/250000000000),[6,11]),((13857/20000),[6,13]),((166052185937/250000000000),[7,10]),((-13857/20000),[7,12]),((-543567/1000000),[10,13]),((543567/1000000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,6,9) [7] true (.opposite [7] [] (149/20)),(1,8,9),(1,6,8),(1,6,9),true,false,true,(13857/20000),153,160⟩,[((-150935525117/1000000000000),[]),((-367759/1000000),[0,6]),((-6033/62500),[0,10]),((464287/1000000),[0,12]),((-325091/1000000),[6,11]),((13857/20000),[6,13]),((325091/1000000),[7,10]),((-13857/20000),[7,12]),((-228563/1000000),[10,13]),((228563/1000000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,8,6) [7] true (.standard 0),(1,6,9),(1,8,9),(6,8,9),true,true,false,(2697/5000),27,65⟩,[((-46328559876423/250000000000000),[]),((-31202185937/250000000000),[0,6]),((-279/1000),[0,10]),((100952185937/250000000000),[0,12]),((-2697/5000),[6,11]),((166052185937/250000000000),[6,13]),((2697/5000),[7,10]),((-166052185937/250000000000),[7,12]),((-651/2500),[10,13]),((651/2500),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,7,2,8) [6] true (.standard 0),(3,7,8),(2,3,7),(2,3,8),true,true,false,(2697/5000),154,132⟩,[((-99719900509/500000000000),[]),((-251677/1000000),[1,2]),((-287723/1000000),[1,9]),((2697/5000),[1,11]),((-441489/1000000),[2,8]),((346583/500000),[2,10]),((76883/500000),[8,11]),((441489/1000000),[9]),((-76883/500000),[9,10]),((-346583/500000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,9,2,8) [6] true (.standard 0),(3,8,9),(2,3,9),(2,3,8),false,true,false,(2697/5000),39,68⟩,[((-235407978318231/1000000000000000),[]),((-651/2500),[1,2]),((2697/5000),[1,11]),((-279/1000),[1,13]),((843756194689/1000000000000),[2,10]),((-583356194689/1000000000000),[2,12]),((-304356194689/1000000000000),[10,13]),((-843756194689/1000000000000),[11]),((304356194689/1000000000000),[11,12]),((583356194689/1000000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),158,151⟩,[((-83899878903/500000000000),[]),((1023/1000),[1,7]),((-457229/1000000),[1,9]),((148293/500000),[6,9]),((-148293/500000),[7,8])]⟩]

def polynomialsRootpmmppmpppp : List Polynomial := factorsRootpmmppmpppp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : ∀ p ∈ polynomialsRootpmmppmpppp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmpppp_sound S hp) (signsRootpmmppmpppp_sound S hp) (recordsRootpmmppmpppp_sound S hp)
  decide +kernel

def midRootpmmppmpppp : Box := [((528203/1000000),(10997/12500)),((525981/1000000),(879439/1000000)),((93/250),(879759/1000000)),((525981/1000000),(10993/12500)),((36381/250000),(611331/1000000)),((162457/1000000),(599997/1000000)),((48813/100000),(171459/200000)),((317979/1000000),(699527/1000000)),((3022/15625),(602527/1000000)),((433779/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(275539/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmpppp : Box := [((90603/125000),(210781/250000)),((329791/500000),(34179/50000)),((101283/250000),(212449/500000)),((669781/1000000),(435929/500000)),((45979/250000),(1806/3125)),((99529/500000),(599997/1000000)),((340263/500000),(171459/200000)),((351901/1000000),(47279/100000)),((41097/125000),(46081/125000)),((818587/1000000),(26053/31250)),((114327/125000),(956423/1000000)),((105749/1000000),(129993/1000000)),((3177/10000),(105639/250000)),((957499/1000000),1)]

def cutsRootpmmppmpppp : List Cut := [
   ⟨18,0,true,(347/500)⟩,
   ⟨12,3,true,(329791/500000)⟩,
   ⟨12,11,false,(252811/1000000)⟩,
   ⟨13,13,true,(83653/100000)⟩,
   ⟨15,7,false,(131481/200000)⟩,
   ⟨11,9,false,(856391/1000000)⟩,
   ⟨20,9,true,(434369/1000000)⟩,
   ⟨8,8,false,(602277/1000000)⟩,
   ⟨17,5,true,(183499/1000000)⟩,
   ⟨16,2,false,(83963/100000)⟩,
   ⟨16,8,false,(87307/200000)⟩,
   ⟨16,9,true,(765947/1000000)⟩,
   ⟨24,1,true,(329791/500000)⟩,
   ⟨25,2,false,(415753/500000)⟩,
   ⟨0,10,true,(719297/1000000)⟩,
   ⟨32,10,true,(6183/8000)⟩,
   ⟨1,10,true,(19331/25000)⟩,
   ⟨35,7,false,(163211/250000)⟩,
   ⟨28,6,true,(516721/1000000)⟩,
   ⟨39,6,true,(561839/1000000)⟩,
   ⟨43,7,true,(82623/250000)⟩,
   ⟨2,4,false,(590297/1000000)⟩,
   ⟨3,4,true,(156989/1000000)⟩,
   ⟨4,9,false,(853591/1000000)⟩,
   ⟨5,9,false,(841063/1000000)⟩,
   ⟨6,7,true,(351901/1000000)⟩,
   ⟨7,1,false,(435929/500000)⟩,
   ⟨7,2,true,(189471/500000)⟩,
   ⟨7,10,true,(2546/3125)⟩,
   ⟨10,4,false,(584297/1000000)⟩,
   ⟨15,13,true,(209423/250000)⟩,
   ⟨14,8,true,(41097/125000)⟩,
   ⟨14,13,true,(924463/1000000)⟩,
   ⟨11,0,true,(90603/125000)⟩,
   ⟨11,9,false,(26053/31250)⟩,
   ⟨8,12,true,(142121/500000)⟩,
   ⟨19,4,true,(45979/250000)⟩,
   ⟨17,5,true,(99529/500000)⟩,
   ⟨21,6,true,(113221/200000)⟩,
   ⟨16,2,false,(212449/500000)⟩,
   ⟨16,8,false,(46081/125000)⟩,
   ⟨16,9,true,(818587/1000000)⟩,
   ⟨9,7,false,(558541/1000000)⟩,
   ⟨22,12,true,(3177/10000)⟩,
   ⟨23,6,true,(326717/500000)⟩,
   ⟨24,3,false,(435929/500000)⟩,
   ⟨33,1,false,(108241/125000)⟩,
   ⟨33,11,false,(119599/500000)⟩,
   ⟨34,7,false,(273987/500000)⟩,
   ⟨26,7,false,(61453/125000)⟩,
   ⟨36,7,false,(47279/100000)⟩,
   ⟨27,0,false,(210781/250000)⟩,
   ⟨27,10,false,(956423/1000000)⟩,
   ⟨27,11,false,(593/4000)⟩,
   ⟨27,13,true,(957499/1000000)⟩,
   ⟨37,3,true,(669781/1000000)⟩,
   ⟨38,6,true,(339649/500000)⟩,
   ⟨40,6,true,(340263/500000)⟩,
   ⟨29,1,false,(749551/1000000)⟩,
   ⟨41,1,false,(34179/50000)⟩,
   ⟨41,2,true,(101283/250000)⟩,
   ⟨41,10,true,(114327/125000)⟩,
   ⟨41,11,false,(129993/1000000)⟩,
   ⟨42,12,false,(105639/250000)⟩,
   ⟨30,4,false,(1806/3125)⟩]

theorem midRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : midRootpmmppmpppp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmpppp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmpppp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmpppp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmpppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : boxRootpmmppmpppp.Holds x := by
  have hb := midRootpmmppmpppp_sound S hp
  have hf := factorsRootpmmppmpppp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((329791/500000),(435929/500000)),((189471/500000),(415753/500000)),((329791/500000),(10993/12500)),((156989/1000000),(584297/1000000)),((183499/1000000),(599997/1000000)),((561839/1000000),(171459/200000)),((351901/1000000),(163211/250000)),((41097/125000),(87307/200000)),((765947/1000000),(841063/1000000)),((2546/3125),1),((105749/1000000),(252811/1000000)),((10571/100000),(227731/500000)),((209423/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmpppp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((90603/125000),(210781/250000)),((329791/500000),(34179/50000)),((101283/250000),(212449/500000)),((669781/1000000),(435929/500000)),((45979/250000),(584297/1000000)),((99529/500000),(599997/1000000)),((340263/500000),(171459/200000)),((351901/1000000),(47279/100000)),((41097/125000),(46081/125000)),((818587/1000000),(26053/31250)),((114327/125000),(956423/1000000)),((105749/1000000),(129993/1000000)),((3177/10000),(105639/250000)),((957499/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmpppp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((90603/125000),(210781/250000)),((329791/500000),(34179/50000)),((101283/250000),(212449/500000)),((669781/1000000),(435929/500000)),((45979/250000),(1806/3125)),((99529/500000),(599997/1000000)),((340263/500000),(171459/200000)),((351901/1000000),(47279/100000)),((41097/125000),(46081/125000)),((818587/1000000),(26053/31250)),((114327/125000),(956423/1000000)),((105749/1000000),(129993/1000000)),((3177/10000),(105639/250000)),((957499/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmpppp.drop 64).take 1) (by decide +kernel)
  exact b2

theorem terminalRootpmmppmpppp_checked : emptyBox polynomialsRootpmmppmpppp[31]! boxRootpmmppmpppp = true := by decide +kernel

theorem caseRootpmmppmpppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmpppp) : False :=
  by
  apply emptyBox_sound terminalRootpmmppmpppp_checked (boxRootpmmppmpppp_sound S hp)
  apply factorsRootpmmppmpppp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmppmpppp) (n := 31) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
