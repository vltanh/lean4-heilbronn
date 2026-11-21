module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmmp

/-! Exact signed and affine deductions for rootpmmppmmppmmpm. -/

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

def pathRootpmmppmmppmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,7) true,Bracket.fact (1,7,8) false]

def inputRootpmmppmmppmmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : inputRootpmmppmmppmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))) (boxRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppmmpm : List SignStep := [
   .box (0,4,6) false (503698001/6250000000),
   .box (0,6,9) true (-189320649/2000000000),
   .box (0,7,8) false (8570563719/100000000000),
   .box (1,4,5) false (-18373380533/1000000000000),
   .box (2,3,5) true (29562040557/1000000000000),
   .box (3,5,9) false (-5110734161/200000000000),
   .box (3,6,9) false (2085358109/40000000000),
   .box (4,5,8) true (15269052459/500000000000),
   .box (4,7,8) true (45221172763/500000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (5,7,4) false⟩,
   .extreme 3 4 true ⟨(0,6,7),[],4,Bracket.fact (6,7,4) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 2 8 true ⟨(4,6,7),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppmmpm : List SFact := conclusions (initial ++ pathRootpmmppmmppmmpm) traceRootpmmppmmppmmpm

theorem signsRootpmmppmmppmmpm_checked :
    replaySigns inputRootpmmppmmppmmpm (initial ++ pathRootpmmppmmppmmpm) traceRootpmmppmmppmmpm = some tableRootpmmppmmppmmpm := by decide +kernel

theorem signsRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : AllHold (SFact.Holds V) tableRootpmmppmmppmmpm :=
  S.stage_signs hp (inputRootpmmppmmppmmpm_sound S hp) signsRootpmmppmmppmmpm_checked

def seedsRootpmmppmmppmmpm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(144079/500000)⟩ 0,(144079/500000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(144079/500000)⟩ 1,(144079/500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨34,true,(20731/62500)⟩ 2,(20731/62500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 3,(444837/1000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.ancestor ⟨48,true,(172507/500000)⟩ 4,(172507/500000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 5,(76103/250000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 6,(428087/1000000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(12024046171/100000000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 7,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (1,4,5) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.ancestor ⟨168,true,(104461/1000000)⟩ 9,(104461/1000000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(331649/1000000)⟩ 10,(331649/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(181423/500000)⟩ 11,(181423/500000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 12,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨278,true,(35077/125000)⟩ 13,(35077/125000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(7103/25000)⟩ 14,(7103/25000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(51567/500000)⟩ 15,(51567/500000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 16,(189701/1000000)),
   (.ancestor ⟨367,true,(145649/1000000)⟩ 17,(145649/1000000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(107623/1000000)⟩ 18,(107623/1000000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 19,(119711/1000000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.ancestor ⟨478,true,(66583/500000)⟩ 20,(66583/500000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 21,(59437/500000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 22,(12089/15625)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,7) false .box,(206666621/390625000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.ancestor ⟨27,false,(46229/62500)⟩ 23,(46229/62500)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,4) true .box,(78680586921/100000000000)),
   (.cap (0,4,8) false .box,(95117462921/100000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,5) false .box,(469760202609/1000000000000)),
   (.cap (1,2,8) true .box,(4730537757/6250000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,3,9) true .box,(125516067937/250000000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (1,6,9) true .box,(559115865671/1000000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(53829/100000)),
   (.cap (2,3,7) true .box,(707539070739/1000000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.ancestor ⟨245,false,(668263/1000000)⟩ 24,(668263/1000000)),
   (.cap (2,4,8) false .box,(53829/100000)),
   (.cap (2,7,8) false .box,(157243257441/250000000000)),
   (.cap (2,8,9) true .box,(47296437/62500000)),
   (.cap (3,6,8) true .box,(2761125873/6250000000)),
   (.cap (3,7,8) true .box,(975484803/1562500000)),
   (.cap (4,7,9) false .box,(46605858669/100000000000)),
   (.cap (5,8,9) true .box,(356937479639/500000000000))]

def ancestorsRootpmmppmmppmmpm : Array Endpoint := #[
   ⟨12,true,(144079/500000)⟩,
   ⟨14,true,(144079/500000)⟩,
   ⟨34,true,(20731/62500)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨48,true,(172507/500000)⟩,
   ⟨67,true,(76103/250000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨168,true,(104461/1000000)⟩,
   ⟨237,true,(331649/1000000)⟩,
   ⟨239,true,(181423/500000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨278,true,(35077/125000)⟩,
   ⟨289,true,(7103/25000)⟩,
   ⟨357,true,(51567/500000)⟩,
   ⟨359,true,(189701/1000000)⟩,
   ⟨367,true,(145649/1000000)⟩,
   ⟨378,true,(107623/1000000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨478,true,(66583/500000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨27,false,(46229/62500)⟩,
   ⟨245,false,(668263/1000000)⟩]

theorem seedsRootpmmppmmppmmpm_checked :
    (seedsRootpmmppmmppmmpm.all (fun (b,v) => b.check inputRootpmmppmmppmmpm tableRootpmmppmmppmmpm ancestorsRootpmmppmmppmmpm v)) = true := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue0 :
    recordAt recordsRootpmmppmmppmmp 77 = (⟨12,true,(144079/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue1 :
    recordAt recordsRootpmmppmmppmmp 72 = (⟨14,true,(144079/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue2 :
    recordAt recordsRootpmmppmmppmmp 6 = (⟨34,true,(20731/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue3 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue4 :
    recordAt recordsRootpmmppmmppmmp 12 = (⟨48,true,(172507/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue5 :
    recordAt recordsRootpmmppmmppmmp 15 = (⟨67,true,(76103/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue6 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue7 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue8 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue9 :
    recordAt recordsRootpmmppmmppmmp 76 = (⟨168,true,(104461/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue10 :
    recordAt recordsRootpmmppmmppmmp 126 = (⟨237,true,(331649/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue11 :
    recordAt recordsRootpmmppmmppmmp 115 = (⟨239,true,(181423/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue12 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue13 :
    recordAt recordsRootpmmppmmppmmp 90 = (⟨278,true,(35077/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue14 :
    recordAt recordsRootpmmppmmppmmp 120 = (⟨289,true,(7103/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue15 :
    recordAt recordsRootpmmppmmppmmp 123 = (⟨357,true,(51567/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue16 :
    recordAt recordsGlobalFinal 122 = (⟨359,true,(189701/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue17 :
    recordAt recordsRootpmmppmmppmmp 125 = (⟨367,true,(145649/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue18 :
    recordAt recordsRootpmmppmmppmmp 79 = (⟨378,true,(107623/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue19 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue20 :
    recordAt recordsRootpmmppmmppmmp 48 = (⟨478,true,(66583/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue21 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue22 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue23 :
    recordAt recordsRootpmmppmmppmmp 58 = (⟨27,false,(46229/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmpmValue24 :
    recordAt recordsRootpmmppmmppmmp 69 = (⟨245,false,(668263/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : RecordsHold A ancestorsRootpmmppmmppmmpm := by
  intro i hi
  have h : i < 25 := hi
  interval_cases i
  · change (⟨12,true,(144079/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue0 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 77)
  · change (⟨14,true,(144079/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue1 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 72)
  · change (⟨34,true,(20731/62500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue2 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 6)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 143)
  · change (⟨48,true,(172507/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue4 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 12)
  · change (⟨67,true,(76103/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue5 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 15)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 121)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 137)
  · change (⟨168,true,(104461/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue9 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 76)
  · change (⟨237,true,(331649/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue10 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 126)
  · change (⟨239,true,(181423/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue11 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 115)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 136)
  · change (⟨278,true,(35077/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue13 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 90)
  · change (⟨289,true,(7103/25000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue14 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 120)
  · change (⟨357,true,(51567/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue15 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 123)
  · change (⟨359,true,(189701/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 122)
  · change (⟨367,true,(145649/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue17 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 125)
  · change (⟨378,true,(107623/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue18 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 79)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue19 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 138)
  · change (⟨478,true,(66583/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue20 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 48)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue21 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 140)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue22 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 120)
  · change (⟨27,false,(46229/62500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue23 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 58)
  · change (⟨245,false,(668263/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmpmValue24 ▸ (S.area_record (recordsRootpmmppmmppmmp_sound S (scope_sound (earlier := pathRootpmmppmmppmmp) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp)) 69)

def stepsRootpmmppmmppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [80,8,11],⟨345,false,(300403/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [64,30,35],⟨148,true,(159583/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,5⟩)) [8,2,11,1,80],⟨15,true,(96493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [44,22,46,21,86],⟨245,true,(92481/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [52,22,46,25,86],⟨259,true,(68877/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 5)) [7,22,11,20,8,21,69],⟨345,true,(30367/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [50,31,52,30,51,105,84],⟨789,true,(93471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [33,43,37,40,34,42,83],⟨689,true,(10207/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [21,67,29,48,22,63,96],⟨168,true,(14503/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [109,8,11],⟨34,true,(67567/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,110],⟨189,true,(279471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,111],⟨289,true,(28807/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,13,105,44],⟨458,true,(8557/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,19,114,115],⟨589,true,(298407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,2,8,true⟩) [77,107,11,5,79,97],⟨258,false,(57061/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,3,false⟩) [80,109,11,8,70,26],⟨135,false,(328787/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,4,false⟩) [80,109,11,8,71,88],⟨145,false,(65347/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,2,3,true⟩) [80,109,11,8,76,93],⟨235,false,(32721/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,2,4,true⟩) [80,109,11,8,77,38],⟨245,false,(657291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,4,8,false⟩) [80,109,11,8,81,53],⟨458,false,(357663/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,117,17,16,113,53,54],⟨345,true,(83443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,24,105,44,66],⟨478,true,(147479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,6,8,false⟩) [120,62,32,30,112,63,67],⟨678,true,(24069/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,110,36,35,22,46,108],⟨257,true,(125309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,4,false⟩) [94,58,47,40,77,80,12],⟨46,false,(147889/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,2,3,true⟩) [118,67,48,45,121,42],⟨236,false,(14753/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,2,8,true⟩) [118,67,48,45,118],⟨268,false,(33811/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,41,56,60],⟨367,true,(150603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,43,57,61],⟨369,true,(183503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,115,117],⟨689,true,(59741/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [124,8,11],⟨34,true,(176443/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [116,11,16],⟨48,true,(17857/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,117],⟨89,true,(484407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [125,30,35],⟨148,true,(333479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,131],⟨237,true,(336603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,132],⟨239,true,(369503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [47,48,126],⟨278,true,(70569/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,133],⟨289,true,(152741/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [141,22,46,25,86],⟨259,true,(70189/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [141,67,48,117,118],⟨689,true,(123029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,127,134,138,11,77],⟨357,true,(115381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [140,31,141,30,51,137,84],⟨789,true,(4871/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 5 8 9)) [46,36,141,32,142,35,103],⟨127,true,(94431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [21,67,29,48,22,63,122],⟨168,true,(117961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [51,146,36],⟨129,true,(280431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,145],⟨189,true,(14171/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,143],⟨289,true,(309029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [69,22,5,106,10,28,139],⟨359,true,(38063/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,135,137,44],⟨458,true,(87159/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,136,149,150],⟨589,true,(77693/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,153,17,16,134,53,54],⟨345,true,(87339/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,146,137,44,66],⟨478,true,(14951/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,6,8,false⟩) [120,62,32,30,147,63,67],⟨678,true,(12069/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,145,36,35,22,46,142],⟨257,true,(31419/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,7,true⟩) [118,67,48,45,146,32,35],⟨167,true,(93291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,138,144,60],⟨367,true,(155853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,139,151,61],⟨369,true,(36997/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,150,153],⟨689,true,(126271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [154,8,11],⟨34,true,(180339/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [152,11,16],⟨48,true,(180159/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,153],⟨89,true,(124193/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [155,30,35],⟨148,true,(33551/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,159],⟨237,true,(341853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,160],⟨239,true,(74197/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [47,48,156],⟨278,true,(35319/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,161],⟨289,true,(312271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [169,22,46,148,86],⟨259,true,(7087/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [169,67,48,153,118],⟨689,true,(31733/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,157,162,166,11,77],⟨357,true,(117197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,31,169,30,51,165,84],⟨789,true,(98381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 5 8 9)) [46,36,169,32,170,35,103],⟨127,true,(23873/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [51,174,36],⟨129,true,(70373/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,173],⟨189,true,(284381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,171],⟨289,true,(78233/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [69,22,5,106,10,28,167],⟨359,true,(381/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,163,165,44],⟨458,true,(34989/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [69,22,5,106,18,158,47],⟨567,true,(118447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,164,176,177],⟨589,true,(313471/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,181,17,16,162,53,54],⟨345,true,(177857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,174,165,44,66],⟨478,true,(74899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,173,36,35,22,46,170],⟨257,true,(125867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,7,true⟩) [118,67,48,45,174,32,35],⟨167,true,(93507/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,166,172,60],⟨367,true,(157293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,167,178,61],⟨369,true,(46331/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,177,181],⟨689,true,(1994/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [182,8,11],⟨34,true,(363857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [179,11,16],⟨48,true,(72189/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,180],⟨67,true,(304447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,181],⟨89,true,(499471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [183,30,35],⟨148,true,(167899/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,186],⟨237,true,(343293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,187],⟨239,true,(92831/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,188],⟨289,true,(19601/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [196,22,46,175,86],⟨259,true,(17787/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [196,67,48,181,118],⟨689,true,(31939/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,184,189,194,11,77],⟨357,true,(58941/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,31,196,30,51,193,84],⟨789,true,(49277/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 5 8 9)) [46,36,196,32,197,35,103],⟨127,true,(4787/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [51,201,36],⟨129,true,(14087/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,200],⟨189,true,(142277/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,198],⟨289,true,(78439/250000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [194,93],⟨247,true,(5083/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [69,22,5,106,10,28,195],⟨359,true,(190543/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,190,193,44],⟨458,true,(35011/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [69,22,5,106,191,185,47],⟨567,true,(118477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,192,203,204],⟨589,true,(314029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,209,17,16,189,53,54],⟨345,true,(89509/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,201,193,44,66],⟨478,true,(149839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,200,36,35,22,46,197],⟨257,true,(25189/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,7,true⟩) [118,67,48,45,201,32,35],⟨167,true,(46779/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,194,199,60],⟨367,true,(6309/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,195,206,61],⟨369,true,(92701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,4,7,false⟩) [118,67,48,45,205,62,211],⟨467,true,(11877/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,204,209],⟨689,true,(63949/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [210,8,11],⟨34,true,(182509/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [207,11,16],⟨48,true,(72211/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,208],⟨67,true,(304477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,209],⟨89,true,(500029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [211,30,35],⟨148,true,(335839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,214],⟨237,true,(13749/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,215],⟨239,true,(185701/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,217],⟨289,true,(156949/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [225,22,46,202,86],⟨259,true,(71211/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [225,67,48,209,118],⟨689,true,(127927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,212,218,223,11,77],⟨357,true,(118127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,31,225,30,51,222,84],⟨789,true,(24647/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 5 8 9)) [46,36,225,32,226,35,103],⟨127,true,(95793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [51,230,36],⟨129,true,(281793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,229],⟨189,true,(71147/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,227],⟨289,true,(313927/1000000)⟩⟩,
   ⟨.support (.pentagon (2,7,9,4,3) false) [223,93],⟨247,true,(162861/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [69,22,5,106,10,28,224],⟨359,true,(23819/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,219,222,44],⟨458,true,(175073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [69,22,5,106,220,213,47],⟨567,true,(118487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,221,232,233],⟨589,true,(314143/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,8,false⟩) [80,210,11,8,74,27,222],⟨158,false,(614267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,238,17,16,218,53,54],⟨345,true,(89709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,230,222,44,66],⟨478,true,(37461/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [90,216,213,30,70,80,9],⟨37,false,(370131/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,229,36,35,22,46,226],⟨257,true,(62981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [94,214,47,40,78,242],⟨67,false,(160707/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,5,true⟩) [118,67,48,45,85,239],⟨156,false,(459683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,7,true⟩) [118,67,48,45,230,32,35],⟨167,true,(93569/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,223,228,60],⟨367,true,(157863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,224,235,61],⟨369,true,(9271/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,4,7,false⟩) [118,67,48,45,234,62,241],⟨467,true,(118813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,233,238],⟨689,true,(31989/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [240,8,11],⟨34,true,(182709/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [236,11,16],⟨48,true,(361073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,237],⟨67,true,(304487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,238],⟨89,true,(500143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [241,30,35],⟨148,true,(83961/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [36,246,68],⟨169,true,(279569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,247],⟨237,true,(343863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,248],⟨239,true,(18571/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,250],⟨289,true,(78489/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [259,22,46,231,86],⟨259,true,(142449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [259,67,48,238,118],⟨689,true,(63981/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,243,251,257,11,77],⟨357,true,(59103/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,31,259,30,51,255,84],⟨789,true,(19719/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 5 8 9)) [46,36,259,32,260,35,103],⟨127,true,(23951/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [51,264,36],⟨129,true,(70451/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,263],⟨189,true,(56919/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,261],⟨289,true,(156981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [69,22,5,106,10,28,258],⟨359,true,(38111/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,252,255,44],⟨458,true,(7003/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [69,22,5,106,253,246,47],⟨567,true,(118489/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,254,266,267],⟨589,true,(157083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [244,270,15,14,3,256,36],⟨159,true,(119991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,271,17,16,251,53,54],⟨345,true,(5611/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [87,51,36,264,255,44,66],⟨478,true,(29969/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,3,true⟩) [90,249,246,30,70,80,9],⟨37,false,(740261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,5,false⟩) [90,249,246,30,119,104,55],⟨357,false,(275953/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,263,36,35,22,46,260],⟨257,true,(62983/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [94,247,47,40,78,275],⟨67,false,(642827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,7,true⟩) [118,67,48,45,264,32,35],⟨167,true,(93571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,2,7,false⟩) [118,67,48,45,277,98],⟨267,false,(34703/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,257,262,60],⟨367,true,(39477/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,258,268,61],⟨369,true,(11589/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,267,271],⟨689,true,(3999/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [273,8,11],⟨34,true,(22847/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,8) 5)) [269,11,16],⟨48,true,(14443/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,270],⟨67,true,(304489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,271],⟨89,true,(250083/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [90,30,279],⟨467,false,(524287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [274,30,35],⟨148,true,(67169/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,281],⟨237,true,(85977/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,282],⟨239,true,(11607/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,283],⟨289,true,(19623/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [292,22,46,265,86],⟨259,true,(28491/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,2,5,6,9⟩)) [292,67,48,271,118],⟨689,true,(127969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [20,11,39,2,22,284,77],⟨135,true,(179751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,277,284,290,11,77],⟨357,true,(118231/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [168,31,292,30,51,289,84],⟨789,true,(24649/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [35,36,297],⟨189,true,(71149/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [48,49,294],⟨289,true,(313969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,8,true⟩) [69,22,5,106,285,289,44],⟨458,true,(43769/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [69,22,5,106,286,279,47],⟨567,true,(11849/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,287,298,299],⟨589,true,(314171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,false⟩) [278,301,15,14,128,12],⟨45,false,(241357/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,302,17,16,284,53,54],⟨345,true,(35919/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,9,true⟩) [91,68,36,279,87,49],⟨279,false,(421293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),7,2,5,true⟩) [92,297,36,35,22,46,293],⟨257,true,(125967/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [95,282,49,40,22,295,272],⟨156,true,(105423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,290,296,60],⟨367,true,(78961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [118,67,48,45,291,268,61],⟨369,true,(7417/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [118,67,48,45,299,302],⟨689,true,(12797/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [307,106,14],⟨16,true,(73729/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [306,5,15],⟨27,true,(311967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [78,306,15],⟨25,false,(520697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [304,8,11],⟨34,true,(73119/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [15,14,301],⟨67,true,(30449/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 5)) [16,17,302],⟨89,true,(500171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,308],⟨237,true,(171961/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [40,49,309],⟨239,true,(14857/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [48,49,310],⟨289,true,(31397/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,306,314,317,11,77],⟨357,true,(118239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,8,9,false⟩) [69,22,5,106,316,298,319],⟨589,true,(78543/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,321,17,16,314,53,54],⟨345,true,(179609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,317,320,60],⟨367,true,(78963/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [322,8,11],⟨34,true,(365609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,323],⟨237,true,(171963/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [20,11,39,2,22,324,77],⟨135,true,(179757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,306,324,325,11,77],⟨357,true,(59121/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,1,9,false⟩) [70,326,8,106,75,89],⟨159,false,(428279/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),5,3,4,false⟩) [82,321,17,16,324,53,54],⟨345,true,(89807/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [118,67,48,45,325,327,60],⟨367,true,(19741/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [329,8,11],⟨34,true,(182807/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [40,47,330],⟨237,true,(42991/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [39,12,306,331,332,11,77],⟨357,true,(118243/1000000)⟩⟩]

def recordsRootpmmppmmppmmpm : Array Endpoint := recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 230

private theorem areaRootpmmppmmppmmpmSlice0 :
    runArea tableRootpmmppmmppmmpm (seedRecords seedsRootpmmppmmppmmpm) ((stepsRootpmmppmmppmmpm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 20) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice1 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 20) ((stepsRootpmmppmmppmmpm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 40) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice2 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 40) ((stepsRootpmmppmmppmmpm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 60) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice3 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 60) ((stepsRootpmmppmmppmmpm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 80) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice4 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 80) ((stepsRootpmmppmmppmmpm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 100) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice5 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 100) ((stepsRootpmmppmmppmmpm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 120) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice6 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 120) ((stepsRootpmmppmmppmmpm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 140) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice7 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 140) ((stepsRootpmmppmmppmmpm.drop 140).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 160) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice8 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 160) ((stepsRootpmmppmmppmmpm.drop 160).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 180) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice9 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 180) ((stepsRootpmmppmmppmmpm.drop 180).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 200) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice10 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 200) ((stepsRootpmmppmmppmmpm.drop 200).take 20) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 220) := by decide +kernel

private theorem areaRootpmmppmmppmmpmSlice11 :
    runArea tableRootpmmppmmppmmpm (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 220) ((stepsRootpmmppmmppmmpm.drop 220).take 10) =
      some (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 230) := by decide +kernel

theorem recordsRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : RecordsHold A recordsRootpmmppmmppmmpm := by
  have hsigns := signsRootpmmppmmppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmmpm_sound S hp) (ancestorsRootpmmppmmppmmpm_sound S hp) seedsRootpmmppmmppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 20) :=
    S.run_area hsigns hbase areaRootpmmppmmppmmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 40) :=
    S.run_area hsigns h0 areaRootpmmppmmppmmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 60) :=
    S.run_area hsigns h1 areaRootpmmppmmppmmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 80) :=
    S.run_area hsigns h2 areaRootpmmppmmppmmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 100) :=
    S.run_area hsigns h3 areaRootpmmppmmppmmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 120) :=
    S.run_area hsigns h4 areaRootpmmppmmppmmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 140) :=
    S.run_area hsigns h5 areaRootpmmppmmppmmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 160) :=
    S.run_area hsigns h6 areaRootpmmppmmppmmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 180) :=
    S.run_area hsigns h7 areaRootpmmppmmppmmpmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 200) :=
    S.run_area hsigns h8 areaRootpmmppmmppmmpmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 220) :=
    S.run_area hsigns h9 areaRootpmmppmmppmmpmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmpm stepsRootpmmppmmppmmpm 230) :=
    S.run_area hsigns h10 areaRootpmmppmmppmmpmSlice11
  exact h11

def factorsRootpmmppmmppmmpm : List PhysicalFactor := [
   ⟨.quadArea (6,1,0,2) false (.original (.scalar 72)) [5] 311 23 6 0,[((-13399347/500000000),[]),((-763034623/2500000000),[0,1]),((763034623/2500000000),[0,6]),((1885534623/2500000000),[1,7])]⟩,
   ⟨.quadArea (0,2,3,5) true (.original (.scalar 313)) [6] 4 5 8 39,[((-25947/1000000),[]),((520697/1000000),[1,2]),((-449/1000),[1,5]),((-449/1000),[2,4]),((449/1000),[5])]⟩,
   ⟨.quadArea (6,7,0,2) false (.original (.scalar 278)) [5] 315 47 6 312,[((-2831757/100000000),[]),((642827/1000000),[1,7]),((-193827/1000000),[1,9]),((193827/1000000),[6,9]),((-193827/1000000),[7,8])]⟩,
   ⟨.quadArea (4,5,2,8) true (.original (.scalar 123)) [6] 107 300 44 46,[((-4047800889/125000000000),[]),((209/800),[1]),((-357663/500000),[1,5]),((113519/250000),[1,11]),((209/800),[3,5]),((-209/800),[4]),((-113519/250000),[4,11]),((113519/250000),[5,10])]⟩,
   ⟨.endpoint (2,3,6) true 129,[((14753/40000),[]),((-1),[1,2]),(1,[1,7]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (2,6,7) true 280,[((34703/100000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 130,[((33811/125000),[]),(1,[1,7]),((-1),[1,11]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (3,7,8) true 101,[((975484803/1562500000),[]),(1,[2,8]),((-1),[2,10]),((-1),[8,11]),((-1),[9]),(1,[9,10]),(1,[11])]⟩,
   ⟨.endpoint (1,3,5) false 119,[((328787/500000),[]),((-1),[0]),(1,[0,4]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (1,5,8) true 239,[((614267/1000000),[]),(1,[0,4]),((-1),[0,10]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (1,5,9) true 328,[((428279/1000000),[]),(1,[0,4]),((-1),[0,12]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (0,4,5) false 303,[((241357/500000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,8) false 42,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 318,[((-14857/40000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 40,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 51,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 46,[((-279/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,5,6) false 45,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 47,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 48,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 49,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 53,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 54,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,8,9) false 61,[((-119711/1000000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 59,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 65,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 22,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 26,[((87975953829/100000000000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,4,7) false 30,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 31,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 35,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 36,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 279,[((-93571/1000000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,7) true 12,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,5) false 11,[((-93/1000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,5,7) true 15,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,5,6) false 14,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 315,[((-30449/100000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,8) true 67,[((-93/1000),[]),(1,[4,7]),((-1),[4,11]),((-1),[5,6]),(1,[5,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (6,7,9) false 68,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,2) true false (.original (.scalar 93)),[((-48471/100000),[0]),((-53829/100000),[0,1]),((1023/1000),[0,3]),((1023/1000),[1]),((-48471/100000),[1,2])]⟩,
   ⟨.pentagon (7,2,3,4,9) true false (.original (.scalar 305)),[((1023/1000),[1]),((-1023/1000),[1,13]),((601707/1000000),[3,9]),((421293/1000000),[3,13]),((-601707/1000000),[8]),((601707/1000000),[8,13]),((-601707/1000000),[9,12]),((-421293/1000000),[12])]⟩,
   ⟨.pentagon (7,2,3,4,9) true true (.original (.scalar 102)),[((1023/1000),[1]),((-46605858669/100000000000),[1,9]),((-55694141331/100000000000),[1,13]),((1023/1000),[3,9]),((-1023/1000),[8]),((55694141331/100000000000),[8,13]),((-55694141331/100000000000),[9,12])]⟩,
   ⟨.pentagon (7,6,8,3,4) true false (.original (.scalar 288)),[((524287/1000000),[]),((-524287/1000000),[2,3]),((1023/1000),[2,6]),((-498713/1000000),[2,8]),((1023/1000),[3,7]),((-498713/1000000),[3,9]),((-1023/1000),[6]),((-1023/1000),[7]),((498713/1000000),[8]),((498713/1000000),[9])]⟩,
   ⟨.pentagon (5,3,4,9,1) true false (.original (.scalar 119)),[((-1023/1000),[0]),((182713/500000),[0,4]),((328787/500000),[0,12]),((-1023/1000),[2,12]),((-182713/500000),[4,13]),((182713/500000),[5,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (5,6,3,9,1) true false (.original (.scalar 245)),[((563317/1000000),[0,4]),((-1023/1000),[0,6]),((459683/1000000),[0,12]),((-563317/1000000),[4,13]),((563317/1000000),[5,12]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.pentagon (3,4,1,6,8) true true (.original (.scalar 100)),[((2761125873/6250000000),[]),((-2761125873/6250000000),[2,3]),((1023/1000),[2,6]),((-3632624127/6250000000),[2,10]),((1023/1000),[3,7]),((-3632624127/6250000000),[3,11]),((-1023/1000),[6]),((-1023/1000),[7]),((3632624127/6250000000),[10]),((3632624127/6250000000),[11])]⟩,
   ⟨.pentagon (0,2,6,7,1) true true (.original (.scalar 73)),[((-96471377/195312500),[0,1]),((1023/1000),[1,9])]⟩,
   ⟨.relation (.quad (0,3,4,1) [5,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,5,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.spread (0,2,4,1) 5 7 0 4 true (1457/250),[((-135501/250000),[]),(1,[0,3]),(1,[1]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[8])]⟩,
   ⟨.spread (0,6,4,1) 5 7 6 1 false (1457/250),[((-135501/250000),[]),(1,[0,3]),(1,[0,4]),((-1),[0,8]),((-1),[3,7]),((-1),[4,7]),(1,[5,6]),(1,[6]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.spread (0,2,3,9) 5 6 2 9 false (1457/250),[((-135501/250000),[]),(1,[1,2]),(1,[1,5]),((-1),[1,7]),((-1),[2,12]),(1,[4,13]),((-1),[5,12]),((-1),[6,13]),(1,[7,12]),(1,[13])]⟩,
   ⟨.spread (1,2,8,9) 6 7 2 9 true (1457/250),[((-135501/250000),[]),((-1),[0,1]),(1,[0,12]),((-1),[1,7]),(1,[1,9]),(1,[1,11]),((-1),[6,13]),(1,[7,12]),(1,[8,13]),((-1),[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.spread (1,2,8,9) 6 7 1 8 true (1457/250),[((-135501/250000),[]),((-1),[0,1]),(1,[0,6]),((-1),[0,8]),(1,[0,12]),(1,[1,11]),((-1),[6,11]),(1,[7,10]),(1,[8,11]),((-1),[9,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.quadSupport (3,7,5,2) false (.original (.scalar 276)) [6] (.opposite [6] [] (149/20)),[((275953/500000),[1,2]),((-13857/20000),[1,5]),((8809/62500),[1,9]),((-13857/20000),[2,4]),((8809/62500),[2,8]),((13857/20000),[5]),((-8809/62500),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,7,1) [6] true (.standard 0),(1,2,8),(2,7,8),(1,2,7),true,false,true,(2697/5000),86,168⟩,[((-167077863039483/781250000000000),[]),((-35319/125000),[0,1]),((2697/5000),[0,8]),((-16053/62500),[0,10]),((-1359287757/6250000000),[1,9]),((3125237757/6250000000),[1,11]),((-4730537757/6250000000),[8,11]),((4730537757/6250000000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,9,7) [6] true (.standard 0),(2,7,8),(2,8,9),(2,7,9),false,true,false,(2697/5000),168,99⟩,[((-1670462858403/7812500000000),[]),((-47296437/62500000),[1,9]),((31243437/62500000),[1,11]),((16053/62500),[1,13]),((-13583937/62500000),[8,11]),((-2697/5000),[8,13]),((13583937/62500000),[9,10]),((2697/5000),[9,12]),((35319/125000),[10,13]),((-35319/125000),[11,12])]⟩]

def polynomialsRootpmmppmmppmmpm : List Polynomial := factorsRootpmmppmmppmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : ∀ p ∈ polynomialsRootpmmppmmppmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmmpm_sound S hp) (signsRootpmmppmmppmmpm_sound S hp) (recordsRootpmmppmmppmmpm_sound S hp)
  decide +kernel

def midRootpmmppmmppmmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(18793/31250)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(298471/500000)),((103479/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmppmmppmmpm : List Cut := [
   ⟨40,9,true,(198869/500000)⟩,
   ⟨64,9,true,(103133/250000)⟩,
   ⟨65,8,false,(119471/200000)⟩,
   ⟨64,9,true,(413787/1000000)⟩,
   ⟨65,8,false,(596977/1000000)⟩,
   ⟨64,9,true,(82781/200000)⟩,
   ⟨65,8,false,(298471/500000)⟩,
   ⟨64,9,true,(103479/250000)⟩]

theorem midRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : midRootpmmppmmppmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : boxRootpmmppmmppmmpm.Holds x := by
  have hb := midRootpmmppmmppmmpm_sound S hp
  have hf := factorsRootpmmppmmppmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((172769/1000000),(601023/1000000)),((172769/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(289857/500000)),((3022/15625),(298471/500000)),((103479/250000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmmpm.drop 0).take 8) (by decide +kernel)
  exact b0

def combinationRootpmmppmmppmmpm : Combination := ⟨[.coordinate 5 true,.coordinate 10 false,.coordinate 0 true,.physical 43,.coordinate 7 true,.physical 44,.coordinate 8 true,.coordinate 12 false,.coordinate 0 false,.coordinate 1 true,.physical 45,.coordinate 6 false,.coordinate 13 false,.coordinate 2 true,.coordinate 4 true,.coordinate 1 false,.coordinate 2 false,.coordinate 3 true,.coordinate 3 false,.coordinate 11 true,.coordinate 11 false,.coordinate 6 true,.coordinate 12 true,.coordinate 7 false,.coordinate 4 false,.coordinate 9 true,.coordinate 10 true,.coordinate 13 true,.coordinate 5 false,.coordinate 9 false,.coordinate 8 false,.physical 13,.physical 14,.physical 22,.physical 24,.physical 23,.physical 28,.physical 30,.physical 34,.physical 17,.physical 10,.physical 27,.physical 20,.physical 6,.physical 25,.physical 15,.physical 4,.physical 7,.physical 26,.physical 32,.physical 29,.physical 21,.physical 16,.physical 38,.physical 35,.physical 39,.physical 41,.physical 33,.physical 37,.physical 11,.physical 36,.physical 31,.physical 8,.physical 9,.physical 18,.physical 19,.physical 5,.physical 42,.physical 58,.physical 0,.physical 54,.physical 59,.physical 1,.physical 60,.physical 2,.physical 55,.physical 62,.physical 61,.physical 56,.physical 63,.physical 57,.physical 3,.physical 12,.physical 46,.physical 53,.physical 50,.physical 52,.physical 51,.physical 47,.physical 48,.physical 49],
   [(48098,[0,1]),
    (21671,[2,2,3]),
    (4071,[0,1,2]),
    (15951,[2,4,5]),
    (11119,[2,6,7]),
    (28558,[2,3,6]),
    (1295,[1,2,8]),
    (28332,[2,3,3]),
    (27913,[0,9,10]),
    (19472,[4,9,10]),
    (18980,[9,10,11]),
    (1631,[9,10,12]),
    (1809,[3,9,12]),
    (11352,[1,13,14]),
    (14316,[10,13,14]),
    (1428,[0,1,13]),
    (24,[6,10,13]),
    (27308,[12,13,15]),
    (7143,[1,13,16]),
    (35699,[1,11,13]),
    (7190,[1,7,13]),
    (6472,[0,1,17]),
    (8064,[4,12,17]),
    (23482,[12,17,18]),
    (5160,[10,12,17]),
    (19887,[5,12,17]),
    (5341,[4,12,14]),
    (9980,[3,4,14]),
    (42884,[5,14,19]),
    (32085,[10,14,15]),
    (20814,[10,14,18]),
    (11764,[1,12,14]),
    (3202,[14,20,20]),
    (9980,[3,14,20]),
    (27664,[5,10,14]),
    (10269,[0,0,1]),
    (11781,[0,12,21]),
    (8938,[0,5,6]),
    (3202,[0,1,19]),
    (11764,[0,1,22]),
    (5750,[0,12,15]),
    (598,[0,1,11]),
    (21735,[0,3,23]),
    (87635,[0,1,5]),
    (49944,[0,3,20]),
    (7742,[0,3,7]),
    (2153,[6,12,21]),
    (12002,[8,12,21]),
    (12936,[5,8,21]),
    (4754,[12,15,21]),
    (19640,[12,18,21]),
    (8742,[7,20,21]),
    (22600,[7,10,21]),
    (2329,[4,6,10]),
    (2153,[3,4,6]),
    (2153,[4,5,6]),
    (506,[3,4,22]),
    (36462,[1,4,8]),
    (60994,[4,12,15]),
    (1810,[4,10,24]),
    (66404,[4,7,10]),
    (49,[3,4,10]),
    (8273,[3,4,5]),
    (9513,[4,5,5]),
    (1445,[6,12,22]),
    (10293,[6,8,12]),
    (4436,[6,12,16]),
    (27115,[6,10,18]),
    (228,[6,10,11]),
    (37400,[5,6,20]),
    (2083,[5,6,10]),
    (2329,[10,11,25]),
    (10721,[3,20,25]),
    (10044,[3,7,25]),
    (2995,[12,22,26]),
    (1118,[3,12,26]),
    (30524,[3,10,26]),
    (4559,[1,19,27]),
    (25061,[1,8,19]),
    (12027,[12,15,19]),
    (3202,[1,16,19]),
    (5339,[10,11,19]),
    (25311,[5,11,19]),
    (6256,[8,11,22]),
    (17274,[1,8,22]),
    (8821,[5,8,22]),
    (6136,[12,15,22]),
    (9396,[11,16,22]),
    (10676,[12,18,22]),
    (25478,[5,22,28]),
    (1445,[7,22,29]),
    (8586,[3,22,29]),
    (25061,[20,20,22]),
    (15366,[7,20,22]),
    (465,[8,8,23]),
    (281,[3,8,15]),
    (24999,[8,16,23]),
    (2960,[3,8,16]),
    (16059,[8,12,18]),
    (33546,[8,10,18]),
    (13320,[5,8,24]),
    (8896,[1,8,28]),
    (8918,[1,8,11]),
    (4021,[7,8,30]),
    (402,[1,8,10]),
    (8769,[3,8,10]),
    (26888,[15,15,28]),
    (9391,[3,15,16]),
    (1049,[12,15,24]),
    (25993,[5,15,28]),
    (17368,[1,15,29]),
    (25,[3,16,16]),
    (3032,[1,16,24]),
    (22324,[3,11,16]),
    (13034,[1,12,16]),
    (5860,[12,18,24]),
    (22391,[5,18,28]),
    (14432,[12,18,30]),
    (16269,[7,10,18]),
    (9980,[11,12,24]),
    (37802,[10,11,24]),
    (598,[1,23,24]),
    (847,[5,12,24]),
    (64085,[5,11,28]),
    (12408,[3,12,28]),
    (8742,[1,11,12]),
    (17409,[10,11,12]),
    (5441,[10,10,11]),
    (16622,[3,10,11]),
    (5339,[1,10,23]),
    (7271,[1,5,23]),
    (4013,[3,12,23]),
    (24999,[5,10,23]),
    (25995,[1,10,30]),
    (14647,[3,12,30]),
    (4436,[7,10,29]),
    (1399,[3,10,29]),
    (44570,[3,3,29]),
    (45980,[3,5,29]),
    (20502,[1,12,20]),
    (12371,[1,7,12]),
    (51,[1,10,12]),
    (1399,[7,10,20]),
    (14036,[3,5,20]),
    (18312,[3,7,10]),
    (51112,[5,7,10]),
    (26450,[17,31]),
    (100000,[4,31]),
    (1275,[8,31]),
    (5465,[16,31]),
    (38377,[11,31]),
    (3202,[20,31]),
    (31994,[7,31]),
    (24926,[1,32]),
    (27115,[6,33]),
    (34580,[3,34]),
    (26450,[5,35]),
    (8911,[12,36]),
    (8538,[28,37]),
    (226,[30,37]),
    (25235,[29,37]),
    (10676,[7,37]),
    (20644,[10,37]),
    (37391,[1,38]),
    (21624,[4,39]),
    (358,[22,39]),
    (22035,[10,39]),
    (16636,[5,39]),
    (22607,[1,40]),
    (15269,[4,41]),
    (36245,[15,41]),
    (14106,[16,41]),
    (20814,[30,41]),
    (59871,[20,41]),
    (19088,[7,41]),
    (13558,[10,41]),
    (22166,[17,42]),
    (8967,[14,42]),
    (54902,[16,42]),
    (9927,[28,42]),
    (15875,[30,42]),
    (22272,[29,42]),
    (21858,[20,42]),
    (17724,[10,42]),
    (15711,[5,42]),
    (5341,[12,43]),
    (57358,[9,44]),
    (1428,[0,44]),
    (2311,[6,44]),
    (27857,[24,44]),
    (29841,[7,44]),
    (22394,[3,44]),
    (7770,[2,45]),
    (100000,[19,45]),
    (61837,[22,45]),
    (53093,[24,45]),
    (23463,[28,45]),
    (2083,[30,45]),
    (2678,[1,45]),
    (5490,[10,45]),
    (16552,[3,45]),
    (22339,[12,46]),
    (3995,[12,47]),
    (6700,[2,48]),
    (11876,[24,48]),
    (20112,[11,48]),
    (8273,[23,48]),
    (10489,[20,48]),
    (52482,[10,48]),
    (23482,[3,48]),
    (13409,[5,48]),
    (13999,[4,49]),
    (14597,[8,49]),
    (25478,[15,49]),
    (55519,[16,49]),
    (8116,[28,49]),
    (18652,[1,49]),
    (4690,[7,49]),
    (28244,[9,50]),
    (51107,[13,50]),
    (20814,[14,50]),
    (8938,[0,50]),
    (17959,[21,50]),
    (8273,[4,50]),
    (23059,[26,50]),
    (8268,[18,50]),
    (14036,[20,50]),
    (10676,[7,50]),
    (6511,[12,50]),
    (20064,[3,50]),
    (13657,[2,51]),
    (65005,[13,51]),
    (25238,[0,51]),
    (113,[25,51]),
    (11592,[26,51]),
    (6136,[22,51]),
    (21360,[30,51]),
    (1352,[5,51]),
    (1896,[14,52]),
    (22386,[4,52]),
    (22617,[8,52]),
    (4861,[18,52]),
    (3402,[11,52]),
    (12875,[20,52]),
    (457,[3,52]),
    (11876,[9,53]),
    (8938,[17,53]),
    (2153,[4,53]),
    (2153,[20,53]),
    (6657,[9,54]),
    (20814,[17,54]),
    (43148,[21,54]),
    (23845,[4,54]),
    (12639,[10,54]),
    (598,[1,55]),
    (18422,[20,55]),
    (94229,[56]),
    (22035,[13,56]),
    (9980,[17,56]),
    (10269,[0,56]),
    (3202,[19,56]),
    (36466,[22,56]),
    (5341,[27,56]),
    (2153,[29,56]),
    (64085,[5,56]),
    (2329,[10,57]),
    (4355,[5,57]),
    (319,[2,58]),
    (8695,[25,58]),
    (49944,[19,58]),
    (7742,[22,58]),
    (8368,[24,58]),
    (19890,[28,58]),
    (10958,[11,58]),
    (35540,[23,58]),
    (8938,[30,58]),
    (22391,[5,58]),
    (3508,[1,59]),
    (3871,[12,59]),
    (17634,[0,60]),
    (35246,[20,60]),
    (7244,[3,60]),
    (19413,[61]),
    (1697,[2,61]),
    (61422,[9,61]),
    (2153,[0,61]),
    (43483,[4,61]),
    (21587,[6,61]),
    (25061,[19,61]),
    (27358,[27,61]),
    (7465,[18,61]),
    (36824,[24,61]),
    (3401,[11,61]),
    (23364,[29,61]),
    (6221,[7,61]),
    (9097,[1,62]),
    (847,[12,63]),
    (36466,[22,64]),
    (9980,[14,65]),
    (17378,[22,65]),
    (1706,[18,65]),
    (43483,[20,65]),
    (953,[3,65]),
    (3401,[1,66]),
    (9980,[14,67]),
    (19009,[8,67]),
    (506,[18,67]),
    (8116,[28,67]),
    (6136,[7,67]),
    (14729,[12,68]),
    (78674,[12,69]),
    (46883,[12,70]),
    (10269,[0,71]),
    (36251,[1,72]),
    (2666,[1,73]),
    (585,[12,74]),
    (21226,[1,75]),
    (8791,[2,76]),
    (21587,[6,76]),
    (25061,[19,76]),
    (15366,[22,76]),
    (36824,[24,76]),
    (23364,[29,76]),
    (34580,[3,76]),
    (16269,[5,76]),
    (1399,[10,77]),
    (27426,[2,78]),
    (17736,[14,78]),
    (42131,[0,78]),
    (978,[21,78]),
    (47006,[4,78]),
    (24344,[1,79]),
    (1678,[10,80]),
    (9897,[12,81]),
    (25942,[3,82]),
    (28319,[12,83]),
    (19582,[1,84]),
    (5696,[1,85]),
    (18047,[12,86]),
    (5393,[1,87]),
    (2654,[1,88]),
    (2404,[1,89]),
    (8010,[12,90]),
    (48,[10,90])]⟩

theorem terminalRootpmmppmmppmmpm_checked : combinationRootpmmppmmppmmpm.check polynomialsRootpmmppmmppmmpm boxRootpmmppmmppmmpm = true := by decide +kernel

theorem caseRootpmmppmmppmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmpm) : False :=
  Combination.false_of_check (boxRootpmmppmmppmmpm_sound S hp) (factorsRootpmmppmmppmmpm_sound S hp) terminalRootpmmppmmppmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
