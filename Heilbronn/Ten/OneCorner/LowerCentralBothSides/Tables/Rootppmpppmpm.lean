module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmp

/-! Exact signed and affine deductions for rootppmpppmpm. -/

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

def pathRootppmpppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) false]

def inputRootppmpppmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : inputRootppmpppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpm) (by decide +kernel) hp))) (boxRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmpm : List SignStep := [
   .box (0,3,7) true (34173953513/500000000000),
   .box (0,7,8) false (1247546603/31250000000),
   .box (1,4,5) false (-23553073161/500000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-5199945913/500000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,6,8,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,2,4,6,7⟩ (Bracket.fact (8,4,6) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppmpm : List SFact := conclusions (initial ++ pathRootppmpppmpm) traceRootppmpppmpm

theorem signsRootppmpppmpm_checked :
    replaySigns inputRootppmpppmpm (initial ++ pathRootppmpppmpm) traceRootppmpppmpm = some tableRootppmpppmpm := by decide +kernel

theorem signsRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : AllHold (SFact.Holds V) tableRootppmpppmpm :=
  S.stage_signs hp (inputRootppmpppmpm_sound S hp) signsRootppmpppmpm_checked

def seedsRootppmpppmpm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.ancestor ⟨16,true,(254879/1000000)⟩ 2,(254879/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 3,(444837/1000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨46,true,(113067/1000000)⟩ 4,(113067/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(18159/125000)⟩ 5,(18159/125000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 6,(428087/1000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(122923/1000000)⟩ 7,(122923/1000000)),
   (.ancestor ⟨127,true,(72457/500000)⟩ 8,(72457/500000)),
   (.ancestor ⟨129,true,(19603/200000)⟩ 9,(19603/200000)),
   (.ancestor ⟨135,true,(20051/62500)⟩ 10,(20051/62500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(315951/1000000)⟩ 11,(315951/1000000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(4213/31250)⟩ 12,(4213/31250)),
   (.ancestor ⟨159,true,(94457/1000000)⟩ 13,(94457/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨169,true,(49069/500000)⟩ 14,(49069/500000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨245,true,(110997/1000000)⟩ 15,(110997/1000000)),
   (.ancestor ⟨247,true,(110997/1000000)⟩ 16,(110997/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 17,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(49647/500000)⟩ 18,(49647/500000)),
   (.ancestor ⟨269,true,(11777/125000)⟩ 19,(11777/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨378,true,(107623/1000000)⟩ 20,(107623/1000000)),
   (.ancestor ⟨457,true,(95583/1000000)⟩ 21,(95583/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 22,(12089/15625)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 23,(147517/200000)),
   (.cap (0,4,5) false .box,(56818562921/100000000000)),
   (.cap (0,5,9) true .box,(60583227321/100000000000)),
   (.ancestor ⟨78,false,(414129/500000)⟩ 24,(414129/500000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 25,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨135,false,(370217/500000)⟩ 26,(370217/500000)),
   (.ancestor ⟨137,false,(399231/1000000)⟩ 27,(399231/1000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.ancestor ⟨178,false,(296009/500000)⟩ 28,(296009/500000)),
   (.cap (2,3,4) true .box,(53829/100000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 29,(291517/500000)),
   (.ancestor ⟨247,false,(277909/500000)⟩ 30,(277909/500000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(153271831137/250000000000)),
   (.cap (3,4,5) true .box,(67263256279/100000000000)),
   (.ancestor ⟨346,false,(86813/200000)⟩ 31,(86813/200000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (4,6,9) false .box,(52826647869/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000)),
   (.cap (7,8,9) false .box,(5409706533/12500000000))]

def ancestorsRootppmpppmpm : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨16,true,(254879/1000000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨46,true,(113067/1000000)⟩,
   ⟨67,true,(18159/125000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨126,true,(122923/1000000)⟩,
   ⟨127,true,(72457/500000)⟩,
   ⟨129,true,(19603/200000)⟩,
   ⟨135,true,(20051/62500)⟩,
   ⟨145,true,(315951/1000000)⟩,
   ⟨156,true,(4213/31250)⟩,
   ⟨159,true,(94457/1000000)⟩,
   ⟨169,true,(49069/500000)⟩,
   ⟨245,true,(110997/1000000)⟩,
   ⟨247,true,(110997/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(49647/500000)⟩,
   ⟨269,true,(11777/125000)⟩,
   ⟨378,true,(107623/1000000)⟩,
   ⟨457,true,(95583/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨78,false,(414129/500000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨135,false,(370217/500000)⟩,
   ⟨137,false,(399231/1000000)⟩,
   ⟨178,false,(296009/500000)⟩,
   ⟨237,false,(291517/500000)⟩,
   ⟨247,false,(277909/500000)⟩,
   ⟨346,false,(86813/200000)⟩]

theorem seedsRootppmpppmpm_checked :
    (seedsRootppmpppmpm.all (fun (b,v) => b.check inputRootppmpppmpm tableRootppmpppmpm ancestorsRootppmpppmpm v)) = true := by decide +kernel

private theorem ancestorRootppmpppmpmValue0 :
    recordAt recordsRootppmpppmp 192 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue1 :
    recordAt recordsRootppmpppmp 189 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue2 :
    recordAt recordsRootppmpppmp 193 = (⟨16,true,(254879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue3 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue4 :
    recordAt recordsRootppmpppmp 103 = (⟨46,true,(113067/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue5 :
    recordAt recordsRootppmpppmp 165 = (⟨67,true,(18159/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue6 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue7 :
    recordAt recordsRootppmpppmp 166 = (⟨126,true,(122923/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue8 :
    recordAt recordsRootppmpppmp 187 = (⟨127,true,(72457/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue9 :
    recordAt recordsRootppmpppmp 196 = (⟨129,true,(19603/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue10 :
    recordAt recordsRootppmpppmp 195 = (⟨135,true,(20051/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue11 :
    recordAt recordsRootppmpppmp 182 = (⟨145,true,(315951/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue12 :
    recordAt recordsRootppmpppmp 194 = (⟨156,true,(4213/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue13 :
    recordAt recordsRootppmpppmp 183 = (⟨159,true,(94457/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue14 :
    recordAt recordsRootppmpppmp 173 = (⟨169,true,(49069/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue15 :
    recordAt recordsRootppmpppmp 35 = (⟨245,true,(110997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue16 :
    recordAt recordsRootppmpppmp 36 = (⟨247,true,(110997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue17 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue18 :
    recordAt recordsRootppmpppmp 95 = (⟨268,true,(49647/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue19 :
    recordAt recordsRootppmpppmp 198 = (⟨269,true,(11777/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue20 :
    recordAt recordsRootppmpppmp 83 = (⟨378,true,(107623/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue21 :
    recordAt recordsRootppmpppmp 112 = (⟨457,true,(95583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue22 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue23 :
    recordAt recordsRootppmpppmp 87 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue24 :
    recordAt recordsRootppmpppmp 80 = (⟨78,false,(414129/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue25 :
    recordAt recordsRootppmpppmp 65 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue26 :
    recordAt recordsRootppmpppmp 84 = (⟨135,false,(370217/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue27 :
    recordAt recordsRootppmpppmp 81 = (⟨137,false,(399231/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue28 :
    recordAt recordsRootppmpppmp 82 = (⟨178,false,(296009/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue29 :
    recordAt recordsRootppmpppmp 88 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue30 :
    recordAt recordsRootppmpppmp 98 = (⟨247,false,(277909/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmValue31 :
    recordAt recordsRootppmpppmp 93 = (⟨346,false,(86813/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : RecordsHold A ancestorsRootppmpppmpm := by
  intro i hi
  have h : i < 32 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue0 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 192)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue1 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 189)
  · change (⟨16,true,(254879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue2 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 193)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 143)
  · change (⟨46,true,(113067/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue4 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 103)
  · change (⟨67,true,(18159/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue5 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 165)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 121)
  · change (⟨126,true,(122923/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue7 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 166)
  · change (⟨127,true,(72457/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue8 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 187)
  · change (⟨129,true,(19603/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue9 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 196)
  · change (⟨135,true,(20051/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue10 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 195)
  · change (⟨145,true,(315951/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue11 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 182)
  · change (⟨156,true,(4213/31250)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue12 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 194)
  · change (⟨159,true,(94457/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue13 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 183)
  · change (⟨169,true,(49069/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue14 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 173)
  · change (⟨245,true,(110997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue15 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 35)
  · change (⟨247,true,(110997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue16 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 36)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(49647/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue18 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 95)
  · change (⟨269,true,(11777/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue19 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 198)
  · change (⟨378,true,(107623/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue20 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 83)
  · change (⟨457,true,(95583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue21 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 112)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue22 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue23 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 87)
  · change (⟨78,false,(414129/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue24 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 80)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue25 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 65)
  · change (⟨135,false,(370217/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue26 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 84)
  · change (⟨137,false,(399231/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue27 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 81)
  · change (⟨178,false,(296009/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue28 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 82)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue29 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 88)
  · change (⟨247,false,(277909/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue30 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 98)
  · change (⟨346,false,(86813/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmValue31 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpm) (by decide +kernel) hp)) 93)

def stepsRootppmpppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,43,54],⟨278,true,(142647/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [83,50,55],⟨479,false,(342267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,8⟩)) [86,0,21,8,59],⟨128,true,(30157/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 6 7 9)) [42,29,55,18,44,28,72],⟨279,true,(100957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,53,5,34,2,89,67],⟨79,true,(63417/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [86,77],⟨248,true,(130287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [61,41,15,6,16,42,55],⟨567,true,(100339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,5,false⟩) [68,45,28,25,69,80],⟨357,false,(617043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,2,8,false⟩) [69,46,30,24,88,36,40],⟨268,true,(100257/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [76,47,42,35,9,10,90],⟨69,true,(27359/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,2,true⟩) [79,54,94,42,59,60],⟨26,false,(296087/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,92,47,46,36,40,86],⟨268,true,(60991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [83,55,53,50,5,7,9],⟨27,true,(164987/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [83,55,53,50,18,20,22],⟨127,true,(166427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,26,30,31],⟨157,true,(28111/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [83,55,53,50,81,82],⟨347,false,(404071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,91,78],⟨247,false,(1109/2000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,28,100],⟨145,true,(164569/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,97,54],⟨278,true,(153991/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,6⟩)) [6,3,0,14,96],⟨15,true,(95577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,9⟩)) [9,14,6,95,96],⟨59,true,(11871/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [7,25,42,1,98,24,66],⟨67,true,(146681/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [104,102],⟨248,true,(28209/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [96,39,14,6,4,22,33],⟨159,true,(47297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [96,39,14,6,13,38,50],⟨457,true,(47913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [61,41,106,6,107,42,55],⟨567,true,(100537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,5,true⟩) [71,110,100,28,58,63],⟨57,false,(494967/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,5,false⟩) [72,50,32,28,105,11,14],⟨57,true,(467/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,23,100],⟨156,true,(34231/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [76,47,42,35,75,101],⟨346,false,(215509/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,7,false⟩) [93,111,47,46,62,112],⟨67,false,(11797/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,111,47,46,36,40,104],⟨268,true,(125401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,103,114,109],⟨157,true,(17917/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [83,55,53,50,115,82],⟨347,false,(201767/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,108,78],⟨247,false,(110619/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,114],⟨135,true,(80731/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,118],⟨145,true,(166081/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,117,54],⟨278,true,(311401/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [123,120],⟨248,true,(71519/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,121,118],⟨156,true,(17213/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [76,47,42,35,75,119],⟨346,false,(430933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,111,47,46,36,40,123],⟨268,true,(125917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,122,125,109],⟨157,true,(72003/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [83,55,53,50,126,82],⟨347,false,(1261/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,124,78],⟨247,false,(276417/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,125],⟨135,true,(40463/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,128],⟨145,true,(10401/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,127,54],⟨278,true,(311917/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [133,130],⟨248,true,(28671/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,131,128],⟨156,true,(27587/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,3,4,true⟩) [76,47,42,35,75,129],⟨346,false,(43093/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,111,47,46,36,40,133],⟨268,true,(62997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,132,135,109],⟨157,true,(28833/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [83,55,53,50,136,82],⟨347,false,(403519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,134,78],⟨247,false,(552793/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,135],⟨135,true,(64787/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,138],⟨145,true,(332991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,137,54],⟨278,true,(155997/500000)⟩⟩,
   ⟨.support (.pentagon (8,2,0,9,7) false) [143,85],⟨289,true,(90003/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [143,140],⟨248,true,(143403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,141,138],⟨156,true,(137997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,111,47,46,36,40,143],⟨268,true,(63003/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,142,146,109],⟨157,true,(36051/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,145,78],⟨247,false,(276393/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,146],⟨135,true,(323997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,148],⟨145,true,(33303/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,147,54],⟨278,true,(156003/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [152,29,56,18,144,28,73],⟨279,true,(52587/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,53,5,34,2,153,67],⟨79,true,(12853/100000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [152,149],⟨248,true,(143411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,150,148],⟨156,true,(69007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [93,111,47,46,36,40,152],⟨268,true,(15751/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,151,156,109],⟨157,true,(72107/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,4,true⟩) [84,56,53,52,155,78],⟨247,false,(110557/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,156],⟨135,true,(162007/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,158],⟨145,true,(4163/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [42,157,54],⟨278,true,(39001/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 7 8 9)) [56,7,17,42,154,157,65],⟨269,true,(24737/250000)⟩⟩,
   ⟨.support (.pentagon (8,2,0,9,7) false) [162,85],⟨289,true,(90007/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [162,159],⟨248,true,(35853/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,160,158],⟨156,true,(69009/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,161,166,109],⟨157,true,(18027/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,166],⟨135,true,(162009/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,167],⟨145,true,(166521/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [162,29,56,18,164,28,73],⟨279,true,(13147/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,53,5,34,2,170,67],⟨79,true,(128531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [53,13,171],⟨49,true,(314531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [38,170,53],⟨249,true,(309173/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,7,9,false⟩) [96,39,14,6,171,170,55],⟨579,true,(25123/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [76,47,42,35,9,10,171],⟨69,true,(55007/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [76,47,42,35,19,168,167],⟨156,true,(138019/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [83,55,53,50,169,176,109],⟨157,true,(144217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [46,24,176],⟨135,true,(324019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [110,28,177],⟨145,true,(333043/1000000)⟩⟩]

def recordsRootppmpppmpm : Array Endpoint := recordsThrough seedsRootppmpppmpm stepsRootppmpppmpm 94

theorem recordsRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : RecordsHold A recordsRootppmpppmpm := by
  have hsigns := signsRootppmpppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmpm_sound S hp) (ancestorsRootppmpppmpm_sound S hp) seedsRootppmpppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmpm stepsRootppmpppmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmpm stepsRootppmpppmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmpm stepsRootppmpppmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmpm stepsRootppmpppmpm 94) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpppmpm.drop 72).take 22) (by decide +kernel)
  exact h3

def factorsRootppmpppmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,6),5,4,9,false⟩,96,39,14,6,172,173,51⟩,[((-43687773/500000000),[]),((-93/1000),[1]),((93/1000),[1,13]),((-296087/500000),[3,5]),((93/1000),[3,7]),((156587/500000),[3,13]),((296087/500000),[4]),((-296087/500000),[4,13]),((296087/500000),[5,12]),((-93/1000),[6]),((93/1000),[6,13]),((-93/1000),[7,12]),((-156587/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(4,9,6),7,0,2,false⟩,83,55,50,53,5,9,7⟩,[((-6954534755451/100000000000000),[]),((-93/1000),[1]),((-93/1000),[1,7]),((52826647869/100000000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,6,9) true 163,[((-24737/250000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (4,6,9) false 51,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,5) false 178,[((-324019/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,5,6) true 14,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 174,[((-25123/250000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,7,9) true 55,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,1,0) true,(0,2,6),(0,1,2),(1,2,6),true,false,true,(1023/1000),96,0⟩,[((-26182085149/125000000000),[]),((-215413/500000),[0,1]),((1023/1000),[0,6]),((88427/250000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (1,0,5,6,4) true,(0,1,4),(1,4,6),(0,1,6),false,false,false,(1023/1000),57,27⟩,[((-3372831/15625000),[]),((464/15625),[0,3]),((31163/125000),[0,6]),((-12089/15625),[3,7]),((12089/15625),[6])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),116,3⟩,[((-3006807563/20000000000),[]),((-8663/20000),[0,6]),((1023/1000),[0,8]),((254879/1000000),[6,9]),((-254879/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),96,9⟩,[((-5712096229427049/25000000000000000),[]),((19291952127/50000000000),[1,7]),((-215413/500000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),7,61⟩,[((-245363481/1000000000),[]),((879439/1000000),[1,7]),((-93/125),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,5,6,7,9) true,(0,5,9),(0,7,9),(0,5,7),true,true,true,(1023/1000),64,171⟩,[((-7786822790795451/100000000000000000),[]),((1023/1000),[4,9]),((-894469/1000000),[4,13]),((-1023/1000),[5,8]),((894469/1000000),[5,12]),((60583227321/100000000000),[8,13]),((-60583227321/100000000000),[9,12])]⟩]

def polynomialsRootppmpppmpm : List Polynomial := factorsRootppmpppmpm.map PhysicalFactor.polynomial

theorem factorsRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : ∀ p ∈ polynomialsRootppmpppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmpm_sound S hp) (signsRootppmpppmpm_sound S hp) (recordsRootppmpppmpm_sound S hp)
  decide +kernel

def midRootppmpppmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((209853/1000000),(617011/1000000)),((105749/1000000),(27653/62500)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((16261/62500),(332807/500000)),((66089/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmpppmpm : List Cut := [
   ⟨3,7,false,(63941/100000)⟩,
   ⟨2,6,true,(76931/250000)⟩,
   ⟨5,4,true,(196339/1000000)⟩,
   ⟨4,5,false,(555741/1000000)⟩,
   ⟨6,8,true,(56129/250000)⟩,
   ⟨7,8,true,(7689/31250)⟩,
   ⟨8,6,true,(311149/1000000)⟩,
   ⟨9,6,true,(159677/500000)⟩,
   ⟨10,8,true,(15399/62500)⟩,
   ⟨11,6,true,(93509/250000)⟩,
   ⟨12,6,true,(77887/200000)⟩,
   ⟨13,5,false,(122427/250000)⟩,
   ⟨0,5,false,(27653/62500)⟩,
   ⟨1,9,true,(66089/125000)⟩,
   ⟨5,4,true,(209853/1000000)⟩,
   ⟨10,8,true,(16261/62500)⟩]

theorem midRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : midRootppmpppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpm) : boxRootppmpppmpm.Holds x := by
  have hb := midRootppmpppmpm_sound S hp
  have hf := factorsRootppmpppmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((209853/1000000),(617011/1000000)),((105749/1000000),(27653/62500)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((16261/62500),(332807/500000)),((66089/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmpm.drop 0).take 16) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
