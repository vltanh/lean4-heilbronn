module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmpm

/-! Exact signed and affine deductions for rootppmpppmpmp. -/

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

def pathRootppmpppmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) false,Bracket.fact (0,3,5) true]

def inputRootppmpppmpmp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((209853/1000000),(617011/1000000)),((105749/1000000),(27653/62500)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((16261/62500),(332807/500000)),((66089/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmp) : inputRootppmpppmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmp) (by decide +kernel) hp))) (boxRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmpmp : List SignStep := [
   .box (0,3,7) true (28433953513/500000000000),
   .box (0,5,9) true (13074777527/500000000000),
   .box (0,6,9) true (-3421374677/100000000000),
   .box (0,7,8) false (1983884501/62500000000),
   .box (1,3,5) false (10623969233/1000000000000),
   .box (1,4,5) false (-138601956891/1000000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-57290549833/500000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,3,5,6⟩ (Bracket.fact (0,3,6) true),
   .plucker ⟨0,1,3,6,8⟩ (Bracket.fact (0,6,8) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,6,8,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,0,4,6,7⟩ (Bracket.fact (8,4,6) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppmpmp : List SFact := conclusions (initial ++ pathRootppmpppmpmp) traceRootppmpppmpmp

theorem signsRootppmpppmpmp_checked :
    replaySigns inputRootppmpppmpmp (initial ++ pathRootppmpppmpmp) traceRootppmpppmpmp = some tableRootppmpppmpmp := by decide +kernel

theorem signsRootppmpppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmp) : AllHold (SFact.Holds V) tableRootppmpppmpmp :=
  S.stage_signs hp (inputRootppmpppmpmp_sound S hp) signsRootppmpppmpmp_checked

def seedsRootppmpppmpmp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(4293903/25000000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.ancestor ⟨27,true,(164987/500000)⟩ 2,(164987/500000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [5,6],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [5],(279/1000)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 3,(156869/1000000)),
   (.cost (0,3,9) true [5,6],(347/500)),
   (.ancestor ⟨46,true,(113067/1000000)⟩ 4,(113067/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨57,true,(467/5000)⟩ 5,(467/5000)),
   (.cost (0,7,8) false [5,6],(347/500)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 6,(428087/1000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(166427/1000000)⟩ 7,(166427/1000000)),
   (.ancestor ⟨129,true,(19603/200000)⟩ 8,(19603/200000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(333043/1000000)⟩ 9,(333043/1000000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(35853/250000)⟩ 10,(35853/250000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 11,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨278,true,(39001/125000)⟩ 12,(39001/125000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(107623/1000000)⟩ 13,(107623/1000000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 14,(12089/15625)),
   (.cap (0,1,7) false .box,(3659878579/6250000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,6) true .box,(56232209099/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(20706097/25000000)),
   (.cap (0,3,6) true .box,(24727009/50000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 15,(147517/200000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,8) false .box,(95117462921/100000000000)),
   (.ancestor ⟨78,false,(414129/500000)⟩ 16,(414129/500000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.ancestor ⟨178,false,(296009/500000)⟩ 17,(296009/500000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 18,(291517/500000)),
   (.cap (3,4,5) true .box,(63953256679/100000000000)),
   (.ancestor ⟨347,false,(403519/1000000)⟩ 19,(403519/1000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmpppmpmp : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨27,true,(164987/500000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨46,true,(113067/1000000)⟩,
   ⟨57,true,(467/5000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨127,true,(166427/1000000)⟩,
   ⟨129,true,(19603/200000)⟩,
   ⟨145,true,(333043/1000000)⟩,
   ⟨248,true,(35853/250000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨278,true,(39001/125000)⟩,
   ⟨378,true,(107623/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨78,false,(414129/500000)⟩,
   ⟨178,false,(296009/500000)⟩,
   ⟨237,false,(291517/500000)⟩,
   ⟨347,false,(403519/1000000)⟩]

theorem seedsRootppmpppmpmp_checked :
    (seedsRootppmpppmpmp.all (fun (b,v) => b.check inputRootppmpppmpmp tableRootppmpppmpmp ancestorsRootppmpppmpmp v)) = true := by decide +kernel

private theorem ancestorRootppmpppmpmpValue0 :
    recordAt recordsRootppmpppmpm 0 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue1 :
    recordAt recordsRootppmpppmpm 2 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue2 :
    recordAt recordsRootppmpppmpm 98 = (⟨27,true,(164987/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue3 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue4 :
    recordAt recordsRootppmpppmpm 12 = (⟨46,true,(113067/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue5 :
    recordAt recordsRootppmpppmpm 113 = (⟨57,true,(467/5000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue6 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue7 :
    recordAt recordsRootppmpppmpm 99 = (⟨127,true,(166427/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue8 :
    recordAt recordsRootppmpppmpm 22 = (⟨129,true,(19603/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue9 :
    recordAt recordsRootppmpppmpm 179 = (⟨145,true,(333043/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue10 :
    recordAt recordsRootppmpppmpm 165 = (⟨248,true,(35853/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue11 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue12 :
    recordAt recordsRootppmpppmpm 162 = (⟨278,true,(39001/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue13 :
    recordAt recordsRootppmpppmpm 48 = (⟨378,true,(107623/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue14 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue15 :
    recordAt recordsRootppmpppmpm 62 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue16 :
    recordAt recordsRootppmpppmpm 65 = (⟨78,false,(414129/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue17 :
    recordAt recordsRootppmpppmpm 74 = (⟨178,false,(296009/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue18 :
    recordAt recordsRootppmpppmpm 76 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmpValue19 :
    recordAt recordsRootppmpppmpm 139 = (⟨347,false,(403519/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmp) : RecordsHold A ancestorsRootppmpppmpmp := by
  intro i hi
  have h : i < 20 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue0 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 0)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue1 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 2)
  · change (⟨27,true,(164987/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue2 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 98)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 124)
  · change (⟨46,true,(113067/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue4 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 12)
  · change (⟨57,true,(467/5000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue5 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 113)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 121)
  · change (⟨127,true,(166427/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue7 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 99)
  · change (⟨129,true,(19603/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue8 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 22)
  · change (⟨145,true,(333043/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue9 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 179)
  · change (⟨248,true,(35853/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue10 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 165)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 132)
  · change (⟨278,true,(39001/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue12 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 162)
  · change (⟨378,true,(107623/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue13 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 48)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue15 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 62)
  · change (⟨78,false,(414129/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue16 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 65)
  · change (⟨178,false,(296009/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue17 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 74)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue18 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 76)
  · change (⟨347,false,(403519/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmpValue19 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmp) (by decide +kernel) hp)) 139)

def stepsRootppmpppmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [52,27,12],⟨16,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [60,11,19],⟨357,false,(110237/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [60,42,12],⟨67,false,(73117/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,18,11,16,59],⟨45,true,(151771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [58,73,12,17,13],⟨46,false,(79783/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [28,3,34,1,54],⟨139,true,(31247/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [26,12,27,10,52],⟨346,true,(161843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [28,12,27,13,52],⟨367,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [36,10,41,5,62],⟨234,true,(7489/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [77,74,45,10,67],⟨46,true,(2177/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [27,80,30,12,71],⟨346,true,(178821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [81,18,45,12,75],⟨356,true,(26683/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [28,17,31,13,54],⟨347,true,(31247/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [28,17,31,13,68],⟨17,true,(181381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,8,9⟩)) [34,20,84,51,65],⟨79,true,(137513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,3,6⟩)) [39,13,78,8,66],⟨67,true,(10557/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,2,6,9⟩)) [39,85,8,50,73],⟨279,true,(59461/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,8⟩)) [83,20,44,17,60],⟨478,true,(32793/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [22,11,29,4,23,10,52],⟨245,true,(187191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [39,1,33,4,24,12,60],⟨126,true,(172113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [87,1,34,4,25,13,61],⟨127,true,(5417/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 6 7 8)) [39,14,49,4,40,12,60],⟨268,true,(4983/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [20,32,51,2,21,31,64],⟨79,true,(40687/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 0 4 5 6)) [74,78,45,13,18,83,72],⟨46,true,(166507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 1 3 6)) [1,45,27,74,12,29,67],⟨16,true,(134141/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 6)) [0,46,90,17,7,31,71],⟨247,true,(9213/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [1,45,26,18,2,82,58],⟨156,true,(77417/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 4 7)) [83,18,17,82,13,45,58],⟨567,true,(20789/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,50,76,86,3,78,61],⟨167,true,(99117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 0 2 3 6)) [4,49,12,40,7,44,63],⟨236,true,(80319/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [31,17,84],⟨14,true,(367381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,9))) [69,10,61],⟨49,false,(77239/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [82,11,18],⟨36,true,(73183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [78,60,86],⟨36,false,(465817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [48,17,93],⟨49,true,(87187/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [100,90,27],⟨123,true,(425751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [46,31,99],⟨146,true,(285117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [96,87,48],⟨249,true,(35933/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,8))) [39,92,49],⟨278,true,(21591/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [82,78,98],⟨357,true,(313533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [106],⟨134,false,(574249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [79],⟨124,false,(42511/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [52,27,103,95,52],⟨16,false,(123507/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,4,false⟩) [52,27,103,95,101,58],⟨46,false,(342857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,9,false⟩) [52,27,103,95,3,61],⟨69,false,(254261/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,7,false⟩) [52,27,103,95,13,28],⟨367,true,(26077/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,9,false⟩) [52,27,103,95,15,76],⟨369,true,(114951/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [56,37,18,6,17,96,46],⟨457,true,(50999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,9,false⟩) [56,37,18,6,105,108,47],⟨459,true,(15191/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,1,true⟩) [58,81,94,103,1,101],⟨16,true,(53873/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,7,true⟩) [58,81,94,103,13,17],⟨67,true,(43097/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,9,true⟩) [58,81,94,103,15,105],⟨69,true,(262779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,1,9,true⟩) [58,81,94,103,3,76,32],⟨169,true,(9943/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,3,4,true⟩) [58,81,94,103,58],⟨346,false,(73801/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,4,9,true⟩) [58,81,94,103,102,69],⟨469,false,(111447/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,1,true⟩) [104,82,18,11,1,120],⟨15,true,(38467/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [104,82,18,11,10,94],⟨45,true,(171799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,7,true⟩) [104,82,18,11,13,121],⟨57,true,(172973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,9,true⟩) [104,82,18,11,15,122],⟨59,true,(9551/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,6,false⟩) [104,82,18,11,113,27],⟨156,false,(278197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,9,true⟩) [104,82,18,11,3,76,123],⟨159,true,(10067/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,3,4,true⟩) [104,82,18,11,58,124],⟨345,false,(571199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,8,false⟩) [60,110,128,11,9,35,109],⟨258,true,(124831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,3,7,true⟩) [60,110,128,11,60],⟨357,false,(117903/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,2,8,false⟩) [60,116,121,103,9,35,109],⟨268,true,(96597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [61,117,122,103,53,111,32],⟨146,false,(227523/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,8,true⟩) [112,96,31,91,55,9,62],⟨78,false,(412289/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [111,83,31,28,52,58],⟨37,false,(36447/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [136,46,99,31,53,113],⟨17,false,(111683/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,1,true⟩) [132,45,82,81,1,101,126],⟨16,true,(153361/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,4,true⟩) [132,45,82,81,10,127],⟨46,true,(166777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [132,45,82,81,13,17,128],⟨67,true,(13493/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,9,true⟩) [132,45,82,81,15,105,129],⟨69,true,(60477/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,9,true⟩) [134,98,116,82,76,131,34],⟨169,true,(50873/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,1,true⟩) [125,50,48,46,101,140,3],⟨17,true,(194827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [125,50,48,46,22,90,25],⟨127,true,(189347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [125,50,48,46,29,97,131],⟨157,true,(160447/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [125,50,48,46,124,69],⟨347,false,(92923/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,2,5,true⟩) [70,51,48,88,89,133,38],⟨257,true,(131979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [31,17,145],⟨14,true,(380827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [149,6,128],⟨27,true,(6218/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [58,11,127],⟨345,false,(112689/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [138,11,128],⟨357,false,(462967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [138,116,142],⟨36,false,(51093/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [117,103,143],⟨39,true,(177517/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [118,31,147],⟨145,true,(71089/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [39,135,49],⟨278,true,(189597/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,6⟩)) [4,18,7,11,154],⟨25,true,(51279/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,18,11,141,154],⟨45,true,(195849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,9⟩)) [155,18,11,143,154],⟨59,true,(230359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [28,3,34,1,139],⟨139,true,(131069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,9⟩)) [161,103,27,155,52],⟨369,true,(118673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [81,159,45,10,152],⟨46,true,(35341/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [27,163,107,103,113],⟨346,true,(6319/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,4,5⟩)) [45,140,107,18,130],⟨46,true,(197849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [144,142,140,50,115],⟨167,true,(99289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [164,18,45,103,114],⟨356,true,(33563/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,9⟩)) [162,165,47,103,115],⟨346,true,(103389/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [28,17,31,13,139],⟨347,true,(131069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [28,17,31,13,148],⟨17,true,(196913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [44,142,13,49,137],⟨367,true,(2129/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [39,1,166,4,146,103,138],⟨126,true,(23497/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 8)) [151,43,157,103,9,171,137],⟨236,true,(38301/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 0 4 5 6)) [159,171,45,13,18,169,153],⟨46,true,(210769/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 1 3 6)) [1,45,27,159,103,156,152],⟨16,true,(165771/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 3 6 9)) [103,119,162,159,155,45,152],⟨69,true,(316297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 4 7)) [169,18,17,167,13,45,58],⟨567,true,(53859/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 6)) [150,50,174,34,175,48,136],⟨79,true,(94333/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [27,103,175],⟨13,true,(358637/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [31,17,170],⟨14,true,(382913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [168,103,174],⟨34,true,(710279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [167,11,18],⟨36,true,(80063/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [171,138,142],⟨36,false,(203301/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [162,182,176],⟨39,true,(377611/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [48,17,178],⟨49,true,(187333/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [173,172,27],⟨123,true,(472481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,7))) [167,171,177],⟨357,true,(17421/50000)⟩⟩,
   ⟨.support (.quad (3,0,7,4) [5,6] false (.standard 2)) [181,138],⟨347,true,(33269/250000)⟩⟩,
   ⟨.support (.pentagon (6,7,9,1,0) true) [142,113],⟨167,true,(111631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [186],⟨134,false,(527519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [52,27,182,175,52],⟨16,false,(116627/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,4,false⟩) [52,27,182,175,180,58],⟨46,false,(149901/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,9,false⟩) [52,27,182,175,3,61],⟨69,false,(237781/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,7,false⟩) [52,27,182,175,13,28],⟨367,true,(107217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,9,false⟩) [52,27,182,175,184,161],⟨369,true,(127547/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [57,38,160,158,142,39,50],⟨567,true,(55127/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,9,true⟩) [58,168,174,182,184,185],⟨69,true,(10533/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,1,9,true⟩) [58,168,174,182,3,161,32],⟨169,true,(102687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,3,4,true⟩) [58,168,174,182,58],⟨346,false,(297223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,1,true⟩) [183,167,18,11,179,175],⟨15,true,(23989/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [183,167,18,11,181,174],⟨45,true,(105333/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,7,true⟩) [183,167,18,11,13,142],⟨57,true,(104057/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,9,true⟩) [183,167,18,11,184,197],⟨59,true,(249831/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,6,false⟩) [183,167,18,11,191,27],⟨156,false,(231833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,9,true⟩) [183,167,18,11,3,161,198],⟨159,true,(51961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,3,4,true⟩) [183,167,18,11,58,199],⟨345,false,(517347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,3,false⟩) [138,187,202,11,52,28],⟨135,false,(3153/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [190,188,31,28,52,58],⟨37,false,(715579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,3,5,false⟩) [190,188,31,28,207,206],⟨357,false,(84579/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,1,true⟩) [206,45,167,168,179,180,200],⟨16,true,(18141/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,4,true⟩) [206,45,167,168,181,201],⟨46,true,(211883/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [206,45,167,168,13,17,202],⟨67,true,(247047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,9,true⟩) [206,45,167,168,184,185,203],⟨69,true,(93269/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,3,4,true⟩) [206,45,167,168,206],⟨346,false,(58019/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,1,9,true⟩) [209,196,194,167,161,205,34],⟨169,true,(52847/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [27,182,210],⟨13,true,(97009/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [168,182,211],⟨34,true,(738913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [208,182,212],⟨367,false,(3707/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [208,194,212],⟨36,false,(72263/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 6)) [195,182,213],⟨39,true,(6567/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [46,31,189],⟨146,true,(297631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [208,191,216,212,182],⟨17,false,(55463/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [217,18,11,211,219],⟨45,true,(30591/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [28,3,34,216,222],⟨139,true,(45539/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,9⟩)) [224,182,27,220,52],⟨369,true,(38271/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [168,223,45,217,206],⟨46,true,(57661/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [27,226,221,182,191],⟨346,true,(250299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [27,226,221,182,214],⟨16,true,(25157/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,4,5⟩)) [45,228,221,18,204],⟨46,true,(140431/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [227,18,45,182,192],⟨356,true,(176987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,9⟩)) [225,229,47,182,193],⟨346,true,(278293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,7,9⟩)) [218,193,182,50,212],⟨369,false,(2061/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,4,5⟩)) [214,204,45,27,230],⟨146,false,(82781/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,4,9⟩)) [231,215,47,27,233],⟨369,true,(16719/100000)⟩⟩]

def recordsRootppmpppmpmp : Array Endpoint := recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 164

private theorem areaRootppmpppmpmpSlice0 :
    runArea tableRootppmpppmpmp (seedRecords seedsRootppmpppmpmp) ((stepsRootppmpppmpmp.drop 0).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 20) := by decide +kernel

private theorem areaRootppmpppmpmpSlice1 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 20) ((stepsRootppmpppmpmp.drop 20).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 40) := by decide +kernel

private theorem areaRootppmpppmpmpSlice2 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 40) ((stepsRootppmpppmpmp.drop 40).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 60) := by decide +kernel

private theorem areaRootppmpppmpmpSlice3 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 60) ((stepsRootppmpppmpmp.drop 60).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 80) := by decide +kernel

private theorem areaRootppmpppmpmpSlice4 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 80) ((stepsRootppmpppmpmp.drop 80).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 100) := by decide +kernel

private theorem areaRootppmpppmpmpSlice5 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 100) ((stepsRootppmpppmpmp.drop 100).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 120) := by decide +kernel

private theorem areaRootppmpppmpmpSlice6 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 120) ((stepsRootppmpppmpmp.drop 120).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 140) := by decide +kernel

private theorem areaRootppmpppmpmpSlice7 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 140) ((stepsRootppmpppmpmp.drop 140).take 20) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 160) := by decide +kernel

private theorem areaRootppmpppmpmpSlice8 :
    runArea tableRootppmpppmpmp (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 160) ((stepsRootppmpppmpmp.drop 160).take 4) =
      some (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 164) := by decide +kernel

theorem recordsRootppmpppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmp) : RecordsHold A recordsRootppmpppmpmp := by
  have hsigns := signsRootppmpppmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmpmp_sound S hp) (ancestorsRootppmpppmpmp_sound S hp) seedsRootppmpppmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 20) :=
    S.run_area hsigns hbase areaRootppmpppmpmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 40) :=
    S.run_area hsigns h0 areaRootppmpppmpmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 60) :=
    S.run_area hsigns h1 areaRootppmpppmpmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 80) :=
    S.run_area hsigns h2 areaRootppmpppmpmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 100) :=
    S.run_area hsigns h3 areaRootppmpppmpmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 120) :=
    S.run_area hsigns h4 areaRootppmpppmpmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 140) :=
    S.run_area hsigns h5 areaRootppmpppmpmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 160) :=
    S.run_area hsigns h6 areaRootppmpppmpmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppmpppmpmp stepsRootppmpppmpmp 164) :=
    S.run_area hsigns h7 areaRootppmpppmpmpSlice8
  exact h8

def endRootppmpppmpmp : ScalarEnd := .interval 234 232

theorem terminalRootppmpppmpmp_checked : endRootppmpppmpmp.check tableRootppmpppmpmp recordsRootppmpppmpmp = true := by decide +kernel

theorem caseRootppmpppmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppmpmp) : False :=
  S.scalar_end (signsRootppmpppmpmp_sound S hp) (recordsRootppmpppmpmp_sound S hp) terminalRootppmpppmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
