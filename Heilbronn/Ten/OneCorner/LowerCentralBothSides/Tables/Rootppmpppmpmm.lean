module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmpm

/-! Exact signed and affine deductions for rootppmpppmpmm. -/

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

def pathRootppmpppmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) false,Bracket.fact (0,3,5) false]

def inputRootppmpppmpmm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((209853/1000000),(617011/1000000)),((105749/1000000),(27653/62500)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((16261/62500),(332807/500000)),((66089/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : inputRootppmpppmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmm) (by decide +kernel) hp))) (boxRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmpmm : List SignStep := [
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
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,6,8,9⟩ (Bracket.fact (7,6,9) false),
   .plucker ⟨8,2,4,6,7⟩ (Bracket.fact (8,4,6) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true)]

def tableRootppmpppmpmm : List SFact := conclusions (initial ++ pathRootppmpppmpmm) traceRootppmpppmpmm

theorem signsRootppmpppmpmm_checked :
    replaySigns inputRootppmpppmpmm (initial ++ pathRootppmpppmpmm) traceRootppmpppmpmm = some tableRootppmpppmpmm := by decide +kernel

theorem signsRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : AllHold (SFact.Holds V) tableRootppmpppmpmm :=
  S.stage_signs hp (inputRootppmpppmpmm_sound S hp) signsRootppmpppmpmm_checked

def seedsRootppmpppmpmm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.floor (0,1,5) false,(110844984159/1000000000000)),
   (.ancestor ⟨16,true,(254879/1000000)⟩ 2,(254879/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨69,true,(55007/250000)⟩ 3,(55007/250000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(166427/1000000)⟩ 4,(166427/1000000)),
   (.ancestor ⟨129,true,(19603/200000)⟩ 5,(19603/200000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(324019/1000000)⟩ 6,(324019/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 7,(60101/500000)),
   (.ancestor ⟨145,true,(333043/1000000)⟩ 8,(333043/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(138019/1000000)⟩ 9,(138019/1000000)),
   (.ancestor ⟨157,true,(144217/1000000)⟩ 10,(144217/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 11,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨245,true,(110997/1000000)⟩ 12,(110997/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 13,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨278,true,(39001/125000)⟩ 14,(39001/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨378,true,(107623/1000000)⟩ 15,(107623/1000000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,6) true .box,(56232209099/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 16,(147517/200000)),
   (.cap (0,4,5) false .box,(56818562921/100000000000)),
   (.cap (0,5,6) true .box,(70668128339/200000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 17,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨137,false,(399231/1000000)⟩ 18,(399231/1000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,5,7) true .box,(127898394701/250000000000)),
   (.cap (1,5,9) true .box,(96703136503/200000000000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 19,(291517/500000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(147000512097/250000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (3,5,7) false .box,(292316449747/500000000000)),
   (.cap (4,6,9) false .box,(52826647869/100000000000)),
   (.ancestor ⟨479,false,(342267/1000000)⟩ 20,(342267/1000000)),
   (.cap (7,8,9) false .box,(5409706533/12500000000))]

def ancestorsRootppmpppmpmm : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨16,true,(254879/1000000)⟩,
   ⟨69,true,(55007/250000)⟩,
   ⟨127,true,(166427/1000000)⟩,
   ⟨129,true,(19603/200000)⟩,
   ⟨135,true,(324019/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(333043/1000000)⟩,
   ⟨156,true,(138019/1000000)⟩,
   ⟨157,true,(144217/1000000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨245,true,(110997/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨278,true,(39001/125000)⟩,
   ⟨378,true,(107623/1000000)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨137,false,(399231/1000000)⟩,
   ⟨237,false,(291517/500000)⟩,
   ⟨479,false,(342267/1000000)⟩]

theorem seedsRootppmpppmpmm_checked :
    (seedsRootppmpppmpmm.all (fun (b,v) => b.check inputRootppmpppmpmm tableRootppmpppmpmm ancestorsRootppmpppmpmm v)) = true := by decide +kernel

private theorem ancestorRootppmpppmpmmValue0 :
    recordAt recordsRootppmpppmpm 0 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue1 :
    recordAt recordsRootppmpppmpm 2 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue2 :
    recordAt recordsRootppmpppmpm 3 = (⟨16,true,(254879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue3 :
    recordAt recordsRootppmpppmpm 175 = (⟨69,true,(55007/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue4 :
    recordAt recordsRootppmpppmpm 99 = (⟨127,true,(166427/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue5 :
    recordAt recordsRootppmpppmpm 22 = (⟨129,true,(19603/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue6 :
    recordAt recordsRootppmpppmpm 178 = (⟨135,true,(324019/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue7 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue8 :
    recordAt recordsRootppmpppmpm 179 = (⟨145,true,(333043/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue9 :
    recordAt recordsRootppmpppmpm 176 = (⟨156,true,(138019/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue10 :
    recordAt recordsRootppmpppmpm 177 = (⟨157,true,(144217/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue11 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue12 :
    recordAt recordsRootppmpppmpm 37 = (⟨245,true,(110997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue13 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue14 :
    recordAt recordsRootppmpppmpm 162 = (⟨278,true,(39001/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue15 :
    recordAt recordsRootppmpppmpm 48 = (⟨378,true,(107623/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue16 :
    recordAt recordsRootppmpppmpm 62 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue17 :
    recordAt recordsRootppmpppmpm 66 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue18 :
    recordAt recordsRootppmpppmpm 70 = (⟨137,false,(399231/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue19 :
    recordAt recordsRootppmpppmpm 76 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpmmValue20 :
    recordAt recordsRootppmpppmpm 87 = (⟨479,false,(342267/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : RecordsHold A ancestorsRootppmpppmpmm := by
  intro i hi
  have h : i < 21 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue0 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 0)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue1 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 2)
  · change (⟨16,true,(254879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue2 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 3)
  · change (⟨69,true,(55007/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue3 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 175)
  · change (⟨127,true,(166427/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue4 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 99)
  · change (⟨129,true,(19603/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue5 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 22)
  · change (⟨135,true,(324019/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue6 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 178)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(333043/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue8 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 179)
  · change (⟨156,true,(138019/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue9 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 176)
  · change (⟨157,true,(144217/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue10 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 177)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 130)
  · change (⟨245,true,(110997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue12 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 37)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue13 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 132)
  · change (⟨278,true,(39001/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue14 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 162)
  · change (⟨378,true,(107623/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue15 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 48)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue16 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 62)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue17 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 66)
  · change (⟨137,false,(399231/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue18 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 70)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue19 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 76)
  · change (⟨479,false,(342267/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpmmValue20 ▸ (S.area_record (recordsRootppmpppmpm_sound S (scope_sound (earlier := pathRootppmpppmpm) (later := pathRootppmpppmpmm) (by decide +kernel) hp)) 87)

def stepsRootppmpppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [32,7,10],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,6,9⟩)) [9,12,7,13,60],⟨59,true,(100201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [31,3,19,7,15,10,65],⟨45,true,(28519/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [0,42,14,11,81,25,56],⟨247,true,(111569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,45,81,29,1,40,65],⟨67,true,(30771/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [58,32,10,7,5,18,23],⟨159,true,(12109/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [59,36,83,7,56,65,19],⟨135,false,(736629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [60,37,12,7,11,84,49],⟨457,true,(96071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,6,7,false⟩) [61,39,82,7,85,40,54],⟨567,true,(12693/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,2,false⟩) [67,42,25,22,0,81,6],⟨27,true,(85111/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,5,true⟩) [69,88,28,25,57,63],⟨57,false,(494959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,0,7,false⟩) [77,89,45,44,62,91],⟨67,false,(581659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [77,89,45,44,35,38,41],⟨268,true,(63919/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,24,27,86],⟨157,true,(145693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [88,25,94],⟨145,true,(83691/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,93,53],⟨278,true,(156919/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,7) 6)) [44,45,89],⟨357,true,(35943/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,20,94],⟨156,true,(27651/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [77,89,45,44,35,38,96],⟨268,true,(128129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,95,98,86],⟨157,true,(146037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,98],⟨135,true,(64851/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [88,25,100],⟨145,true,(83777/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,99,53],⟨278,true,(314129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,101,100],⟨156,true,(138347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [77,89,45,44,35,38,103],⟨268,true,(5127/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,102,104,86],⟨157,true,(73057/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,104],⟨135,true,(324347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [88,25,106],⟨145,true,(67037/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,105,53],⟨278,true,(12567/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,107,106],⟨156,true,(69187/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [77,89,45,44,35,38,109],⟨268,true,(128183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,108,110,86],⟨157,true,(36533/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,110],⟨135,true,(162187/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [88,25,112],⟨145,true,(335203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,111,53],⟨278,true,(314183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 4 9)) [15,55,26,115,18,51,74],⟨178,true,(105041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [51,25,116],⟨148,true,(291041/1000000)⟩⟩,
   ⟨.support (.pentagon (8,2,0,9,7) false) [115,80],⟨289,true,(45317/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,113,112],⟨156,true,(138381/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,5),6,2,8,false⟩) [77,89,45,44,35,38,115],⟨268,true,(16023/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,114,119,86],⟨157,true,(146137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,119],⟨135,true,(324381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [88,25,121],⟨145,true,(41901/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,120,53],⟨278,true,(39273/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [75,120,53],⟨267,false,(366819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [124,26,55,15,118,25,70],⟨279,true,(52777/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [0,52,6,30,2,126,66],⟨79,true,(128683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [52,11,127],⟨49,true,(314683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [84,126,52],⟨249,true,(310123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,122,121],⟨156,true,(138383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [78,54,52,49,123,130,86],⟨157,true,(73069/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,130],⟨135,true,(324383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [73,45,40,33,16,132,131],⟨156,true,(8649/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [44,21,133],⟨135,true,(10137/31250)⟩⟩]

def recordsRootppmpppmpmm : Array Endpoint := recordsThrough seedsRootppmpppmpmm stepsRootppmpppmpmm 54

theorem recordsRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : RecordsHold A recordsRootppmpppmpmm := by
  have hsigns := signsRootppmpppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmpmm_sound S hp) (ancestorsRootppmpppmpmm_sound S hp) seedsRootppmpppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmpmm stepsRootppmpppmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmpmm stepsRootppmpppmpmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmpmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmpmm stepsRootppmpppmpmm 54) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppmpmm.drop 48).take 6) (by decide +kernel)
  exact h2

def factorsRootppmpppmpmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,6),5,4,9,false⟩,60,37,12,7,128,129,50⟩,[((-7904686338621/100000000000000),[]),((-93/1000),[1]),((93/1000),[1,13]),((-56232209099/100000000000),[3,5]),((93/1000),[3,7]),((28332209099/100000000000),[3,13]),((56232209099/100000000000),[4]),((-56232209099/100000000000),[4,13]),((56232209099/100000000000),[5,12]),((-93/1000),[6]),((93/1000),[6,13]),((-93/1000),[7,12]),((-28332209099/100000000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,3,4),7,1,3,false⟩,67,42,25,22,0,0,19⟩,[((-93/1000),[]),((-6452102079/12500000000),[0]),((-93/1000),[0,3]),((7614602079/12500000000),[0,8]),((93/1000),[2,3]),((-7614602079/12500000000),[2,8]),((7614602079/12500000000),[9])]⟩,
   ⟨.endpoint (3,4,9) true 76,[((-3089290109/6250000000),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (4,7,9) false 79,[((342267/1000000),[]),(1,[3,9]),((-1),[3,13]),((-1),[8]),(1,[8,13]),((-1),[9,12]),(1,[12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 35,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,8) false 124,[((-39273/125000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,5,8) false 38,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,5,6) false 37,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) true 40,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (3,4,8) true 43,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 47,[((-107623/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 44,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 46,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 52,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,6) true 48,[((-93/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (4,6,7) false 49,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,3) true 14,[((-390831989883/1000000000000),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 22,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 117,[((-291041/1000000),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,7) true 90,[((-85111/250000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 8,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 10,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,7) true 11,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,6) true 12,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (7,8,9) false 55,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,8) false 53,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 54,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (5,2,3,7,1) true true (.original (.scalar 71)),[((-127851605299/250000000000),[0,1]),((127851605299/250000000000),[0,4]),((-127898394701/250000000000),[1,5]),((1023/1000),[1,9]),((-1023/1000),[4,9]),((1023/1000),[5,8])]⟩,
   ⟨.pentagon (3,7,1,5,2) true false (.original (.scalar 73)),[((-219983/500000),[1,2]),((-291517/500000),[1,5]),((1023/1000),[1,9]),((219983/500000),[2,4]),((-1023/1000),[4,9]),((-219983/500000),[5]),((1023/1000),[5,8])]⟩,
   ⟨.pentagon (5,2,3,9,1) true true (.original (.scalar 72)),[((-107896863497/200000000000),[0,1]),((107896863497/200000000000),[0,4]),((-96703136503/200000000000),[1,5]),((1023/1000),[1,13]),((-1023/1000),[4,13]),((1023/1000),[5,12])]⟩,
   ⟨.pentagon (6,7,1,0,2) true false (.original (.scalar 125)),[((-656181/1000000),[1,7]),((1023/1000),[1,9])]⟩,
   ⟨.pentagon (6,7,1,0,2) true true (.original (.scalar 60)),[((-46067790901/100000000000),[1,7]),((46067790901/100000000000),[1,9]),((56232209099/100000000000),[6,9]),((-56232209099/100000000000),[7,8])]⟩,
   ⟨.pentagon (6,7,1,0,5) true true (.original (.scalar 64)),[((-133931871661/200000000000),[4,7]),((133931871661/200000000000),[4,9]),((133931871661/200000000000),[5,6]),((-133931871661/200000000000),[5,8]),((70668128339/200000000000),[6,9]),((-70668128339/200000000000),[7,8])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.spread (0,2,4,1) 5 7 2 1 false (1457/250),[((-135501/250000),[]),(1,[0,3]),(1,[0,4]),((-1),[0,8]),(1,[1]),(1,[1,5]),((-1),[1,9])]⟩,
   ⟨.quadSupport (7,1,2,3) true (.original (.scalar 68)) [6] (.opposite [6] [6] 12),[((279/250),[0]),((-399231/1000000),[0,1]),((-716769/1000000),[0,8]),((279/250),[1,2]),((-716769/1000000),[1,9])]⟩,
   ⟨.quadSupport (7,1,5,3) false (.original (.scalar 71)) [6] (.opposite [6] [6] 12),[((151101605299/250000000000),[0]),((-151101605299/250000000000),[0,8]),((279/250),[2,4]),((-127898394701/250000000000),[2,8]),((-279/250),[4,9]),((-279/250),[5]),((279/250),[5,8]),((127898394701/250000000000),[9])]⟩,
   ⟨.quadSupport (7,1,5,3) true (.original (.scalar 68)) [6] (.opposite [6] [6] 12),[((279/250),[0]),((-399231/1000000),[0,4]),((-716769/1000000),[0,8]),((279/250),[2,4]),((-716769/1000000),[4,9]),((-279/250),[5]),((716769/1000000),[5,8])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,5,3,7) [6] true (.opposite [] [6] (149/20)),(1,5,7),(1,3,5),(1,3,7),true,false,true,(13857/20000),131,87⟩,[((-53824744401/500000000000),[]),((-68339/125000),[0]),((-189917/1000000),[0,4]),((736629/1000000),[0,8]),((73069/500000),[2,4]),((-13857/20000),[2,8]),((43779/1000000),[4,9]),((-73069/500000),[5]),((-43779/1000000),[5,8]),((13857/20000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),92,4⟩,[((-148252664261/1000000000000),[]),((-441341/1000000),[0,6]),((1023/1000),[0,8]),((254879/1000000),[6,9]),((-254879/1000000),[7,8])]⟩]

def polynomialsRootppmpppmpmm : List Polynomial := factorsRootppmpppmpmm.map PhysicalFactor.polynomial

theorem factorsRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : ∀ p ∈ polynomialsRootppmpppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmpmm_sound S hp) (signsRootppmpppmpmm_sound S hp) (recordsRootppmpppmpmm_sound S hp)
  decide +kernel

def midRootppmpppmpmm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((209853/1000000),(617011/1000000)),((105749/1000000),(27653/62500)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((16261/62500),(332807/500000)),((66089/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppmpmm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(434951/1000000)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((130527/500000),(332807/500000)),((57697/100000),(86261/100000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmpppmpmm : List Cut := [
   ⟨27,4,true,(225913/1000000)⟩,
   ⟨43,2,true,(461749/1000000)⟩,
   ⟨50,9,true,(535531/1000000)⟩,
   ⟨45,11,false,(149603/250000)⟩,
   ⟨51,8,true,(130527/500000)⟩,
   ⟨0,5,false,(434951/1000000)⟩,
   ⟨1,9,true,(280341/500000)⟩,
   ⟨19,9,true,(57697/100000)⟩]

theorem midRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : midRootppmpppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : boxRootppmpppmpmm.Holds x := by
  have hb := midRootppmpppmpmm_sound S hp
  have hf := factorsRootppmpppmpmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(434951/1000000)),((77887/200000),(171459/200000)),((317247/1000000),(63941/100000)),((130527/500000),(332807/500000)),((57697/100000),(86261/100000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmpmm.drop 0).take 8) (by decide +kernel)
  exact b0

def combinationRootppmpppmpmm : Combination := ⟨[.coordinate 5 true,.coordinate 10 false,.coordinate 11 false,.physical 34,.coordinate 0 true,.coordinate 9 true,.coordinate 8 false,.coordinate 13 false,.coordinate 1 true,.coordinate 12 true,.coordinate 0 false,.coordinate 3 false,.coordinate 2 true,.coordinate 1 false,.coordinate 4 true,.coordinate 4 false,.coordinate 7 true,.coordinate 6 false,.coordinate 8 true,.coordinate 9 false,.physical 35,.coordinate 2 false,.coordinate 7 false,.coordinate 3 true,.coordinate 6 true,.physical 36,.coordinate 11 true,.coordinate 13 true,.coordinate 5 false,.coordinate 12 false,.physical 29,.physical 5,.physical 17,.physical 10,.physical 21,.physical 2,.physical 22,.physical 25,.physical 7,.physical 18,.physical 26,.physical 13,.physical 24,.physical 6,.physical 11,.physical 14,.physical 3,.physical 23,.physical 20,.coordinate 10 true,.physical 12,.physical 19,.physical 30,.physical 28,.physical 31,.physical 9,.physical 32,.physical 27,.physical 8,.physical 16,.physical 33,.physical 15,.physical 46,.physical 47,.physical 44,.physical 48,.physical 49,.physical 45,.physical 4,.physical 40,.physical 41,.physical 42,.physical 37,.physical 38,.physical 39],
   [(28,[0,1]),
    (244,[2,3]),
    (641,[1,4,5]),
    (28,[1,4,6]),
    (377,[1,4,7]),
    (102,[2,8,9]),
    (67,[8,10,11]),
    (4,[3,7,8]),
    (23,[12,12,13]),
    (14,[1,12,14]),
    (16,[7,12,14]),
    (1,[0,12,15]),
    (5,[12,16,17]),
    (284,[1,12,18]),
    (2,[9,12,19]),
    (39,[2,9,12]),
    (10,[9,12,20]),
    (4,[1,10,12]),
    (12,[12,13,15]),
    (169,[1,12,13]),
    (18,[1,12,21]),
    (4,[1,11,12]),
    (5,[12,15,20]),
    (6,[1,12,22]),
    (41,[3,12,22]),
    (468,[1,12,19]),
    (106,[1,7,12]),
    (252,[7,18,23]),
    (181,[7,9,23]),
    (89,[10,11,23]),
    (228,[7,13,23]),
    (36,[1,7,23]),
    (11,[7,7,23]),
    (17,[7,14,24]),
    (19,[9,14,19]),
    (5,[2,9,14]),
    (4,[7,13,14]),
    (9,[14,20,25]),
    (1,[0,0,17]),
    (14,[0,3,24]),
    (4,[0,18,20]),
    (5,[0,13,26]),
    (3,[0,9,22]),
    (47,[0,9,19]),
    (3,[0,3,9]),
    (50,[0,1,27]),
    (25,[0,13,13]),
    (71,[0,11,13]),
    (22,[0,13,17]),
    (107,[0,13,20]),
    (1,[0,1,21]),
    (6,[0,11,19]),
    (3,[0,7,17]),
    (222,[0,17,20]),
    (24,[0,3,22]),
    (47,[0,6,7]),
    (15,[0,3,19]),
    (17,[7,24,24]),
    (5,[7,18,24]),
    (31,[7,10,24]),
    (50,[7,22,24]),
    (17,[3,22,24]),
    (39,[7,19,24]),
    (39,[7,16,18]),
    (454,[1,5,16]),
    (50,[9,16,22]),
    (61,[2,9,16]),
    (488,[13,16,19]),
    (94,[3,16,21]),
    (28,[11,16,19]),
    (420,[1,7,16]),
    (198,[3,16,25]),
    (14,[18,19,26]),
    (197,[9,10,18]),
    (222,[9,18,19]),
    (270,[7,9,18]),
    (68,[1,10,18]),
    (222,[11,18,19]),
    (19,[7,15,18]),
    (19,[3,18,28]),
    (222,[6,7,18]),
    (130,[7,18,19]),
    (365,[7,7,18]),
    (130,[5,9,19]),
    (34,[1,5,9]),
    (110,[2,5,9]),
    (365,[5,7,9]),
    (39,[3,5,9]),
    (348,[3,5,27]),
    (24,[3,5,28]),
    (14,[1,5,19]),
    (300,[3,5,19]),
    (239,[1,5,7]),
    (237,[1,5,20]),
    (3,[9,15,26]),
    (463,[9,22,26]),
    (129,[9,19,26]),
    (13,[9,20,26]),
    (160,[13,19,26]),
    (405,[11,19,26]),
    (237,[9,9,10]),
    (213,[2,9,9]),
    (34,[9,10,10]),
    (502,[9,10,11]),
    (13,[9,10,15]),
    (91,[9,10,19]),
    (25,[2,9,10]),
    (438,[7,9,10]),
    (43,[3,9,10]),
    (32,[9,13,22]),
    (7,[9,11,22]),
    (125,[1,7,9]),
    (627,[2,7,9]),
    (627,[1,27,27]),
    (180,[1,10,27]),
    (115,[1,13,27]),
    (144,[1,11,27]),
    (599,[7,11,27]),
    (8,[1,15,27]),
    (2,[3,27,28]),
    (103,[1,22,27]),
    (34,[1,6,27]),
    (88,[1,27,29]),
    (66,[2,3,27]),
    (9,[10,10,15]),
    (93,[1,10,13]),
    (10,[3,10,21]),
    (5,[10,11,17]),
    (213,[1,10,11]),
    (9,[10,17,19]),
    (1000,[6,7,10]),
    (9,[13,17,19]),
    (311,[1,13,22]),
    (568,[7,13,22]),
    (396,[6,7,13]),
    (271,[13,19,25]),
    (4,[13,19,20]),
    (4,[3,13,25]),
    (128,[3,21,28]),
    (5,[11,17,19]),
    (2,[7,11,22]),
    (286,[7,11,19]),
    (261,[11,19,25]),
    (70,[3,11,19]),
    (444,[11,19,20]),
    (30,[2,3,11]),
    (116,[7,11,25]),
    (24,[15,19,20]),
    (3,[3,17,28]),
    (24,[3,22,22]),
    (28,[2,3,6]),
    (44,[3,6,25]),
    (325,[3,19,29]),
    (286,[3,7,19]),
    (10,[3,25,29]),
    (5,[24,30]),
    (685,[5,30]),
    (34,[10,30]),
    (65,[22,30]),
    (34,[2,30]),
    (91,[7,30]),
    (256,[4,31]),
    (64,[24,31]),
    (35,[16,31]),
    (44,[18,31]),
    (92,[28,31]),
    (468,[19,31]),
    (23,[25,31]),
    (88,[1,32]),
    (20,[33]),
    (219,[18,33]),
    (191,[29,33]),
    (66,[7,33]),
    (30,[3,34]),
    (4,[1,35]),
    (8,[6,36]),
    (119,[37]),
    (243,[12,37]),
    (56,[18,37]),
    (110,[5,37]),
    (28,[26,37]),
    (2,[27,37]),
    (25,[13,37]),
    (81,[11,37]),
    (265,[17,37]),
    (175,[22,37]),
    (6,[1,37]),
    (94,[29,37]),
    (107,[20,37]),
    (72,[12,38]),
    (43,[18,38]),
    (38,[17,38]),
    (269,[12,39]),
    (24,[5,39]),
    (222,[22,39]),
    (61,[26,40]),
    (4,[12,41]),
    (13,[14,41]),
    (19,[0,41]),
    (10,[9,41]),
    (283,[10,41]),
    (26,[22,41]),
    (1,[3,42]),
    (69,[0,43]),
    (594,[16,43]),
    (66,[27,43]),
    (11,[21,43]),
    (27,[17,43]),
    (382,[19,43]),
    (38,[25,43]),
    (36,[9,44]),
    (561,[7,45]),
    (228,[20,45]),
    (8,[1,46]),
    (250,[47]),
    (53,[8,47]),
    (332,[23,47]),
    (34,[16,47]),
    (198,[9,47]),
    (10,[21,47]),
    (9,[15,47]),
    (5,[17,47]),
    (222,[6,47]),
    (416,[19,47]),
    (561,[2,47]),
    (298,[7,47]),
    (359,[48]),
    (10,[12,48]),
    (9,[14,48]),
    (4,[0,48]),
    (5,[24,48]),
    (222,[18,48]),
    (416,[5,48]),
    (183,[48,49]),
    (104,[13,48]),
    (52,[11,48]),
    (42,[22,48]),
    (318,[2,48]),
    (887,[29,48]),
    (344,[7,48]),
    (249,[50]),
    (219,[4,50]),
    (61,[14,50]),
    (1,[0,50]),
    (74,[24,50]),
    (20,[16,50]),
    (64,[49,50]),
    (72,[26,50]),
    (31,[27,50]),
    (10,[29,50]),
    (64,[20,50]),
    (2,[7,51]),
    (61,[14,52]),
    (57,[24,52]),
    (45,[16,52]),
    (9,[18,52]),
    (41,[5,52]),
    (72,[26,52]),
    (33,[27,52]),
    (2,[13,52]),
    (27,[25,52]),
    (38,[20,52]),
    (56,[8,53]),
    (66,[12,53]),
    (18,[23,53]),
    (116,[5,53]),
    (17,[27,53]),
    (892,[10,53]),
    (112,[22,53]),
    (722,[2,53]),
    (557,[4,54]),
    (115,[8,54]),
    (39,[12,54]),
    (191,[23,54]),
    (8,[14,54]),
    (27,[18,54]),
    (202,[5,54]),
    (72,[9,54]),
    (50,[28,54]),
    (627,[7,54]),
    (182,[55]),
    (260,[4,55]),
    (246,[12,55]),
    (9,[23,55]),
    (17,[24,55]),
    (82,[5,55]),
    (110,[49,55]),
    (568,[27,55]),
    (34,[15,55]),
    (22,[28,55]),
    (24,[22,55]),
    (690,[2,55]),
    (32,[29,55]),
    (467,[56]),
    (283,[4,56]),
    (10,[12,56]),
    (26,[16,56]),
    (166,[5,56]),
    (523,[27,56]),
    (51,[15,56]),
    (19,[28,56]),
    (27,[6,56]),
    (10,[29,56]),
    (34,[8,57]),
    (61,[15,57]),
    (15,[7,57]),
    (121,[12,58]),
    (205,[12,59]),
    (3,[0,60]),
    (50,[16,60]),
    (84,[5,60]),
    (523,[26,60]),
    (17,[15,60]),
    (17,[17,60]),
    (27,[6,60]),
    (31,[25,60]),
    (9,[8,61]),
    (128,[12,61]),
    (17,[24,61]),
    (7,[9,61]),
    (4,[10,61]),
    (24,[22,61]),
    (9,[6,61]),
    (41,[19,61]),
    (2,[7,61]),
    (7,[3,62]),
    (72,[1,63]),
    (39,[9,64]),
    (4,[15,64]),
    (263,[6,64]),
    (50,[7,64]),
    (41,[1,65]),
    (16,[1,66]),
    (141,[9,67]),
    (6,[8,68]),
    (236,[22,68]),
    (318,[2,68]),
    (219,[1,69]),
    (124,[1,70]),
    (40,[1,71]),
    (12,[1,72]),
    (9,[3,73]),
    (4,[3,74])]⟩

theorem terminalRootppmpppmpmm_checked : combinationRootppmpppmpmm.check polynomialsRootppmpppmpmm boxRootppmpppmpmm = true := by decide +kernel

theorem caseRootppmpppmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppmpmm) : False :=
  Combination.false_of_check (boxRootppmpppmpmm_sound S hp) (factorsRootppmpppmpmm_sound S hp) terminalRootppmpppmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
