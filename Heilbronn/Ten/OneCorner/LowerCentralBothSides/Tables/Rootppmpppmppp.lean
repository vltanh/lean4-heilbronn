module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmpp

/-! Exact signed and affine deductions for rootppmpppmppp. -/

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

def pathRootppmpppmppp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) true,Bracket.fact (0,3,5) true]

def inputRootppmpppmppp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((47439/250000),(617011/1000000)),((105749/1000000),(534159/1000000)),((404809/1000000),(171459/200000)),((4079/12500),(357849/500000)),((46303/200000),(31977/50000)),((65163/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

theorem inputRootppmpppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppp) : inputRootppmpppmppp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp))) (boxRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmppp : List SignStep := [
   .box (0,3,7) true (2066853543/50000000000),
   .box (0,5,9) true (-6197288409/1000000000000),
   .box (0,6,8) false (30211007/2500000000),
   .box (0,6,9) true (-16765595787/125000000000),
   .box (0,7,8) false (-11810224869/62500000000),
   .box (0,7,9) true (2630068777/50000000000),
   .box (1,4,5) false (-21072091723/250000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-8141217369/250000000000),
   .box (4,5,8) true (4411266387/200000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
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
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,0,1,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,9) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppmppp : List SFact := conclusions (initial ++ pathRootppmpppmppp) traceRootppmpppmppp

theorem signsRootppmpppmppp_checked :
    replaySigns inputRootppmpppmppp (initial ++ pathRootppmpppmppp) traceRootppmpppmppp = some tableRootppmpppmppp := by decide +kernel

theorem signsRootppmpppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppp) : AllHold (SFact.Holds V) tableRootppmpppmppp :=
  S.stage_signs hp (inputRootppmpppmppp_sound S hp) signsRootppmpppmppp_checked

def seedsRootppmpppmppp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.ancestor ⟨16,true,(260867/1000000)⟩ 2,(260867/1000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 3,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(4293903/25000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(286979/1000000)⟩ 4,(286979/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [5,6],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [5],(279/1000)),
   (.cost (0,3,7) true [5,6],(347/500)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 5,(156869/1000000)),
   (.cost (0,3,9) true [5,6],(347/500)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨46,true,(113067/1000000)⟩ 6,(113067/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨67,true,(14701/100000)⟩ 7,(14701/100000)),
   (.ancestor ⟨79,true,(61817/500000)⟩ 8,(61817/500000)),
   (.floor (0,8,9) true,(128505265531/250000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(150461/1000000)⟩ 9,(150461/1000000)),
   (.ancestor ⟨127,true,(72457/500000)⟩ 10,(72457/500000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 11,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.ancestor ⟨169,true,(101707/1000000)⟩ 12,(101707/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨256,true,(100979/1000000)⟩ 13,(100979/1000000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 14,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(3103/31250)⟩ 15,(3103/31250)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 16,(18341/125000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨568,true,(105407/1000000)⟩ 17,(105407/1000000)),
   (.ancestor ⟨569,true,(28613/200000)⟩ 18,(28613/200000)),
   (.ancestor ⟨579,true,(48341/500000)⟩ 19,(48341/500000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 20,(12089/15625)),
   (.cap (0,1,7) false .box,(351651069/625000000)),
   (.cap (0,2,6) true .box,(314706366711/500000000000)),
   (.cap (0,3,4) true .box,(20706097/25000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 21,(147517/200000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨68,false,(134531/200000)⟩ 22,(134531/200000)),
   (.ancestor ⟨78,false,(414129/500000)⟩ 23,(414129/500000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 24,(291517/500000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 25,(423169/1000000)),
   (.cap (3,7,8) true .box,(11896301497/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmpppmppp : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨16,true,(260867/1000000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨26,true,(286979/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨46,true,(113067/1000000)⟩,
   ⟨67,true,(14701/100000)⟩,
   ⟨79,true,(61817/500000)⟩,
   ⟨126,true,(150461/1000000)⟩,
   ⟨127,true,(72457/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨169,true,(101707/1000000)⟩,
   ⟨256,true,(100979/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(3103/31250)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨568,true,(105407/1000000)⟩,
   ⟨569,true,(28613/200000)⟩,
   ⟨579,true,(48341/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨68,false,(134531/200000)⟩,
   ⟨78,false,(414129/500000)⟩,
   ⟨237,false,(291517/500000)⟩,
   ⟨347,false,(423169/1000000)⟩]

theorem seedsRootppmpppmppp_checked :
    (seedsRootppmpppmppp.all (fun (b,v) => b.check inputRootppmpppmppp tableRootppmpppmppp ancestorsRootppmpppmppp v)) = true := by decide +kernel

private theorem ancestorRootppmpppmpppValue0 :
    recordAt recordsRootppmpppmpp 0 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue1 :
    recordAt recordsRootppmpppmpp 2 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue2 :
    recordAt recordsRootppmpppmpp 81 = (⟨16,true,(260867/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue3 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue4 :
    recordAt recordsRootppmpppmpp 87 = (⟨26,true,(286979/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue5 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue6 :
    recordAt recordsRootppmpppmpp 12 = (⟨46,true,(113067/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue7 :
    recordAt recordsRootppmpppmpp 100 = (⟨67,true,(14701/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue8 :
    recordAt recordsRootppmpppmpp 14 = (⟨79,true,(61817/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue9 :
    recordAt recordsRootppmpppmpp 82 = (⟨126,true,(150461/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue10 :
    recordAt recordsRootppmpppmpp 19 = (⟨127,true,(72457/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue11 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue12 :
    recordAt recordsRootppmpppmpp 84 = (⟨169,true,(101707/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue13 :
    recordAt recordsRootppmpppmpp 86 = (⟨256,true,(100979/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue14 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue15 :
    recordAt recordsRootppmpppmpp 80 = (⟨268,true,(3103/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue16 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue17 :
    recordAt recordsRootppmpppmpp 110 = (⟨568,true,(105407/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue18 :
    recordAt recordsRootppmpppmpp 120 = (⟨569,true,(28613/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue19 :
    recordAt recordsRootppmpppmpp 52 = (⟨579,true,(48341/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue20 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue21 :
    recordAt recordsRootppmpppmpp 61 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue22 :
    recordAt recordsRootppmpppmpp 79 = (⟨68,false,(134531/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue23 :
    recordAt recordsRootppmpppmpp 64 = (⟨78,false,(414129/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue24 :
    recordAt recordsRootppmpppmpp 69 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmpppValue25 :
    recordAt recordsRootppmpppmpp 70 = (⟨347,false,(423169/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppp) : RecordsHold A ancestorsRootppmpppmppp := by
  intro i hi
  have h : i < 26 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue0 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 0)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue1 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 2)
  · change (⟨16,true,(260867/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue2 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 81)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 135)
  · change (⟨26,true,(286979/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue4 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 87)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 124)
  · change (⟨46,true,(113067/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue6 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 12)
  · change (⟨67,true,(14701/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue7 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 100)
  · change (⟨79,true,(61817/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue8 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 14)
  · change (⟨126,true,(150461/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue9 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 82)
  · change (⟨127,true,(72457/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue10 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 19)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 131)
  · change (⟨169,true,(101707/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue12 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 84)
  · change (⟨256,true,(100979/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue13 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 86)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(3103/31250)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue15 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 80)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 127)
  · change (⟨568,true,(105407/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue17 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 110)
  · change (⟨569,true,(28613/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue18 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 120)
  · change (⟨579,true,(48341/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue19 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 52)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue20 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue21 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 61)
  · change (⟨68,false,(134531/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue22 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 79)
  · change (⟨78,false,(414129/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue23 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 64)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue24 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 69)
  · change (⟨347,false,(423169/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmpppValue25 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppp) (by decide +kernel) hp)) 70)

def stepsRootppmpppmppp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [58,30,12],⟨16,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [62,11,16],⟨345,false,(160561/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [63,11,20],⟨357,false,(110317/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [63,47,22],⟨36,false,(19903/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [63,47,12],⟨67,false,(73117/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [21,19,52],⟨68,true,(291407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [11,3,1,19,75],⟨15,true,(17847/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,19,11,17,75],⟨45,true,(75423/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [62,76,12,18,13],⟨46,false,(79783/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,7,8,9⟩)) [13,24,14,23,64],⟨78,true,(391521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,9⟩)) [27,5,37,0,72],⟨129,true,(98407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,9⟩)) [31,5,38,1,60],⟨139,true,(32521/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [29,12,30,10,58],⟨346,true,(161843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,7⟩)) [31,12,30,13,58],⟨367,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,6,9⟩)) [83,12,30,15,58],⟨369,true,(14327/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,7,8⟩)) [39,13,48,6,68],⟨38,true,(19289/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [84,79,49,10,73],⟨46,true,(138507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [30,88,32,12,72],⟨346,true,(178671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,7⟩)) [43,12,85,8,76],⟨236,true,(75857/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [89,19,49,12,80],⟨356,true,(106697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,7,8⟩)) [85,77,12,55,76],⟨368,true,(478/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [31,18,33,13,60],⟨347,true,(32521/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [31,18,33,13,69],⟨17,true,(172959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,6,8⟩)) [36,81,94,55,76],⟨178,true,(35899/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [85,81,13,55,76],⟨378,true,(286697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,6,8⟩)) [85,81,13,55,70],⟨67,true,(176209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [43,1,36,6,28,12,63],⟨126,true,(20497/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [45,1,38,6,82,13,64],⟨127,true,(154901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 7 8)) [36,87,55,1,95,12,63],⟨168,true,(83071/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 2 5 7 9)) [54,6,45,11,42,13,64],⟨257,true,(115489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 0 7 8 9)) [81,34,56,2,24,33,67],⟨79,true,(34717/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 7 8)) [13,41,96,7,87,101,66],⟨235,true,(34253/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 0 4 5 6)) [79,85,49,13,19,93,74],⟨46,true,(167073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 6 8)) [100,18,77,33,4,50,72],⟨478,true,(39451/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [33,18,94],⟨14,true,(358959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [91,11,19],⟨36,true,(292697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [85,63,97],⟨36,false,(11463/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [51,18,102],⟨49,true,(81217/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [90,98,30],⟨123,true,(40869/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,9))) [91,86,53],⟨359,true,(182189/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [85,92,55],⟨378,true,(21801/62500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [110],⟨134,false,(59131/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [57,26,7,78,77,100,44],⟨568,true,(130423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [58,30,107,3,58],⟨16,false,(494063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,7,false⟩) [58,30,107,3,13,31],⟨367,true,(6519/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,9,false⟩) [58,30,107,3,15,83],⟨369,true,(58321/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [61,40,19,7,106,25,32],⟨145,true,(39853/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,0,9,true⟩) [62,89,104,107,15,109],⟨69,true,(637/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,3,4,true⟩) [62,89,104,107,62],⟨346,false,(184237/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,2,false⟩) [108,91,19,11,6,8],⟨25,true,(93043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [108,91,19,11,10,104],⟨45,true,(21831/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,7,true⟩) [108,91,19,11,13,97],⟨57,true,(176501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,8,false⟩) [108,91,19,11,87,77],⟨58,true,(24557/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,9,true⟩) [108,91,19,11,15,119],⟨59,true,(192441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,9,true⟩) [108,91,19,11,5,83,37],⟨159,true,(102287/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,3,4,true⟩) [108,91,19,11,62,120],⟨345,false,(567001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,4,false⟩) [63,116,97,107,62,18],⟨46,false,(345541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,3,8,true⟩) [63,116,97,107,87,112],⟨368,true,(82849/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,2,8,false⟩) [64,111,125,11,9,39,46],⟨258,true,(98201/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),6,1,4,false⟩) [64,117,119,107,59,113,34],⟨146,false,(461259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,4,7,false⟩) [65,114,124,19,18,50,105],⟨457,true,(101959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [113,93,33,31,58,62],⟨37,false,(733291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [131,50,36,33,59,115],⟨17,false,(280661/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,4,true⟩) [127,49,91,89,10,122],⟨46,true,(5277/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [127,49,91,89,13,18,123],⟨67,true,(217889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [70,55,129,116,103,101,130],⟨256,true,(21817/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [71,56,51,105,118,35,126],⟨157,true,(133497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [137,121,19],⟨26,true,(36891/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [62,11,122],⟨345,false,(140149/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [133,11,123],⟨357,false,(46379/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [133,116,136],⟨36,false,(205549/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [133,116,107],⟨67,false,(33629/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [132,33,138],⟨145,true,(41057/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,19,11,135,142],⟨45,true,(122/625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [13,19,11,136,142],⟨57,true,(20629/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [89,145,49,10,140],⟨46,true,(2771/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [30,147,32,107,115],⟨346,true,(198669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,7⟩)) [43,107,116,139,143],⟨236,true,(172481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [148,19,49,107,128],⟨356,true,(132247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,4⟩)) [31,18,33,13,134],⟨347,true,(13039/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [43,1,36,6,99,107,133],⟨126,true,(171629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 0 4 5 6)) [145,116,49,13,19,151,141],⟨46,true,(209207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 1 3 6)) [1,49,30,145,107,144,140],⟨16,true,(159503/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [150,11,19],⟨36,true,(318247/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,6))) [149,152,30],⟨123,true,(43711/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [156],⟨134,false,(56289/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,0,1,false⟩) [58,30,155,154,58],⟨16,false,(468513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),6,3,7,false⟩) [58,30,155,154,13,31],⟨367,true,(21401/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,3,4,true⟩) [62,148,153,155,62],⟨346,false,(30079/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,6,false⟩) [142,150,19,11,158,30],⟨156,false,(235497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,3,4,true⟩) [142,150,19,11,62,160],⟨345,false,(260777/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),6,0,4,false⟩) [133,159,136,155,62,18],⟨46,false,(61513/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [157,151,33,31,58,62],⟨37,false,(90737/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [162,49,150,148,13,18,146],⟨67,true,(6083/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,3,4,true⟩) [162,49,150,148,162],⟨346,false,(296307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [148,155,153],⟨34,true,(726123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 6)) [164,159,165],⟨36,false,(375571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [167,19,11,153,168],⟨45,true,(231609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [148,169,49,167,162],⟨46,true,(217701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [30,170,32,155,158],⟨346,true,(23273/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,3,4⟩)) [30,170,32,155,166],⟨16,true,(183993/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,4,5⟩)) [49,172,32,19,161],⟨46,true,(511/2000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,3,4,5⟩)) [171,19,49,155,163],⟨356,true,(166601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,4,5⟩)) [174,32,49,30,161],⟨346,true,(234103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [175,62,173],⟨36,false,(338641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [174,176,19],⟨35,false,(247/3125)⟩⟩]

def recordsRootppmpppmppp : Array Endpoint := recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 106

theorem recordsRootppmpppmppp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppp) : RecordsHold A recordsRootppmpppmppp := by
  have hsigns := signsRootppmpppmppp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmppp_sound S hp) (ancestorsRootppmpppmppp_sound S hp) seedsRootppmpppmppp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmppp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmppp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppmppp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpppmppp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmpppmppp stepsRootppmpppmppp 106) :=
    S.run_area hsigns h3 (ss := (stepsRootppmpppmppp.drop 96).take 10) (by decide +kernel)
  exact h4

def endRootppmpppmppp : ScalarEnd := .interval 11 177

theorem terminalRootppmpppmppp_checked : endRootppmpppmppp.check tableRootppmpppmppp recordsRootppmpppmppp = true := by decide +kernel

theorem caseRootppmpppmppp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppmppp) : False :=
  S.scalar_end (signsRootppmpppmppp_sound S hp) (recordsRootppmpppmppp_sound S hp) terminalRootppmpppmppp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
