module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmp

/-! Exact signed and affine deductions for rootppmpppmpp. -/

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

def pathRootppmpppmpp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) true]

def inputRootppmpppmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : inputRootppmpppmpp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp))) (boxRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmpp : List SignStep := [
   .box (0,3,7) true (34173953513/500000000000),
   .box (0,7,8) false (1247546603/31250000000),
   .box (1,4,5) false (-23553073161/500000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-5199945913/500000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,7),[],8,Bracket.fact (0,6,8) false⟩,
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
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,5⟩ (Bracket.fact (7,4,5) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,9) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,0,4) false),
   .plucker ⟨6,0,1,4,5⟩ (Bracket.fact (6,0,4) false)]

def tableRootppmpppmpp : List SFact := conclusions (initial ++ pathRootppmpppmpp) traceRootppmpppmpp

theorem signsRootppmpppmpp_checked :
    replaySigns inputRootppmpppmpp (initial ++ pathRootppmpppmpp) traceRootppmpppmpp = some tableRootppmpppmpp := by decide +kernel

theorem signsRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : AllHold (SFact.Holds V) tableRootppmpppmpp :=
  S.stage_signs hp (inputRootppmpppmpp_sound S hp) signsRootppmpppmpp_checked

def seedsRootppmpppmpp : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨17,true,(41927/250000)⟩ 2,(41927/250000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 3,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(4293903/25000000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 4,(156869/1000000)),
   (.ancestor ⟨46,true,(113067/1000000)⟩ 5,(113067/1000000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.ancestor ⟨79,true,(61817/500000)⟩ 6,(61817/500000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 7,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(72457/500000)⟩ 8,(72457/500000)),
   (.ancestor ⟨128,true,(9717/100000)⟩ 9,(9717/100000)),
   (.ancestor ⟨129,true,(19603/200000)⟩ 10,(19603/200000)),
   (.ancestor ⟨135,true,(20051/62500)⟩ 11,(20051/62500)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 12,(60101/500000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨157,true,(63669/500000)⟩ 13,(63669/500000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 14,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 15,(121583/1000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 16,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 17,(123477/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(49647/500000)⟩ 18,(49647/500000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 19,(18341/125000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨359,true,(161533/500000)⟩ 20,(161533/500000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨569,true,(68533/500000)⟩ 21,(68533/500000)),
   (.ancestor ⟨579,true,(48341/500000)⟩ 22,(48341/500000)),
   (.ancestor ⟨589,true,(161447/1000000)⟩ 23,(161447/1000000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 24,(12089/15625)),
   (.ancestor ⟨26,false,(647877/1000000)⟩ 25,(647877/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 26,(147517/200000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.ancestor ⟨78,false,(414129/500000)⟩ 27,(414129/500000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 28,(721/1000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨137,false,(399231/1000000)⟩ 29,(399231/1000000)),
   (.cap (1,4,6) false .box,(3736109897/6250000000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 30,(291517/500000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 31,(423169/1000000)),
   (.cap (3,5,9) false .box,(396767505357/500000000000)),
   (.ancestor ⟨378,false,(59579/100000)⟩ 32,(59579/100000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppmpppmpp : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨17,true,(41927/250000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨46,true,(113067/1000000)⟩,
   ⟨79,true,(61817/500000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨127,true,(72457/500000)⟩,
   ⟨128,true,(9717/100000)⟩,
   ⟨129,true,(19603/200000)⟩,
   ⟨135,true,(20051/62500)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(63669/500000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨268,true,(49647/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨359,true,(161533/500000)⟩,
   ⟨569,true,(68533/500000)⟩,
   ⟨579,true,(48341/500000)⟩,
   ⟨589,true,(161447/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨26,false,(647877/1000000)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨78,false,(414129/500000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨137,false,(399231/1000000)⟩,
   ⟨237,false,(291517/500000)⟩,
   ⟨347,false,(423169/1000000)⟩,
   ⟨378,false,(59579/100000)⟩]

theorem seedsRootppmpppmpp_checked :
    (seedsRootppmpppmpp.all (fun (b,v) => b.check inputRootppmpppmpp tableRootppmpppmpp ancestorsRootppmpppmpp v)) = true := by decide +kernel

private theorem ancestorRootppmpppmppValue0 :
    recordAt recordsRootppmpppmp 192 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue1 :
    recordAt recordsRootppmpppmp 189 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue2 :
    recordAt recordsRootppmpppmp 186 = (⟨17,true,(41927/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue3 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue4 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue5 :
    recordAt recordsRootppmpppmp 103 = (⟨46,true,(113067/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue6 :
    recordAt recordsRootppmpppmp 197 = (⟨79,true,(61817/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue7 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue8 :
    recordAt recordsRootppmpppmp 187 = (⟨127,true,(72457/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue9 :
    recordAt recordsRootppmpppmp 181 = (⟨128,true,(9717/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue10 :
    recordAt recordsRootppmpppmp 196 = (⟨129,true,(19603/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue11 :
    recordAt recordsRootppmpppmp 195 = (⟨135,true,(20051/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue12 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue13 :
    recordAt recordsRootppmpppmp 188 = (⟨157,true,(63669/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue14 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue15 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue16 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue17 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue18 :
    recordAt recordsRootppmpppmp 95 = (⟨268,true,(49647/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue19 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue20 :
    recordAt recordsRootppmpppmp 191 = (⟨359,true,(161533/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue21 :
    recordAt recordsRootppmpppmp 185 = (⟨569,true,(68533/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue22 :
    recordAt recordsRootppmpppmp 169 = (⟨579,true,(48341/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue23 :
    recordAt recordsRootppmpppmp 79 = (⟨589,true,(161447/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue24 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue25 :
    recordAt recordsRootppmpppmp 91 = (⟨26,false,(647877/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue26 :
    recordAt recordsRootppmpppmp 87 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue27 :
    recordAt recordsRootppmpppmp 80 = (⟨78,false,(414129/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue28 :
    recordAt recordsRootppmpppmp 65 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue29 :
    recordAt recordsRootppmpppmp 81 = (⟨137,false,(399231/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue30 :
    recordAt recordsRootppmpppmp 88 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue31 :
    recordAt recordsRootppmpppmp 73 = (⟨347,false,(423169/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppValue32 :
    recordAt recordsRootppmpppmp 99 = (⟨378,false,(59579/100000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : RecordsHold A ancestorsRootppmpppmpp := by
  intro i hi
  have h : i < 33 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue0 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 192)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue1 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 189)
  · change (⟨17,true,(41927/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue2 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 186)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 135)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 124)
  · change (⟨46,true,(113067/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue5 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 103)
  · change (⟨79,true,(61817/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue6 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 197)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 121)
  · change (⟨127,true,(72457/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue8 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 187)
  · change (⟨128,true,(9717/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue9 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 181)
  · change (⟨129,true,(19603/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue10 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 196)
  · change (⟨135,true,(20051/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue11 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 195)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(63669/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue13 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 188)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue14 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 131)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 134)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 130)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 132)
  · change (⟨268,true,(49647/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue18 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 95)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue19 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 127)
  · change (⟨359,true,(161533/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue20 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 191)
  · change (⟨569,true,(68533/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue21 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 185)
  · change (⟨579,true,(48341/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue22 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 169)
  · change (⟨589,true,(161447/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue23 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 79)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue24 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 120)
  · change (⟨26,false,(647877/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue25 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 91)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue26 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 87)
  · change (⟨78,false,(414129/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue27 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 80)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue28 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 65)
  · change (⟨137,false,(399231/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue29 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 81)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue30 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 88)
  · change (⟨347,false,(423169/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue31 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 73)
  · change (⟨378,false,(59579/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppValue32 ▸ (S.area_record (recordsRootppmpppmp_sound S (scope_sound (earlier := pathRootppmpppmp) (later := pathRootppmpppmpp) (by decide +kernel) hp)) 99)

def stepsRootppmpppmpp : List AreaStep := [
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [11,31,47,4,15,24,63],⟨178,true,(105333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 7 8)) [30,35,54,16,75,34,69],⟨168,true,(93977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,44,7,76,1,39,65],⟨68,true,(140753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,54,24,77,4,44,61],⟨168,true,(26373/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,8,true⟩) [69,43,38,34,10,62,64],⟨68,false,(134531/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [71,51,45,41,35,36,40],⟨268,true,(3103/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,0,1,true⟩) [72,54,44,43,1,4,5],⟨16,true,(260867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,2,false⟩) [72,54,44,43,16,19,20],⟨126,true,(150461/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,22,28,29],⟨156,true,(31131/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,9,true⟩) [72,54,44,43,25,31,32],⟨169,true,(101707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,42,52,53],⟨569,true,(8883/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,2,5,true⟩) [73,55,45,44,33,36,37],⟨256,true,(100979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [86,9,13],⟨26,true,(286979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,83],⟨135,true,(68331/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,45,85],⟨359,true,(5127/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,44,7,78,1,80,65],⟨68,true,(71749/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,54,24,90,4,44,61],⟨168,true,(52919/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [59,86,13,9,2,17,26],⟨145,true,(316871/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,9,true⟩) [59,86,13,9,6,21,84],⟨159,true,(94969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,2,false⟩) [68,48,30,27,0,8,87],⟨27,true,(5071/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,88,28,29],⟨156,true,(158907/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,89,52,53],⟨569,true,(142919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [74,56,50,49,92,29,93],⟨157,true,(31959/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,95],⟨135,true,(344907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,45,96],⟨359,true,(328919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 6 7)) [87,24,38,1,94,23,65],⟨67,true,(14701/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,44,7,91,1,80,65],⟨68,true,(7179/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,54,24,101,4,44,61],⟨168,true,(105849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [44,23,102],⟨138,true,(291849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,8,true⟩) [57,18,9,3,11,103,35],⟨358,true,(124579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,98,97,29],⟨156,true,(159493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,99,52,53],⟨569,true,(71521/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,105],⟨135,true,(345493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,45,106],⟨359,true,(164521/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,44,7,102,1,80,65],⟨68,true,(143583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [57,18,9,3,109,102,80],⟨568,true,(105407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,107,97,29],⟨156,true,(4987/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,108,52,53],⟨569,true,(143061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,111],⟨135,true,(21599/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,45,112],⟨359,true,(329061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,113,97,29],⟨156,true,(79799/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,114,52,53],⟨569,true,(17883/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,115],⟨135,true,(172799/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 6)) [41,45,116],⟨359,true,(41133/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [72,54,44,43,117,97,29],⟨156,true,(159601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,5,9,true⟩) [72,54,44,43,118,52,53],⟨569,true,(28613/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [41,23,119],⟨135,true,(345601/1000000)⟩⟩]

def recordsRootppmpppmpp : Array Endpoint := recordsThrough seedsRootppmpppmpp stepsRootppmpppmpp 47

theorem recordsRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : RecordsHold A recordsRootppmpppmpp := by
  have hsigns := signsRootppmpppmpp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmpp_sound S hp) (ancestorsRootppmpppmpp_sound S hp) seedsRootppmpppmpp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmpp stepsRootppmpppmpp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmpp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmpp stepsRootppmpppmpp 47) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmpp.drop 24).take 23) (by decide +kernel)
  exact h1

def factorsRootppmpppmpp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,69,43,38,34,0,1,4⟩,[((-6373616759/125000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((291517/500000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,7,8),6,0,1,true⟩,72,54,44,43,1,4,5⟩,[((-1328205433/25000000000),[]),((-93/1000),[0]),((59579/100000),[0,6]),((-93/1000),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(4,9,8),7,0,1,true⟩,74,56,49,50,2,6,5⟩,[((-4024295709747/100000000000000),[]),((-93/1000),[0,3]),((71171996879/100000000000),[0,8]),((-93/1000),[0,10]),((-93/1000),[0,12])]⟩,
   ⟨.endpoint (3,7,8) true 46,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 47,[((-279/1000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,7) true 24,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 103,[((-291849/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,5) false 121,[((-345601/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,2,6) true 87,[((-286979/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,6) false 81,[((-260867/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) true 13,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6,7] false) true,[((32/125),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,1,6,3) [7] true (.standard 0),(1,3,4),(1,4,6),(3,4,6),true,false,true,(2697/5000),66,26⟩,[((1363026019959/12500000000000),[]),((651/2500),[0]),((4359602079/12500000000),[0,3]),((-7614602079/12500000000),[0,6]),((-279/1000),[2,3]),((2697/5000),[2,6]),((-872102079/12500000000),[3,7]),((872102079/12500000000),[6]),((-2697/5000),[7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),60,0⟩,[((-6708186076748233/25000000000000000),[]),((-26438712421/100000000000),[0,1]),((1023/1000),[0,8]),((88427/250000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (1,0,5,6,4) true,(0,1,4),(1,4,6),(0,1,6),false,false,false,(1023/1000),58,26⟩,[((-3372831/15625000),[]),((464/15625),[0,3]),((31163/125000),[0,6]),((-12089/15625),[3,7]),((12089/15625),[6])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (8,6,7,1,0) true,(0,6,8),(0,1,8),(1,6,8),false,false,false,(1023/1000),79,5⟩,[((-54354156337/200000000000),[]),((1023/1000),[0,6]),((-70069/200000),[0,10]),((-404027/1000000),[6,11]),((404027/1000000),[7,10])]⟩]

def polynomialsRootppmpppmpp : List Polynomial := factorsRootppmpppmpp.map PhysicalFactor.polynomial

theorem factorsRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : ∀ p ∈ polynomialsRootppmpppmpp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmpp_sound S hp) (signsRootppmpppmpp_sound S hp) (recordsRootppmpppmpp_sound S hp)
  decide +kernel

def midRootppmpppmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((78573/500000),(617011/1000000)),((105749/1000000),(17467/31250)),((144857/500000),(171459/200000)),((317247/1000000),(19669/25000)),((6853/31250),(332807/500000)),((32327/62500),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmpppmpp : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((47439/250000),(617011/1000000)),((105749/1000000),(534159/1000000)),((404809/1000000),(171459/200000)),((4079/12500),(357849/500000)),((46303/200000),(31977/50000)),((65163/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

def cutsRootppmpppmpp : List Cut := [
   ⟨4,11,false,(303219/500000)⟩,
   ⟨6,11,false,(587911/1000000)⟩,
   ⟨8,7,true,(4079/12500)⟩,
   ⟨9,6,true,(7413/25000)⟩,
   ⟨3,8,false,(31977/50000)⟩,
   ⟨3,11,false,(52239/100000)⟩,
   ⟨5,9,true,(65163/125000)⟩,
   ⟨10,4,true,(158061/1000000)⟩,
   ⟨7,5,false,(534159/1000000)⟩,
   ⟨13,7,false,(364517/500000)⟩,
   ⟨11,11,false,(11131/25000)⟩,
   ⟨12,11,false,(17831/62500)⟩,
   ⟨12,12,false,(57053/200000)⟩,
   ⟨14,8,true,(56821/250000)⟩,
   ⟨15,6,true,(161309/500000)⟩,
   ⟨16,6,true,(326097/1000000)⟩,
   ⟨0,6,true,(368819/1000000)⟩,
   ⟨1,6,true,(404149/1000000)⟩,
   ⟨2,8,true,(46303/200000)⟩,
   ⟨10,4,true,(186189/1000000)⟩,
   ⟨13,7,false,(357849/500000)⟩,
   ⟨1,6,true,(404809/1000000)⟩,
   ⟨10,4,true,(47439/250000)⟩]

theorem midRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : midRootppmpppmpp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmpp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmpp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmpp) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmpp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmpp) : boxRootppmpppmpp.Holds x := by
  have hb := midRootppmpppmpp_sound S hp
  have hf := factorsRootppmpppmpp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((47439/250000),(617011/1000000)),((105749/1000000),(534159/1000000)),((404809/1000000),(171459/200000)),((4079/12500),(357849/500000)),((46303/200000),(31977/50000)),((65163/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmpp.drop 0).take 23) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
