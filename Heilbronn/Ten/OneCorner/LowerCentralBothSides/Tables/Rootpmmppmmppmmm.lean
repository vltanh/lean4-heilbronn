module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppmm

/-! Exact signed and affine deductions for rootpmmppmmppmmm. -/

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

def pathRootpmmppmmppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) false,Bracket.fact (0,4,7) false]

def inputRootpmmppmmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : inputRootpmmppmmppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))) (boxRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppmmm : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-9655515567/1000000000000),
   .box (2,3,5) true (14517713727/200000000000),
   .box (3,5,9) false (-4473416391/200000000000),
   .box (3,6,9) false (2431984913/40000000000),
   .box (4,5,8) true (75648196689/1000000000000),
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (517310255853/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨7,0,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppmmm : List SFact := conclusions (initial ++ pathRootpmmppmmppmmm) traceRootpmmppmmppmmm

theorem signsRootpmmppmmppmmm_checked :
    replaySigns inputRootpmmppmmppmmm (initial ++ pathRootpmmppmmppmmm) traceRootpmmppmmppmmm = some tableRootpmmppmmppmmm := by decide +kernel

theorem signsRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : AllHold (SFact.Holds V) tableRootpmmppmmppmmm :=
  S.stage_signs hp (inputRootpmmppmmppmmm_sound S hp) signsRootpmmppmmppmmm_checked

def seedsRootpmmppmmppmmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.cost (0,2,4) true [5,7],(347/500)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,4) true [5,7],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨37,true,(288299/1000000)⟩ 0,(288299/1000000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,6) false [5,7],(347/500)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,4,8) false [5,7],(347/500)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 2,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨67,true,(76103/250000)⟩ 3,(76103/250000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.ancestor ⟨78,true,(81/250)⟩ 4,(81/250)),
   (.cost (0,8,9) true [5,7],(347/500)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.ancestor ⟨136,true,(41411/200000)⟩ 5,(41411/200000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 6,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨159,true,(59879/500000)⟩ 8,(59879/500000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(165311/500000)⟩ 9,(165311/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(362507/1000000)⟩ 10,(362507/1000000)),
   (.ancestor ⟨247,true,(129799/1000000)⟩ 11,(129799/1000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 12,(60101/500000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨257,true,(100721/1000000)⟩ 13,(100721/1000000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨289,true,(283947/1000000)⟩ 14,(283947/1000000)),
   (.ancestor ⟨347,true,(50387/500000)⟩ 15,(50387/500000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.ancestor ⟨367,true,(72311/500000)⟩ 16,(72311/500000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 17,(119711/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(59437/500000)⟩ 18,(59437/500000)),
   (.ancestor ⟨567,true,(29603/250000)⟩ 19,(29603/250000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.ancestor ⟨569,true,(40301/250000)⟩ 20,(40301/250000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.ancestor ⟨26,false,(206149/500000)⟩ 21,(206149/500000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(103460794397/125000000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.ancestor ⟨46,false,(758433/1000000)⟩ 22,(758433/1000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.ancestor ⟨69,false,(823921/1000000)⟩ 23,(823921/1000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,3,4) true .box,(3313995661/6250000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.ancestor ⟨235,false,(333939/500000)⟩ 24,(333939/500000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.ancestor ⟨369,false,(167671/250000)⟩ 25,(167671/250000))]

def ancestorsRootpmmppmmppmmm : Array Endpoint := #[
   ⟨37,true,(288299/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨67,true,(76103/250000)⟩,
   ⟨78,true,(81/250)⟩,
   ⟨136,true,(41411/200000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨159,true,(59879/500000)⟩,
   ⟨237,true,(165311/500000)⟩,
   ⟨239,true,(362507/1000000)⟩,
   ⟨247,true,(129799/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨257,true,(100721/1000000)⟩,
   ⟨289,true,(283947/1000000)⟩,
   ⟨347,true,(50387/500000)⟩,
   ⟨367,true,(72311/500000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨489,true,(59437/500000)⟩,
   ⟨567,true,(29603/250000)⟩,
   ⟨569,true,(40301/250000)⟩,
   ⟨26,false,(206149/500000)⟩,
   ⟨46,false,(758433/1000000)⟩,
   ⟨69,false,(823921/1000000)⟩,
   ⟨235,false,(333939/500000)⟩,
   ⟨369,false,(167671/250000)⟩]

theorem seedsRootpmmppmmppmmm_checked :
    (seedsRootpmmppmmppmmm.all (fun (b,v) => b.check inputRootpmmppmmppmmm tableRootpmmppmmppmmm ancestorsRootpmmppmmppmmm v)) = true := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue0 :
    recordAt recordsRootpmmppmmppmm 148 = (⟨37,true,(288299/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue2 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue3 :
    recordAt recordsRootpmmppmmppmm 15 = (⟨67,true,(76103/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue4 :
    recordAt recordsRootpmmppmmppmm 16 = (⟨78,true,(81/250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue5 :
    recordAt recordsRootpmmppmmppmm 96 = (⟨136,true,(41411/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue6 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue7 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue8 :
    recordAt recordsRootpmmppmmppmm 126 = (⟨159,true,(59879/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue9 :
    recordAt recordsRootpmmppmmppmm 162 = (⟨237,true,(165311/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue10 :
    recordAt recordsRootpmmppmmppmm 157 = (⟨239,true,(362507/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue11 :
    recordAt recordsRootpmmppmmppmm 160 = (⟨247,true,(129799/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue12 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue13 :
    recordAt recordsRootpmmppmmppmm 40 = (⟨257,true,(100721/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue14 :
    recordAt recordsRootpmmppmmppmm 149 = (⟨289,true,(283947/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue15 :
    recordAt recordsRootpmmppmmppmm 45 = (⟨347,true,(50387/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue16 :
    recordAt recordsRootpmmppmmppmm 161 = (⟨367,true,(72311/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue17 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue18 :
    recordAt recordsGlobalFinal 140 = (⟨489,true,(59437/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue19 :
    recordAt recordsRootpmmppmmppmm 53 = (⟨567,true,(29603/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue20 :
    recordAt recordsRootpmmppmmppmm 107 = (⟨569,true,(40301/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue21 :
    recordAt recordsRootpmmppmmppmm 95 = (⟨26,false,(206149/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue22 :
    recordAt recordsRootpmmppmmppmm 94 = (⟨46,false,(758433/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue23 :
    recordAt recordsRootpmmppmmppmm 111 = (⟨69,false,(823921/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue24 :
    recordAt recordsRootpmmppmmppmm 75 = (⟨235,false,(333939/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmmmValue25 :
    recordAt recordsRootpmmppmmppmm 79 = (⟨369,false,(167671/250000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : RecordsHold A ancestorsRootpmmppmmppmmm := by
  intro i hi
  have h : i < 26 := hi
  interval_cases i
  · change (⟨37,true,(288299/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue0 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 148)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 124)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 123)
  · change (⟨67,true,(76103/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue3 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 15)
  · change (⟨78,true,(81/250)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue4 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 16)
  · change (⟨136,true,(41411/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue5 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 96)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 137)
  · change (⟨159,true,(59879/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue8 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 126)
  · change (⟨237,true,(165311/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue9 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 162)
  · change (⟨239,true,(362507/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue10 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 157)
  · change (⟨247,true,(129799/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue11 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 160)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 136)
  · change (⟨257,true,(100721/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue13 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 40)
  · change (⟨289,true,(283947/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue14 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 149)
  · change (⟨347,true,(50387/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue15 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 45)
  · change (⟨367,true,(72311/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue16 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 161)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 138)
  · change (⟨489,true,(59437/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue18 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 140)
  · change (⟨567,true,(29603/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue19 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 53)
  · change (⟨569,true,(40301/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue20 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 107)
  · change (⟨26,false,(206149/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue21 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 95)
  · change (⟨46,false,(758433/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue22 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 94)
  · change (⟨69,false,(823921/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue23 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 111)
  · change (⟨235,false,(333939/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue24 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 75)
  · change (⟨369,false,(167671/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmmmValue25 ▸ (S.area_record (recordsRootpmmppmmppmm_sound S (scope_sound (earlier := pathRootpmmppmmppmm) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp)) 79)

def stepsRootpmmppmmppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 7)) [69,41,15],⟨27,false,(2052/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,52,15],⟨37,false,(633913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,4,6) 7)) [75,58,15],⟨67,false,(572433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [10,1,15,0,73],⟨17,true,(128007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,90,0,19,88],⟨15,true,(96271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [3,13,4,8,73],⟨25,true,(109327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,6,7⟩)) [4,20,5,15,75],⟨27,true,(144977/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,18,14,19,89],⟨45,true,(127859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,20,75],⟨79,true,(7937/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,0,30,7,74],⟨134,true,(8709/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [42,7,53,4,76],⟨234,true,(154041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,8⟩)) [53,14,59,7,76],⟨346,true,(134387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,9⟩)) [37,21,48,9,70],⟨369,true,(177519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,9⟩)) [37,21,48,9,86],⟨26,true,(13641/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 9)) [25,12,33,3,27,8,66],⟨259,true,(28167/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,94,36,1,25,7,69],⟨135,true,(10211/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,1,34,4,75],⟨127,true,(120673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [38,17,50,7,40,15,69],⟨379,true,(180701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 5 8 9)) [45,17,51,94,101,16,69],⟨589,true,(210627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 6 7 9)) [46,17,50,14,48,15,69],⟨679,true,(51313/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,51,15,50,16,69],⟨789,true,(20203/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,103,19,24,10,25,65],⟨357,true,(169/1600)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,40,105,37,64,39,83],⟨689,true,(51127/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,101,54,92,17,36,74],⟨245,true,(8363/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,93,17,38,74],⟨247,true,(159977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 2 4 7)) [4,62,111,18,15,43,87],⟨456,true,(80489/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 3 4 8)) [7,63,53,18,11,112,76],⟨356,true,(102487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,20,17,55,74],⟨467,true,(16567/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 0 3 4 7)) [7,107,15,57,10,61,78],⟨347,true,(19919/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [37,100,9],⟨23,true,(36891/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [111,69,15],⟨27,false,(313231/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [69,93,15],⟨247,false,(99297/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [44,117,19],⟨25,false,(432741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [44,92,19],⟨27,true,(37881/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,8,9))) [71,6,78],⟨289,false,(357411/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [108,8,19],⟨37,true,(2333/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,9))) [35,34,106],⟨169,true,(144313/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,113],⟨235,true,(288487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [37,48,99],⟨239,true,(363519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,109],⟨289,true,(144127/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,118],⟨248,true,(28719/200000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [4],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [96],⟨123,false,(53791/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,92,91,21,123,48],⟨569,true,(48221/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,3,true⟩) [69,111,15,120,116,73],⟨37,false,(558387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,6,true⟩) [69,111,15,120,100,75],⟨67,false,(21149/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,111,15,120,71,85],⟨278,false,(10209/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [117,44,19,92,71,133],⟨258,false,(42013/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [117,44,19,92,7,97,115],⟨345,true,(241781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [117,44,19,92,23,126,107],⟨589,true,(8313/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,3,4,false⟩) [72,50,95,120,7,97,54],⟨347,true,(167573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,135,94,8,116,4],⟨25,true,(123569/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,137,15,122,128,1],⟨17,true,(147429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,137,15,122,68,82],⟨237,false,(126619/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,137,15,122,69,97],⟨247,false,(453457/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [131,108,19,8,68,140],⟨235,false,(310709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [75,114,20,15,2,32,123],⟨179,true,(116987/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [132,62,19,18,14,15],⟨45,true,(138429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [132,62,19,18,7,98,137],⟨345,true,(265553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [132,62,19,18,12,99,104],⟨359,true,(73437/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [77,106,95,20,11,56,57],⟨378,true,(13853/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,107,95,22,7,53,54],⟨347,true,(95617/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [129,37,28,26,1,69,73],⟨46,false,(378759/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [129,37,28,26,2,72,74],⟨69,false,(102637/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [81,114,34,31,25,110,43],⟨257,true,(20543/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [140,55,46,37,117,131],⟨67,false,(524437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [134,63,47,43,119,71],⟨26,false,(33413/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [134,63,47,43,24,102,29],⟨136,true,(233223/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [134,63,47,43,97,145,53],⟨346,true,(36177/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [134,63,47,43,38,108,147],⟨367,true,(156581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [134,63,47,43,125,146,57],⟨369,true,(42441/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [134,63,47,43,126,136],⟨689,true,(122693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [151,138,19],⟨27,true,(79821/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,148,15],⟨37,false,(543453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,103,143],⟨129,true,(16533/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [143,34,106],⟨169,true,(312613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,156],⟨237,true,(342581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,157],⟨239,true,(79641/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [47,48,158],⟨289,true,(308693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,9⟩)) [7,2,17,128,74],⟨14,true,(201719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,139,128,19,160],⟨15,true,(17999/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [116,144,4,8,73],⟨25,true,(63669/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [8,14,9,144,73],⟨56,true,(23383/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,169,14,19,152],⟨45,true,(27931/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,5,8,9⟩)) [165,25,45,161,79],⟨259,true,(78711/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,30,7,74],⟨134,true,(31111/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [127,7,53,4,76],⟨234,true,(85471/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,9⟩)) [37,21,48,9,153],⟨369,true,(219049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,170,124,166,25,7,69],⟨135,true,(107079/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 5 6)) [25,14,43,166,26,170,69],⟨156,true,(10949/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,149],⟨127,true,(15173/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [163,17,50,7,164,15,69],⟨379,true,(186971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,165,15,50,16,69],⟨789,true,(164241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,177,19,24,122,25,65],⟨357,true,(106111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,164,136,37,130,39,142],⟨689,true,(8017/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,171,54,168,17,124,74],⟨245,true,(182953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,159,17,163,74],⟨247,true,(165151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [172,50,54,177,32,163,141],⟨139,true,(63529/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,184,15,2,148,74],⟨147,true,(49487/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,169,11,176,67],⟨356,true,(108917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,20,17,156,74],⟨467,true,(134843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [183,69,15],⟨27,false,(77661/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [151,168,19],⟨27,true,(323053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [180,8,19],⟨37,true,(292111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [19,169,62],⟨67,true,(19059/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [183,177,185],⟨124,true,(385509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,186],⟨235,true,(294917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [37,48,174],⟨239,true,(405049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,181],⟨289,true,(9821/31250)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,141],⟨248,true,(155329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [172],⟨123,false,(168889/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [173],⟨124,false,(414529/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [192],⟨234,false,(614491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,168,167,191,34,46],⟨567,true,(29619/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,168,167,21,162,48],⟨569,true,(100693/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,0,6,true⟩) [69,183,15,189,100,149],⟨67,false,(16363/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,183,15,189,71,85],⟨278,false,(63667/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [188,151,19,168,71,203],⟨258,false,(16733/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [188,151,19,168,23,195,179],⟨589,true,(274281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,145,170,8,116,4],⟨25,true,(5111/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,145,170,8,9,14],⟨56,true,(9367/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,148,15,190,128,166],⟨17,true,(14917/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,148,15,190,68,199],⟨237,false,(25223/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,148,15,190,69,173],⟨247,false,(451041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [160,180,19,8,68,209],⟨235,false,(308401/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,9,true⟩) [149,187,191,15,17,21],⟨79,true,(159061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [149,187,191,15,2,32,162],⟨179,true,(119961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [202,200,19,207,14,15],⟨45,true,(69949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [202,200,19,207,2,162,213],⟨159,true,(34207/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [202,200,19,207,7,155,148],⟨345,true,(69329/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [202,200,19,207,12,174,178],⟨359,true,(307391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [150,106,212,191,11,56,57],⟨378,true,(55451/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,179,212,22,7,53,54],⟨347,true,(24103/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [197,37,154,26,166,69,73],⟨46,false,(75467/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [197,37,154,26,2,72,74],⟨69,false,(6531/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,4,false⟩) [197,37,154,26,198,80],⟨146,false,(176211/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [222,187,34,185,25,182,43],⟨257,true,(26217/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [209,156,46,37,188,160],⟨67,false,(518179/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,174,48,37,198,80,32],⟨146,false,(348261/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [84,174,48,37,25,175,215],⟨156,true,(11091/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [204,63,47,43,24,175,29],⟨136,true,(58947/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [204,63,47,43,173,216,53],⟨346,true,(151303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [204,63,47,43,163,180,218],⟨367,true,(79873/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [204,63,47,43,194,217,57],⟨369,true,(22487/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,8,9,false⟩) [204,63,47,43,195,205],⟨689,true,(32711/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [223,206,19],⟨27,true,(325643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,219,15],⟨37,false,(541863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,207,200],⟨67,true,(152573/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,177,213],⟨129,true,(66869/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [213,34,106],⟨169,true,(315587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,229],⟨237,true,(172873/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,230],⟨239,true,(41087/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [47,48,231],⟨289,true,(79211/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,208,128,19,233],⟨15,true,(144713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [116,214,4,8,73],⟨25,true,(63931/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [8,14,9,214,73],⟨56,true,(93697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,242,14,19,224],⟨45,true,(141371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [238,25,193,235,197],⟨259,true,(162017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,184,7,74],⟨134,true,(160557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [196,7,53,4,76],⟨234,true,(8971/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,243,193,166,25,7,69],⟨135,true,(4331/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,220],⟨127,true,(60921/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [237,17,50,7,238,15,69],⟨379,true,(188971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,239,15,50,16,69],⟨789,true,(82551/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,248,19,24,190,25,65],⟨357,true,(6639/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,238,205,37,201,39,211],⟨689,true,(13367/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,244,54,241,17,193,74],⟨245,true,(187597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,232,17,237,74],⟨247,true,(166383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [245,50,54,248,32,237,210],⟨139,true,(129517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,255,15,2,219,74],⟨147,true,(9937/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,242,11,226,67],⟨356,true,(54599/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,234,17,229,74],⟨467,true,(5421/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [254,69,15],⟨27,false,(77507/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [223,241,19],⟨27,true,(32573/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [251,8,19],⟨37,true,(4566/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [19,242,200],⟨67,true,(305173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [254,248,256],⟨124,true,(77519/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,257],⟨235,true,(147599/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,252],⟨289,true,(31967/100000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,210],⟨248,true,(38997/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [245],⟨123,false,(839443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [246],⟨124,false,(41029/50000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [263],⟨234,false,(122481/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,241,240,262,34,46],⟨567,true,(118503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,241,240,21,236,48],⟨569,true,(101013/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,254,15,260,71,85],⟨278,false,(509071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [259,223,19,241,71,272],⟨258,false,(417653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [259,223,19,241,23,265,250],⟨589,true,(55547/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,216,243,8,116,4],⟨25,true,(128387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,216,243,8,9,14],⟨56,true,(93863/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,219,15,261,128,166],⟨17,true,(149197/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,219,15,261,68,269],⟨237,false,(78727/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,219,15,261,69,246],⟨247,false,(449969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [233,251,19,8,68,278],⟨235,false,(154053/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,9,true⟩) [220,258,262,15,17,21],⟨79,true,(39929/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [220,258,262,15,2,32,236],⟨179,true,(120429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [224,270,19,276,14,15],⟨45,true,(141401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [224,270,19,276,2,236,282],⟨159,true,(137917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [224,270,19,276,7,228,219],⟨345,true,(141467/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [224,270,19,276,12,230,249],⟨359,true,(310909/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [221,106,281,262,11,56,57],⟨378,true,(111013/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,250,281,22,7,53,54],⟨347,true,(48337/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [267,37,227,26,166,69,73],⟨46,false,(753927/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [267,37,227,26,2,72,74],⟨69,false,(101919/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [225,258,34,256,25,253,43],⟨257,true,(10563/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [278,229,46,37,259,233],⟨67,false,(64619/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,230,48,37,268,80,32],⟨146,false,(137977/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [84,230,48,37,25,247,284],⟨156,true,(13911/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [273,63,47,43,24,247,29],⟨136,true,(118229/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [273,63,47,43,246,285,53],⟨346,true,(19317/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [273,63,47,43,237,251,287],⟨367,true,(257/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [273,63,47,43,238,286,57],⟨369,true,(113559/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [291,275,19],⟨27,true,(327017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,288,15],⟨37,false,(541339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,276,270],⟨67,true,(152683/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,248,282],⟨129,true,(335271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [282,34,106],⟨169,true,(63211/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,297],⟨237,true,(2773/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,298],⟨239,true,(206559/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,277,128,19,300],⟨15,true,(72429/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [116,283,4,8,73],⟨25,true,(64199/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [8,14,9,283,73],⟨56,true,(46933/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,308,14,19,292],⟨45,true,(141737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [305,25,264,302,267],⟨259,true,(163669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,255,7,74],⟨134,true,(162351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [266,7,53,4,76],⟨234,true,(22487/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,309,264,166,25,7,69],⟨135,true,(21681/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,289],⟨127,true,(60981/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [304,17,50,7,305,15,69],⟨379,true,(11837/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,265,15,50,16,69],⟨789,true,(165401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,314,19,24,261,25,65],⟨357,true,(26563/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,305,274,37,271,39,280],⟨689,true,(26951/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,310,54,307,17,264,74],⟨245,true,(188909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,299,17,304,74],⟨247,true,(166687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [311,50,54,314,32,304,279],⟨139,true,(65201/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,321,15,2,288,74],⟨147,true,(99507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,308,11,294,67],⟨356,true,(21859/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,301,17,297,74],⟨467,true,(33929/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [320,69,15],⟨27,false,(77469/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [291,307,19],⟨27,true,(81757/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [317,8,19],⟨37,true,(73063/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [19,308,270],⟨67,true,(305369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [320,314,322],⟨124,true,(97039/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,323],⟨235,true,(59059/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,318],⟨289,true,(64151/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,279],⟨248,true,(156281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [311],⟨123,false,(837649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [312],⟨124,false,(102513/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [329],⟨234,false,(152961/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,307,306,328,34,46],⟨567,true,(118527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,307,306,21,303,48],⟨569,true,(101129/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,320,15,326,71,85],⟨278,false,(101801/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [325,291,19,307,71,338],⟨258,false,(208727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [325,291,19,307,23,331,316],⟨589,true,(278807/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,285,309,8,116,4],⟨25,true,(128517/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,285,309,8,9,14],⟨56,true,(5869/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,288,15,327,128,166],⟨17,true,(37301/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,288,15,327,68,335],⟨237,false,(629613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,288,15,327,69,312],⟨247,false,(224943/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [300,317,19,8,68,344],⟨235,false,(77003/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,0,9,true⟩) [289,324,328,15,17,21],⟨79,true,(79961/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [289,324,328,15,2,32,303],⟨179,true,(60257/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [292,336,19,342,14,15],⟨45,true,(8859/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [292,336,19,342,2,303,348],⟨159,true,(221/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [292,336,19,342,7,296,288],⟨345,true,(142637/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [292,336,19,342,12,298,315],⟨359,true,(499/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [290,106,347,328,11,56,57],⟨378,true,(55521/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,316,347,22,7,53,54],⟨347,true,(193529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [333,37,295,26,166,69,73],⟨46,false,(376829/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [333,37,295,26,2,72,74],⟨69,false,(203751/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [293,324,34,322,25,319,43],⟨257,true,(105929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [344,297,46,37,325,300],⟨67,false,(516627/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,298,48,37,334,80,32],⟨146,false,(86189/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [84,298,48,37,25,313,350],⟨156,true,(111339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [339,63,47,43,24,313,29],⟨136,true,(59139/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [339,63,47,43,312,351,53],⟨346,true,(155193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [339,63,47,43,304,317,353],⟨367,true,(160869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [339,63,47,43,305,352,57],⟨369,true,(113943/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [357,341,19],⟨27,true,(163723/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,354,15],⟨37,false,(270579/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,342,336],⟨67,true,(305431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,314,348],⟨129,true,(83869/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [348,34,106],⟨169,true,(15807/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,363],⟨237,true,(346869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,364],⟨239,true,(206943/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,343,128,19,366],⟨15,true,(144907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [116,349,4,8,73],⟨25,true,(3213/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [8,14,9,349,73],⟨56,true,(18781/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,374,14,19,358],⟨45,true,(141833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,367,355],⟨79,true,(79997/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [371,25,330,368,333],⟨259,true,(20527/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,321,7,74],⟨134,true,(162997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [332,7,53,4,76],⟨234,true,(45027/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,375,330,166,25,7,69],⟨135,true,(216883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,355],⟨127,true,(61003/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [370,17,50,7,371,15,69],⟨379,true,(47381/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,331,15,50,16,69],⟨789,true,(41379/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,381,19,24,327,25,65],⟨357,true,(106261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,371,340,37,337,39,346],⟨689,true,(135109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,377,54,373,17,330,74],⟨245,true,(189339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,365,17,370,74],⟨247,true,(20847/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [378,50,54,381,32,370,345],⟨139,true,(130619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,388,15,2,354,74],⟨147,true,(49773/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,374,11,360,67],⟨356,true,(10931/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,367,17,363,74],⟨467,true,(13577/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [387,69,15],⟨27,false,(619663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [357,373,19],⟨27,true,(327449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [384,8,19],⟨37,true,(292261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [19,374,336],⟨67,true,(38179/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [387,381,389],⟨124,true,(48541/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,390],⟨235,true,(29531/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,385],⟨289,true,(321109/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,345],⟨248,true,(156303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [378],⟨123,false,(837003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [379],⟨124,false,(204973/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [396],⟨234,false,(76459/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,373,372,395,34,46],⟨567,true,(59267/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,373,372,21,369,48],⟨569,true,(202307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,387,15,393,71,85],⟨278,false,(254493/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [392,357,19,373,71,405],⟨258,false,(83477/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [392,357,19,373,23,398,383],⟨589,true,(279209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,351,375,8,116,4],⟨25,true,(16069/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,351,375,8,9,14],⟨56,true,(18783/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,354,15,394,128,166],⟨17,true,(74603/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,354,15,394,68,402],⟨237,false,(12591/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,354,15,394,69,379],⟨247,false,(112463/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [366,384,19,8,68,411],⟨235,false,(615961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [355,391,395,15,2,32,369],⟨179,true,(24107/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [358,403,19,409,2,369,414],⟨159,true,(138173/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [358,403,19,409,7,362,354],⟨345,true,(35723/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [358,403,19,409,12,364,382],⟨359,true,(12487/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [356,106,376,395,11,56,57],⟨378,true,(27763/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,383,376,22,7,53,54],⟨347,true,(193599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [400,37,361,26,166,69,73],⟨46,false,(753561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [400,37,361,26,2,72,74],⟨69,false,(81489/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [359,391,34,389,25,386,43],⟨257,true,(52997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [411,363,46,37,392,366],⟨67,false,(516527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,364,48,37,401,80,32],⟨146,false,(344673/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [84,364,48,37,25,380,415],⟨156,true,(13919/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [406,63,47,43,24,380,29],⟨136,true,(236587/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [406,63,47,43,379,416,53],⟨346,true,(38841/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [406,63,47,43,370,384,418],⟨367,true,(160939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [406,63,47,43,371,417,57],⟨369,true,(228141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [422,408,19],⟨27,true,(163773/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,419,15],⟨37,false,(16909/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,409,403],⟨67,true,(305449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,381,414],⟨129,true,(335541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [414,34,106],⟨169,true,(316161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,428],⟨237,true,(346939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,429],⟨239,true,(414141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,410,128,19,431],⟨15,true,(72463/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,409,14,19,423],⟨45,true,(141863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,432,420],⟨79,true,(160019/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [436,25,397,433,400],⟨259,true,(411/2500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,388,7,74],⟨134,true,(32631/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [399,7,53,4,76],⟨234,true,(45031/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,438,397,166,25,7,69],⟨135,true,(216903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,420],⟨127,true,(122021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [435,17,50,7,436,15,69],⟨379,true,(94783/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,398,15,50,16,69],⟨789,true,(82777/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,444,19,24,394,25,65],⟨357,true,(13283/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,436,407,37,404,39,413],⟨689,true,(135229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,440,54,408,17,397,74],⟨245,true,(189479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,430,17,435,74],⟨247,true,(417/2500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [441,50,54,444,32,435,412],⟨139,true,(3267/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,451,15,2,419,74],⟨147,true,(99559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,409,11,425,67],⟨356,true,(54657/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,432,17,428,74],⟨467,true,(27157/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [450,69,15],⟨27,false,(619639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [447,8,19],⟨37,true,(36533/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [450,444,452],⟨124,true,(19419/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,453],⟨235,true,(147657/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,448],⟨289,true,(321229/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,412],⟨248,true,(156313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [441],⟨123,false,(167369/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [442],⟨124,false,(204969/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [457],⟨234,false,(30581/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,408,437,432,34,46],⟨567,true,(14817/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,408,437,21,434,48],⟨569,true,(2529/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,450,15,430,71,85],⟨278,false,(508981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [455,422,19,408,71,466],⟨258,false,(417369/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [455,422,19,408,23,459,446],⟨589,true,(279313/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,416,438,8,116,4],⟨25,true,(64281/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,416,438,8,9,14],⟨56,true,(46959/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,0,1,true⟩) [73,419,15,456,128,166],⟨17,true,(149207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,419,15,456,68,463],⟨237,false,(629531/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,419,15,456,69,442],⟨247,false,(449847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [431,447,19,8,68,472],⟨235,false,(615937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [420,454,432,15,2,32,434],⟨179,true,(120541/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,1,9,true⟩) [423,464,19,470,2,434,475],⟨159,true,(138187/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [423,464,19,470,7,427,419],⟨345,true,(11437/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [423,464,19,470,12,429,445],⟨359,true,(19517/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [421,106,439,432,11,56,57],⟨378,true,(22211/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,446,439,22,7,53,54],⟨347,true,(96811/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [461,37,426,26,166,69,73],⟨46,false,(753537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [461,37,426,26,2,72,74],⟨69,false,(407431/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [424,454,34,452,25,449,43],⟨257,true,(3313/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [472,428,46,37,455,431],⟨67,false,(516497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,429,48,37,462,80,32],⟨146,false,(344667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [84,429,48,37,25,443,476],⟨156,true,(27839/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [467,63,47,43,24,443,29],⟨136,true,(118297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [467,63,47,43,442,477,53],⟨346,true,(155401/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [467,63,47,43,435,447,479],⟨367,true,(160959/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [467,63,47,43,436,478,57],⟨369,true,(3566/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [483,469,19],⟨27,true,(163789/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,480,15],⟨37,false,(108213/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,470,464],⟨67,true,(152727/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,444,475],⟨129,true,(167781/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [475,34,106],⟨169,true,(316167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,489],⟨237,true,(346959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,490],⟨239,true,(25889/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,471,128,19,492],⟨15,true,(144933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,470,14,19,484],⟨45,true,(141871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,493,481],⟨79,true,(6401/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [497,25,458,494,461],⟨259,true,(164449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,451,7,74],⟨134,true,(163199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [460,7,53,4,76],⟨234,true,(180131/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,499,458,166,25,7,69],⟨135,true,(54227/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,481],⟨127,true,(4881/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [496,17,50,7,497,15,69],⟨379,true,(94789/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,459,15,50,16,69],⟨789,true,(82783/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,497,468,37,465,39,474],⟨689,true,(4227/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,501,54,469,17,458,74],⟨245,true,(189517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,491,17,496,74],⟨247,true,(166807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [502,50,54,505,32,496,473],⟨139,true,(26139/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,511,15,2,480,74],⟨147,true,(99563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 8)) [128,63,29,470,11,486,67],⟨356,true,(27329/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,493,17,489,74],⟨467,true,(135789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [510,69,15],⟨27,false,(38727/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [510,505,512],⟨124,true,(77679/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [37,43,513],⟨235,true,(73829/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,508],⟨289,true,(20079/62500)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [49,473],⟨248,true,(78157/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [502],⟨123,false,(836801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [503],⟨124,false,(819869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [516],⟨234,false,(122321/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [65,25,469,498,493,34,46],⟨567,true,(118537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [65,25,469,498,21,495,48],⟨569,true,(50581/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),7,2,8,true⟩) [69,510,15,491,71,85],⟨278,false,(508979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [515,483,19,469,71,525],⟨258,false,(417363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,8,9,false⟩) [515,483,19,469,23,518,507],⟨589,true,(279347/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,477,499,8,116,4],⟨25,true,(25713/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,477,499,8,9,14],⟨56,true,(93919/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,480,15,456,68,522],⟨237,false,(314763/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,480,15,456,69,503],⟨247,false,(224923/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [492,447,19,8,68,530],⟨235,false,(61593/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [481,514,493,15,2,32,495],⟨179,true,(60271/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,4,true⟩) [484,523,19,529,14,15],⟨45,true,(8867/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [484,523,19,529,7,488,480],⟨345,true,(7149/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [484,523,19,529,12,490,506],⟨359,true,(156151/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,8,true⟩) [482,106,500,493,11,56,57],⟨378,true,(6941/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,507,500,22,7,53,54],⟨347,true,(19363/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [520,37,487,26,166,69,73],⟨46,false,(753531/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [485,514,34,512,25,509,43],⟨257,true,(106021/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [530,489,46,37,515,492],⟨67,false,(516487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,4,false⟩) [84,490,48,37,521,80,32],⟨146,false,(43083/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [526,63,47,43,24,504,29],⟨136,true,(236597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [526,63,47,43,503,535,53],⟨346,true,(38853/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [526,63,47,43,496,447,537],⟨367,true,(32193/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [526,63,47,43,497,536,57],⟨369,true,(228251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [540,528,19],⟨27,true,(163793/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,538,15],⟨37,false,(541057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,529,523],⟨67,true,(19091/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [533,34,106],⟨169,true,(39521/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,545],⟨237,true,(69393/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,546],⟨239,true,(414251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [116,534,4,8,73],⟨25,true,(64283/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,549,539],⟨79,true,(160027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,511,7,74],⟨134,true,(16321/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [519,7,53,4,76],⟨234,true,(45033/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,539],⟨127,true,(61013/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [551,17,50,7,552,15,69],⟨379,true,(189583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,518,15,50,16,69],⟨789,true,(16557/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [63,552,527,37,524,39,532],⟨689,true,(33819/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 3 4 9)) [7,50,54,547,17,551,74],⟨247,true,(166809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [555,50,54,557,32,551,531],⟨139,true,(130699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 9)) [128,60,562,15,2,538,74],⟨147,true,(24891/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 9)) [7,106,54,549,17,545,74],⟨467,true,(135791/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [561,69,15],⟨27,false,(61963/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [561,557,563],⟨124,true,(388399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [47,48,560],⟨289,true,(80319/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [555],⟨123,false,(83679/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [566],⟨234,false,(611601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [565,540,19,553,71,525],⟨258,false,(208681/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,3,true⟩) [73,538,15,456,68,569],⟨237,false,(25181/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,4),7,1,9,true⟩) [539,564,549,15,2,32,550],⟨179,true,(120543/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [541,523,19,529,7,544,538],⟨345,true,(28597/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,9,false⟩) [541,523,19,529,12,546,558],⟨359,true,(39039/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,559,554,22,7,53,54],⟨347,true,(6051/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [571,545,46,37,565,548],⟨67,false,(103297/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [570,63,47,43,556,573,53],⟨346,true,(77707/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [570,63,47,43,551,447,537],⟨367,true,(80483/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [570,63,47,43,552,574,57],⟨369,true,(228259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,575,15],⟨37,false,(108211/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [50,557,572],⟨129,true,(335569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [572,34,106],⟨169,true,(316169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,578],⟨237,true,(173483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [37,48,579],⟨239,true,(414259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,5,6,7⟩)) [15,529,14,19,576],⟨45,true,(227/1600)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [584,25,517,581,568],⟨259,true,(164467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,562,7,74],⟨134,true,(163213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 5)) [24,585,517,166,25,7,69],⟨135,true,(216911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 9)) [583,17,50,7,584,15,69],⟨379,true,(11849/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 7 8 9)) [49,17,567,15,50,16,69],⟨789,true,(165571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 9)) [7,586,54,553,17,517,74],⟨245,true,(189531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [587,50,54,557,32,583,531],⟨139,true,(1307/10000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [587],⟨123,false,(836787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [73,573,585,8,116,4],⟨25,true,(128567/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,6,false⟩) [73,573,585,8,9,14],⟨56,true,(587/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [576,523,19,595,7,577,575],⟨345,true,(285973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,9),7,3,4,false⟩) [78,590,554,22,7,53,54],⟨347,true,(193633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,4,false⟩) [593,37,543,26,166,69,73],⟨46,false,(94191/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [542,564,34,563,25,591,43],⟨257,true,(106023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [571,578,46,37,565,580],⟨67,false,(129121/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,3,true⟩) [570,63,47,43,24,588,29],⟨136,true,(118299/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,4,false⟩) [570,63,47,43,556,596,53],⟨346,true,(31083/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [599,594,19],⟨27,true,(32759/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [565,599,19],⟨25,false,(420607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [73,597,15],⟨37,false,(270527/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,7) 5)) [19,595,523],⟨67,true,(305457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [8,471,128,19,605],⟨15,true,(18117/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,9⟩)) [15,21,17,606,598],⟨79,true,(40007/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,592,7,74],⟨134,true,(81607/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [26,15,46,166,34,4,598],⟨127,true,(122027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 5 7)) [8,610,19,24,456,25,65],⟨357,true,(21253/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [25,594,607],⟨12,true,(366503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [611,8,19],⟨37,true,(58453/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [50,610,572],⟨129,true,(33557/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),7,2,4,true⟩) [73,597,15,613,69,556],⟨247,false,(89969/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,3,4,false⟩) [600,523,19,595,7,602,597],⟨345,true,(142987/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [570,63,47,43,604,71],⟨26,false,(326749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,7,false⟩) [570,63,47,43,583,611,537],⟨367,true,(160967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [37,46,618],⟨237,true,(346967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 1 3 4 9)) [609,50,54,610,32,619,615],⟨139,true,(130701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [54,128,620,7,74],⟨134,true,(32643/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [621],⟨123,false,(167357/200000)⟩⟩]

def recordsRootpmmppmmppmmm : Array Endpoint := recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 536

private theorem areaRootpmmppmmppmmmSlice0 :
    runArea tableRootpmmppmmppmmm (seedRecords seedsRootpmmppmmppmmm) ((stepsRootpmmppmmppmmm.drop 0).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 12) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice1 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 12) ((stepsRootpmmppmmppmmm.drop 12).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 24) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice2 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 24) ((stepsRootpmmppmmppmmm.drop 24).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 36) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice3 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 36) ((stepsRootpmmppmmppmmm.drop 36).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 48) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice4 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 48) ((stepsRootpmmppmmppmmm.drop 48).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 60) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice5 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 60) ((stepsRootpmmppmmppmmm.drop 60).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 72) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice6 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 72) ((stepsRootpmmppmmppmmm.drop 72).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 84) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice7 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 84) ((stepsRootpmmppmmppmmm.drop 84).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 96) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice8 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 96) ((stepsRootpmmppmmppmmm.drop 96).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 108) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice9 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 108) ((stepsRootpmmppmmppmmm.drop 108).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 120) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice10 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 120) ((stepsRootpmmppmmppmmm.drop 120).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 132) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice11 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 132) ((stepsRootpmmppmmppmmm.drop 132).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 144) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice12 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 144) ((stepsRootpmmppmmppmmm.drop 144).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 156) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice13 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 156) ((stepsRootpmmppmmppmmm.drop 156).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 168) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice14 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 168) ((stepsRootpmmppmmppmmm.drop 168).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 180) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice15 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 180) ((stepsRootpmmppmmppmmm.drop 180).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 192) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice16 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 192) ((stepsRootpmmppmmppmmm.drop 192).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 204) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice17 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 204) ((stepsRootpmmppmmppmmm.drop 204).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 216) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice18 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 216) ((stepsRootpmmppmmppmmm.drop 216).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 228) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice19 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 228) ((stepsRootpmmppmmppmmm.drop 228).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 240) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice20 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 240) ((stepsRootpmmppmmppmmm.drop 240).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 252) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice21 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 252) ((stepsRootpmmppmmppmmm.drop 252).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 264) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice22 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 264) ((stepsRootpmmppmmppmmm.drop 264).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 276) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice23 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 276) ((stepsRootpmmppmmppmmm.drop 276).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 288) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice24 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 288) ((stepsRootpmmppmmppmmm.drop 288).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 300) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice25 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 300) ((stepsRootpmmppmmppmmm.drop 300).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 312) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice26 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 312) ((stepsRootpmmppmmppmmm.drop 312).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 324) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice27 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 324) ((stepsRootpmmppmmppmmm.drop 324).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 336) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice28 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 336) ((stepsRootpmmppmmppmmm.drop 336).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 348) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice29 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 348) ((stepsRootpmmppmmppmmm.drop 348).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 360) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice30 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 360) ((stepsRootpmmppmmppmmm.drop 360).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 372) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice31 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 372) ((stepsRootpmmppmmppmmm.drop 372).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 384) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice32 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 384) ((stepsRootpmmppmmppmmm.drop 384).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 396) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice33 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 396) ((stepsRootpmmppmmppmmm.drop 396).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 408) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice34 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 408) ((stepsRootpmmppmmppmmm.drop 408).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 420) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice35 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 420) ((stepsRootpmmppmmppmmm.drop 420).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 432) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice36 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 432) ((stepsRootpmmppmmppmmm.drop 432).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 444) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice37 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 444) ((stepsRootpmmppmmppmmm.drop 444).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 456) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice38 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 456) ((stepsRootpmmppmmppmmm.drop 456).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 468) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice39 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 468) ((stepsRootpmmppmmppmmm.drop 468).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 480) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice40 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 480) ((stepsRootpmmppmmppmmm.drop 480).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 492) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice41 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 492) ((stepsRootpmmppmmppmmm.drop 492).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 504) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice42 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 504) ((stepsRootpmmppmmppmmm.drop 504).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 516) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice43 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 516) ((stepsRootpmmppmmppmmm.drop 516).take 12) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 528) := by decide +kernel

private theorem areaRootpmmppmmppmmmSlice44 :
    runArea tableRootpmmppmmppmmm (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 528) ((stepsRootpmmppmmppmmm.drop 528).take 8) =
      some (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 536) := by decide +kernel

theorem recordsRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : RecordsHold A recordsRootpmmppmmppmmm := by
  have hsigns := signsRootpmmppmmppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmmm_sound S hp) (ancestorsRootpmmppmmppmmm_sound S hp) seedsRootpmmppmmppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 12) :=
    S.run_area hsigns hbase areaRootpmmppmmppmmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 24) :=
    S.run_area hsigns h0 areaRootpmmppmmppmmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 36) :=
    S.run_area hsigns h1 areaRootpmmppmmppmmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 48) :=
    S.run_area hsigns h2 areaRootpmmppmmppmmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 60) :=
    S.run_area hsigns h3 areaRootpmmppmmppmmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 72) :=
    S.run_area hsigns h4 areaRootpmmppmmppmmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 84) :=
    S.run_area hsigns h5 areaRootpmmppmmppmmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 96) :=
    S.run_area hsigns h6 areaRootpmmppmmppmmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 108) :=
    S.run_area hsigns h7 areaRootpmmppmmppmmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 120) :=
    S.run_area hsigns h8 areaRootpmmppmmppmmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 132) :=
    S.run_area hsigns h9 areaRootpmmppmmppmmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 144) :=
    S.run_area hsigns h10 areaRootpmmppmmppmmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 156) :=
    S.run_area hsigns h11 areaRootpmmppmmppmmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 168) :=
    S.run_area hsigns h12 areaRootpmmppmmppmmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 180) :=
    S.run_area hsigns h13 areaRootpmmppmmppmmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 192) :=
    S.run_area hsigns h14 areaRootpmmppmmppmmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 204) :=
    S.run_area hsigns h15 areaRootpmmppmmppmmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 216) :=
    S.run_area hsigns h16 areaRootpmmppmmppmmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 228) :=
    S.run_area hsigns h17 areaRootpmmppmmppmmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 240) :=
    S.run_area hsigns h18 areaRootpmmppmmppmmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 252) :=
    S.run_area hsigns h19 areaRootpmmppmmppmmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 264) :=
    S.run_area hsigns h20 areaRootpmmppmmppmmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 276) :=
    S.run_area hsigns h21 areaRootpmmppmmppmmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 288) :=
    S.run_area hsigns h22 areaRootpmmppmmppmmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 300) :=
    S.run_area hsigns h23 areaRootpmmppmmppmmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 312) :=
    S.run_area hsigns h24 areaRootpmmppmmppmmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 324) :=
    S.run_area hsigns h25 areaRootpmmppmmppmmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 336) :=
    S.run_area hsigns h26 areaRootpmmppmmppmmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 348) :=
    S.run_area hsigns h27 areaRootpmmppmmppmmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 360) :=
    S.run_area hsigns h28 areaRootpmmppmmppmmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 372) :=
    S.run_area hsigns h29 areaRootpmmppmmppmmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 384) :=
    S.run_area hsigns h30 areaRootpmmppmmppmmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 396) :=
    S.run_area hsigns h31 areaRootpmmppmmppmmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 408) :=
    S.run_area hsigns h32 areaRootpmmppmmppmmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 420) :=
    S.run_area hsigns h33 areaRootpmmppmmppmmmSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 432) :=
    S.run_area hsigns h34 areaRootpmmppmmppmmmSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 444) :=
    S.run_area hsigns h35 areaRootpmmppmmppmmmSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 456) :=
    S.run_area hsigns h36 areaRootpmmppmmppmmmSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 468) :=
    S.run_area hsigns h37 areaRootpmmppmmppmmmSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 480) :=
    S.run_area hsigns h38 areaRootpmmppmmppmmmSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 492) :=
    S.run_area hsigns h39 areaRootpmmppmmppmmmSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 504) :=
    S.run_area hsigns h40 areaRootpmmppmmppmmmSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 516) :=
    S.run_area hsigns h41 areaRootpmmppmmppmmmSlice42
  have h43 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 528) :=
    S.run_area hsigns h42 areaRootpmmppmmppmmmSlice43
  have h44 : RecordsHold A (recordsThrough seedsRootpmmppmmppmmm stepsRootpmmppmmppmmm 536) :=
    S.run_area hsigns h43 areaRootpmmppmmppmmmSlice44
  exact h44

def factorsRootpmmppmmppmmm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,1,2,true⟩,65,25,607,594,612,0,0⟩,[((8508690683/12500000000),[0,1]),((-9671190683/12500000000),[0,4]),((-9671190683/12500000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,9,false⟩,72,50,608,603,6,0,0⟩,[((-879439/1000000),[1,9]),((786439/1000000),[1,13]),((-879439/1000000),[8,13]),((879439/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,4),5,0,1,true⟩,73,616,585,8,0,128,166⟩,[((-227/1600),[0]),((-93/1000),[0,3]),((103460794397/125000000000),[0,4])]⟩,
   ⟨.barycentric ⟨⟨(0,3,4),5,0,2,false⟩,73,616,585,8,0,116,4⟩,[((-93/1000),[1]),((-227/1600),[1,2]),((103460794397/125000000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,6,4),7,0,4,true⟩,598,564,15,606,0,14,0⟩,[((93/1000),[3,7]),((-94191/125000),[3,9]),((-93/1000),[6]),((94191/125000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,622,37,601,26,24,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((148757/200000),[1,2]),((-167357/200000),[1,7]),((-167357/200000),[2,6]),((167357/200000),[7])]⟩,
   ⟨.endpoint (0,2,6) true 617,[((326749/1000000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (2,3,7) true 619,[((-346967/1000000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 39,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 37,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 50,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 45,[((-279/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,8) false 47,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 48,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,7,9) false 589,[((-11849/62500),[]),(1,[2,8]),((-1),[2,12]),((-1),[8,13]),((-1),[9]),(1,[9,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 56,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 60,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,9) true 614,[((-33557/100000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 25,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,4,9) true 32,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,9) true 582,[((-316169/1000000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 4,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,3,4) true 7,[((153/500),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,3,7) true 613,[((-58453/200000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 8,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,7) false 15,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,8) false 16,[((-347/500),[]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (0,4,5) false 585,[((-227/1600),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,4,6) false 14,[((-347/500),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 128,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 2,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 607,[((-18117/125000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,6,7) true 606,[((-305457/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,8) true 63,[((-93/1000),[]),(1,[4,7]),((-1),[4,11]),((-1),[5,6]),(1,[5,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,8,7) [5,6] false) true,[((-93/125),[]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,5,0) [6] true (.standard 0),(0,2,8),(2,5,8),(0,2,5),true,false,true,(2697/5000),71,45⟩,[((-5859/50000),[]),((597/5000),[1,5]),((399/2500),[1,11]),((-21/50),[4,11]),((21/50),[5,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,9,7) [6] true (.standard 0),(2,7,8),(2,8,9),(2,7,9),false,true,false,(2697/5000),49,121⟩,[((-99717669/500000000),[]),((-357411/500000),[1,9]),((227211/500000),[1,11]),((651/2500),[1,13]),((-87711/500000),[8,11]),((-2697/5000),[8,13]),((87711/500000),[9,10]),((2697/5000),[9,12]),((279/1000),[10,13]),((-279/1000),[11,12])]⟩]

def polynomialsRootpmmppmmppmmm : List Polynomial := factorsRootpmmppmmppmmm.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : ∀ p ∈ polynomialsRootpmmppmmppmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmmm_sound S hp) (signsRootpmmppmmppmmm_sound S hp) (recordsRootpmmppmmppmmm_sound S hp)
  decide +kernel

def midRootpmmppmmppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((154291/1000000),(121909/200000)),((41061/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmmm : Box := [((347/500),(822267/1000000)),((347/500),(833031/1000000)),((120171/250000),(373507/500000)),((420149/1000000),(319741/500000)),((108719/500000),(211731/500000)),((12149/62500),(495999/1000000)),((771283/1000000),(830353/1000000)),((37733/200000),(334787/1000000)),((262217/1000000),(8312/15625)),((224533/500000),(196493/250000)),((890903/1000000),1),((125769/500000),(443093/1000000)),((29057/250000),(335561/1000000)),((447523/500000),1)]

def cutsRootpmmppmmppmmm : List Cut := [
   ⟨21,1,true,(347/500)⟩,
   ⟨26,10,true,(366731/500000)⟩,
   ⟨22,2,false,(819989/1000000)⟩,
   ⟨22,3,false,(331349/500000)⟩,
   ⟨29,0,true,(347/500)⟩,
   ⟨8,1,false,(27181/31250)⟩,
   ⟨8,10,true,(846879/1000000)⟩,
   ⟨8,11,false,(129017/250000)⟩,
   ⟨19,0,false,(833031/1000000)⟩,
   ⟨19,3,true,(409631/1000000)⟩,
   ⟨19,12,false,(358777/1000000)⟩,
   ⟨19,13,true,(441573/500000)⟩,
   ⟨11,4,false,(509139/1000000)⟩,
   ⟨11,11,true,(176763/1000000)⟩,
   ⟨31,4,true,(86993/500000)⟩,
   ⟨18,5,false,(559477/1000000)⟩,
   ⟨6,7,false,(23541/50000)⟩,
   ⟨15,6,false,(855417/1000000)⟩,
   ⟨20,6,true,(440739/1000000)⟩,
   ⟨20,12,true,(107673/1000000)⟩,
   ⟨9,6,false,(831139/1000000)⟩,
   ⟨16,9,false,(20811/25000)⟩,
   ⟨7,8,false,(581511/1000000)⟩,
   ⟨32,9,true,(205709/500000)⟩,
   ⟨13,6,true,(121681/250000)⟩,
   ⟨10,8,false,(70819/125000)⟩,
   ⟨24,5,true,(173337/1000000)⟩,
   ⟨33,7,false,(430453/1000000)⟩,
   ⟨27,4,true,(212879/1000000)⟩,
   ⟨25,8,true,(261529/1000000)⟩,
   ⟨28,6,true,(771283/1000000)⟩,
   ⟨28,7,false,(334787/1000000)⟩,
   ⟨14,9,false,(196493/250000)⟩,
   ⟨23,9,true,(16521/40000)⟩,
   ⟨34,1,false,(833031/1000000)⟩,
   ⟨35,2,true,(478513/1000000)⟩,
   ⟨37,5,true,(2279/12500)⟩,
   ⟨36,9,true,(224533/500000)⟩,
   ⟨38,8,false,(5373/10000)⟩,
   ⟨0,5,false,(26001/50000)⟩,
   ⟨1,8,false,(8312/15625)⟩,
   ⟨2,4,true,(108719/500000)⟩,
   ⟨3,5,true,(12149/62500)⟩,
   ⟨4,8,true,(262217/1000000)⟩,
   ⟨5,6,false,(830353/1000000)⟩,
   ⟨22,2,false,(373507/500000)⟩,
   ⟨22,3,false,(319741/500000)⟩,
   ⟨30,12,true,(2791/25000)⟩,
   ⟨8,2,true,(120171/250000)⟩,
   ⟨8,10,true,(890903/1000000)⟩,
   ⟨8,11,false,(443093/1000000)⟩,
   ⟨17,12,true,(29057/250000)⟩,
   ⟨19,0,false,(822267/1000000)⟩,
   ⟨19,3,true,(420149/1000000)⟩,
   ⟨19,12,false,(335561/1000000)⟩,
   ⟨19,13,true,(447523/500000)⟩,
   ⟨11,4,false,(211731/500000)⟩,
   ⟨11,11,true,(125769/500000)⟩,
   ⟨18,5,false,(495999/1000000)⟩]

theorem midRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : midRootpmmppmmppmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : boxRootpmmppmmppmmm.Holds x := by
  have hb := midRootpmmppmmppmmm_sound S hp
  have hf := factorsRootpmmppmmppmmm_sound S hp
  have b0 : Box.Holds [((347/500),(833031/1000000)),((347/500),(27181/31250)),((461749/1000000),(819989/1000000)),((409631/1000000),(331349/500000)),((212879/1000000),(509139/1000000)),((173337/1000000),(559477/1000000)),((771283/1000000),(831139/1000000)),((37733/200000),(334787/1000000)),((261529/1000000),(70819/125000)),((205709/500000),(20811/25000)),((846879/1000000),1),((176763/1000000),(129017/250000)),((107673/1000000),(358777/1000000)),((441573/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(822267/1000000)),((347/500),(833031/1000000)),((120171/250000),(373507/500000)),((420149/1000000),(319741/500000)),((108719/500000),(211731/500000)),((12149/62500),(495999/1000000)),((771283/1000000),(830353/1000000)),((37733/200000),(334787/1000000)),((262217/1000000),(8312/15625)),((224533/500000),(196493/250000)),((890903/1000000),1),((125769/500000),(443093/1000000)),((29057/250000),(335561/1000000)),((447523/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmmppmmm.drop 32).take 27) (by decide +kernel)
  exact b1

theorem terminalRootpmmppmmppmmm_checked : emptyBox polynomialsRootpmmppmmppmmm[12]! boxRootpmmppmmppmmm = true := by decide +kernel

theorem caseRootpmmppmmppmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmmm) : False :=
  by
  apply emptyBox_sound terminalRootpmmppmmppmmm_checked (boxRootpmmppmmppmmm_sound S hp)
  apply factorsRootpmmppmmppmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmppmmppmmm) (n := 12) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
