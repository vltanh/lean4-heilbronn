module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmpm

/-! Exact signed and affine deductions for rootppppmppmmpmp. -/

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

def pathRootppppmppmmpmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false,Bracket.fact (6,7,8) true]

def inputRootppppmppmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : inputRootppppmppmmpmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))) (boxRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmpmp : List SignStep := [
   .box (0,6,9) true (-7081759601/500000000000),
   .box (0,7,8) false (-8580604269/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (12843022311/500000000000),
   .box (4,5,8) true (3731782801/50000000000),
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (9,6,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (33385134159/50000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmmpmp : List SFact := conclusions (initial ++ pathRootppppmppmmpmp) traceRootppppmppmmpmp

theorem signsRootppppmppmmpmp_checked :
    replaySigns inputRootppppmppmmpmp (initial ++ pathRootppppmppmmpmp) traceRootppppmppmmpmp = some tableRootppppmppmmpmp := by decide +kernel

theorem signsRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : AllHold (SFact.Holds V) tableRootppppmppmmpmp :=
  S.stage_signs hp (inputRootppppmppmmpmp_sound S hp) signsRootppppmppmmpmp_checked

def seedsRootppppmppmmpmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(40807379171/200000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(148231/500000)⟩ 0,(148231/500000)),
   (.ancestor ⟨17,true,(147941/1000000)⟩ 1,(147941/1000000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 2,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 3,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 4,(374863/1000000)),
   (.floor (0,4,8) false,(930015323/3125000000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 5,(428087/1000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(4876933549/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(34663/250000)⟩ 6,(34663/250000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(169219/1000000)⟩ 7,(169219/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(19649/62500)⟩ 8,(19649/62500)),
   (.ancestor ⟨146,true,(298841/1000000)⟩ 9,(298841/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨156,true,(55231/500000)⟩ 10,(55231/500000)),
   (.ancestor ⟨157,true,(2006/15625)⟩ 11,(2006/15625)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 12,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(4167/40000)⟩ 13,(4167/40000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.ancestor ⟨178,true,(130411/1000000)⟩ 14,(130411/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(761/2500)⟩ 15,(761/2500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 16,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨467,true,(47373/500000)⟩ 17,(47373/500000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 18,(12089/15625)),
   (.ancestor ⟨16,false,(188057/250000)⟩ 19,(188057/250000)),
   (.cap (0,2,6) true .box,(560337197167/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,4) true .box,(42815099/50000000)),
   (.ancestor ⟨37,false,(742041/1000000)⟩ 20,(742041/1000000)),
   (.cap (0,4,8) false .box,(191830149507/200000000000)),
   (.cap (0,6,8) false .box,(149659486303/250000000000)),
   (.cap (0,7,8) false .box,(834705271127/1000000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 21,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨126,false,(509311/1000000)⟩ 22,(509311/1000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨135,false,(2168/3125)⟩ 23,(2168/3125)),
   (.cap (1,4,6) false .box,(8414133013/12500000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,4) true .box,(609845283897/1000000000000)),
   (.ancestor ⟨235,false,(674361/1000000)⟩ 24,(674361/1000000)),
   (.ancestor ⟨237,false,(148591/250000)⟩ 25,(148591/250000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.ancestor ⟨347,false,(423169/1000000)⟩ 26,(423169/1000000)),
   (.cap (3,4,8) true .box,(63699064753/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (3,7,8) true .box,(56976656323/100000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmmpmp : Array Endpoint := #[
   ⟨16,true,(148231/500000)⟩,
   ⟨17,true,(147941/1000000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨127,true,(34663/250000)⟩,
   ⟨135,true,(169219/1000000)⟩,
   ⟨145,true,(19649/62500)⟩,
   ⟨146,true,(298841/1000000)⟩,
   ⟨156,true,(55231/500000)⟩,
   ⟨157,true,(2006/15625)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨167,true,(4167/40000)⟩,
   ⟨178,true,(130411/1000000)⟩,
   ⟨235,true,(761/2500)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨467,true,(47373/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨16,false,(188057/250000)⟩,
   ⟨37,false,(742041/1000000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨126,false,(509311/1000000)⟩,
   ⟨135,false,(2168/3125)⟩,
   ⟨235,false,(674361/1000000)⟩,
   ⟨237,false,(148591/250000)⟩,
   ⟨347,false,(423169/1000000)⟩]

theorem seedsRootppppmppmmpmp_checked :
    (seedsRootppppmppmmpmp.all (fun (b,v) => b.check inputRootppppmppmmpmp tableRootppppmppmmpmp ancestorsRootppppmppmmpmp v)) = true := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue0 :
    recordAt recordsRootppppmppmmpm 108 = (⟨16,true,(148231/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue1 :
    recordAt recordsRootppppmppmmpm 85 = (⟨17,true,(147941/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue2 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue3 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue4 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue5 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue6 :
    recordAt recordsRootppppmppmmpm 105 = (⟨127,true,(34663/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue7 :
    recordAt recordsRootppppmppmmpm 113 = (⟨135,true,(169219/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue8 :
    recordAt recordsRootppppmppmmpm 109 = (⟨145,true,(19649/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue9 :
    recordAt recordsRootppppmppmmpm 102 = (⟨146,true,(298841/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue10 :
    recordAt recordsRootppppmppmmpm 104 = (⟨156,true,(55231/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue11 :
    recordAt recordsRootppppmppmmpm 106 = (⟨157,true,(2006/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue12 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue13 :
    recordAt recordsRootppppmppmmpm 116 = (⟨167,true,(4167/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue14 :
    recordAt recordsRootppppmppmmpm 137 = (⟨178,true,(130411/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue15 :
    recordAt recordsRootppppmppmmpm 138 = (⟨235,true,(761/2500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue16 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue17 :
    recordAt recordsRootppppmppmmpm 130 = (⟨467,true,(47373/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue18 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue19 :
    recordAt recordsRootppppmppmmpm 75 = (⟨16,false,(188057/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue20 :
    recordAt recordsRootppppmppmmpm 76 = (⟨37,false,(742041/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue21 :
    recordAt recordsRootppppmppmmpm 54 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue22 :
    recordAt recordsRootppppmppmmpm 56 = (⟨126,false,(509311/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue23 :
    recordAt recordsRootppppmppmmpm 58 = (⟨135,false,(2168/3125)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue24 :
    recordAt recordsRootppppmppmmpm 64 = (⟨235,false,(674361/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue25 :
    recordAt recordsRootppppmppmmpm 77 = (⟨237,false,(148591/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmpValue26 :
    recordAt recordsRootppppmppmmpm 67 = (⟨347,false,(423169/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : RecordsHold A ancestorsRootppppmppmmpmp := by
  intro i hi
  have h : i < 27 := hi
  interval_cases i
  · change (⟨16,true,(148231/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue0 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 108)
  · change (⟨17,true,(147941/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue1 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 85)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 141)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 121)
  · change (⟨127,true,(34663/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue6 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 105)
  · change (⟨135,true,(169219/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue7 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 113)
  · change (⟨145,true,(19649/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue8 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 109)
  · change (⟨146,true,(298841/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue9 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 102)
  · change (⟨156,true,(55231/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue10 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 104)
  · change (⟨157,true,(2006/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue11 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 106)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 131)
  · change (⟨167,true,(4167/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue13 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 116)
  · change (⟨178,true,(130411/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue14 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 137)
  · change (⟨235,true,(761/2500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue15 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 138)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 136)
  · change (⟨467,true,(47373/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue17 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 130)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue18 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 120)
  · change (⟨16,false,(188057/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue19 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 75)
  · change (⟨37,false,(742041/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue20 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 76)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue21 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 54)
  · change (⟨126,false,(509311/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue22 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 56)
  · change (⟨135,false,(2168/3125)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue23 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 58)
  · change (⟨235,false,(674361/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue24 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 64)
  · change (⟨237,false,(148591/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue25 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 77)
  · change (⟨347,false,(423169/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmpValue26 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmp) (by decide +kernel) hp)) 67)

def stepsRootppppmppmmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [82,47,53],⟨367,false,(383767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,37,17,68],⟨245,true,(18027/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 4 8)) [9,33,40,4,11,26,65],⟨126,true,(106703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 7 8)) [32,39,53,16,34,38,77],⟨168,true,(97859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,25,38,18,44,78],⟨136,true,(95861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,47,8,88,1,43,68],⟨68,true,(125533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,53,24,90,5,47,64],⟨168,true,(50237/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,56,13,35,6,52,74],⟨79,true,(799/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [60,28,14,3,59,73],⟨145,false,(665609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [68,38,89,87,57,58],⟨16,false,(752181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,true⟩) [71,45,27,24,58,63],⟨37,false,(741869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,3,true⟩) [71,45,27,24,68,75],⟨237,false,(296979/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,37,86],⟨257,true,(138597/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [93,49,29,27,89,44,46],⟨367,true,(93399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,7,false⟩) [96,98,42,38,62,95],⟨67,false,(637211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,2,false⟩) [82,53,47,98,16,19,20],⟨126,true,(29813/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,98,23,29,30],⟨156,true,(132499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,98,37,97,41],⟨256,true,(33737/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [82,53,47,98,79,80],⟨346,false,(103077/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [83,55,48,47,8,11,12],⟨26,true,(137357/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,4,9,true⟩) [83,55,48,47,81,84],⟨469,false,(594283/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [105,54,52,50,17,100,21],⟨127,true,(5931/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,50,25,101,31],⟨157,true,(5353/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [105,54,52,50,103,81],⟨347,false,(411957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [84,56,52,51,2,6,7],⟨17,true,(2963/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,107],⟨145,true,(12793/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,102,46],⟨235,true,(80237/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,110,18,22,69],⟨135,true,(171637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,111,17,68],⟨245,true,(7569/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,110,38,18,44,78],⟨136,true,(19303/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [16,49,111,27,18,45,72],⟨247,true,(53941/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,47,8,91,1,43,68],⟨68,true,(63053/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,53,24,116,109,47,95],⟨168,true,(20119/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [94,101,14,3,59,73],⟨145,false,(332801/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [68,38,114,100,57,58],⟨16,false,(188021/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,111,113],⟨257,true,(14249/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [118,49,107,27,114,44,46],⟨367,true,(93491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [76,46,102,38,115,45,49],⟨467,true,(23763/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,2,false⟩) [82,53,47,121,16,106,20],⟨126,true,(30127/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,121,112,107,30],⟨156,true,(66891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,121,111,120,41],⟨256,true,(34571/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [82,53,47,121,108,80],⟨346,false,(205239/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [105,54,52,122,17,123,21],⟨127,true,(148521/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,122,110,124,31],⟨157,true,(67439/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [105,54,52,122,126,81],⟨347,false,(411671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,128],⟨145,true,(160439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,125,46],⟨235,true,(81071/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,130,18,22,69],⟨135,true,(34421/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,131,17,68],⟨245,true,(19103/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,130,38,18,44,78],⟨136,true,(48321/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [16,49,131,27,18,45,72],⟨247,true,(108329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,47,8,117,1,43,68],⟨68,true,(31533/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,53,24,136,109,47,95],⟨168,true,(50299/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [57,18,10,3,136,137,43],⟨568,true,(19579/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [119,124,14,3,59,73],⟨145,false,(166397/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [68,38,134,123,57,58],⟨16,false,(376033/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,131,133],⟨257,true,(5731/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [139,49,128,27,134,44,46],⟨367,true,(23377/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [76,46,125,38,135,45,49],⟨467,true,(95113/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,2,false⟩) [82,53,47,142,16,127,20],⟨126,true,(6027/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,142,132,128,30],⟨156,true,(13403/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,142,131,141,41],⟨256,true,(138957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,3,4,true⟩) [82,53,47,142,129,80],⟨346,false,(6413/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,2,false⟩) [105,54,52,143,17,144,21],⟨127,true,(148527/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,143,130,145,31],⟨157,true,(135081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,4,true⟩) [105,54,52,143,147,81],⟨347,false,(25729/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,149],⟨145,true,(321081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,146,46],⟨235,true,(324957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,8) 6)) [46,47,138],⟨358,true,(56779/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,151,18,22,69],⟨135,true,(34439/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,152,17,68],⟨245,true,(95697/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,151,38,18,44,78],⟨136,true,(48333/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [16,49,152,27,18,45,72],⟨247,true,(108419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 1 2 3 4)) [36,30,22,41,17,153,68],⟨458,true,(105223/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [140,145,14,3,59,73],⟨145,false,(332793/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [140,145,14,3,92,35,54],⟨579,true,(3769/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [68,38,156,144,57,58],⟨16,false,(376031/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,152,155],⟨257,true,(143433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [159,49,149,27,156,44,46],⟨367,true,(11689/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [76,46,146,38,157,45,49],⟨467,true,(47563/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,2,false⟩) [82,53,47,163,16,148,20],⟨126,true,(37669/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,163,154,149,30],⟨156,true,(67039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,163,152,162,41],⟨256,true,(139093/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,164,151,166,31],⟨157,true,(1689/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,168],⟨145,true,(2007/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,167,46],⟨235,true,(325093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [52,49,160],⟨459,true,(11209/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,169,18,22,69],⟨135,true,(43053/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,170,17,68],⟨245,true,(47867/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,169,38,18,44,78],⟨136,true,(96671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [16,49,170,27,18,45,72],⟨247,true,(54219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [161,166,14,3,59,73],⟨145,false,(133117/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [68,38,174,165,57,58],⟨16,false,(752061/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,170,173],⟨257,true,(28693/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [76,46,167,38,175,45,49],⟨467,true,(95129/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,163,172,168,30],⟨156,true,(134087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,163,170,178,41],⟨256,true,(1739/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [105,54,52,179,9,104,12],⟨27,true,(109683/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,179,169,180,31],⟨157,true,(16891/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [177,3,14],⟨156,false,(566061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,183],⟨145,true,(40141/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,181,46],⟨235,true,(1016/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [52,179,54],⟨469,true,(281129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,185,18,22,69],⟨135,true,(21527/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,186,17,68],⟨245,true,(95741/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 2 4 5)) [17,46,185,38,18,44,78],⟨136,true,(3021/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,186,189],⟨257,true,(8967/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [176,49,183,27,190,44,46],⟨367,true,(93513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,192,188,183,30],⟨156,true,(134089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,192,186,191,41],⟨256,true,(69563/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [105,54,52,179,185,193,31],⟨157,true,(13513/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,27,195],⟨145,true,(32113/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,194,46],⟨235,true,(162563/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [192,47,53],⟨378,true,(279513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,196,18,22,69],⟨135,true,(172217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [36,18,197,17,68],⟨245,true,(95743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 4 5 8)) [196,198,158,24,30,45,74],⟨357,true,(17923/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [71,45,27,24,18,197,200],⟨257,true,(143473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [82,53,47,192,199,195,30],⟨156,true,(13409/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,2,5,true⟩) [82,53,47,192,197,202,41],⟨256,true,(139127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [203,3,14],⟨16,true,(32009/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [38,204,46],⟨235,true,(325127/1000000)⟩⟩]

def recordsRootppppmppmmpmp : Array Endpoint := recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 122

theorem recordsRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : RecordsHold A recordsRootppppmppmmpmp := by
  have hsigns := signsRootppppmppmmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmpmp_sound S hp) (ancestorsRootppppmppmmpmp_sound S hp) seedsRootppppmppmmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmppmmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmppmmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmppmmpmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmppmmpmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmppmmpmp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppppmppmmpmp stepsRootppppmppmmpmp 122) :=
    S.run_area hsigns h4 (ss := (stepsRootppppmppmmpmp.drop 120).take 2) (by decide +kernel)
  exact h5

def factorsRootppppmppmmpmp : List PhysicalFactor := [
   ⟨.endpoint (1,4,8) false 74,[((5270749661/6250000000),[]),((-1),[0,3]),(1,[0,10]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 39,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,5) true 206,[((-325127/1000000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 38,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,8) false 40,[((-60101/500000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,6,8) false 43,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 198,[((-279513/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,7) false 201,[((-17923/125000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,6) true 46,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 47,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,9) false 52,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 49,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,9) false 171,[((-11209/40000),[]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[4,13]),(1,[5,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) false 179,[((-95129/1000000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 187,[((-281129/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,7) true 24,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 27,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,5) false 196,[((-32113/100000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,9) true 35,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,8) true 11,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,1,9) false 7,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,6) false 14,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (6,7,8) true 53,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 54,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 55,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (4,7,5,6,3) true false (.original (.scalar 150)),[((-76417/125000),[]),((76417/125000),[2,3]),((25729/62500),[2,6]),((-1023/1000),[2,8]),((-76417/125000),[3,7]),((76417/125000),[6]),((-1023/1000),[6,9]),((-25729/62500),[7]),((1023/1000),[7,8]),((1023/1000),[9])]⟩,
   ⟨.pentagon (2,6,7,9,1) true false (.original (.scalar 70)),[((513689/1000000),[0,1]),((-1023/1000),[0,6]),((509311/1000000),[0,12]),((-513689/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.pentagon (5,6,3,7,1) true false (.original (.scalar 184)),[((456939/1000000),[0,4]),((-1023/1000),[0,6]),((566061/1000000),[0,8]),((-456939/1000000),[4,9]),((456939/1000000),[5,8]),((1023/1000),[6,9]),((-1023/1000),[7,8])]⟩,
   ⟨.pentagon (7,1,5,6,3) true true (.original (.scalar 85)),[((639233/1000000),[0]),((-1023/1000),[0,6]),((383767/1000000),[0,8]),((639233/1000000),[2,8]),((1023/1000),[6,9]),((-1023/1000),[7,8]),((-639233/1000000),[9])]⟩,
   ⟨.pentagon (2,6,7,1,0) true false (.original (.scalar 61)),[((-462662802833/1000000000000),[0,1]),((1023/1000),[0,6])]⟩,
   ⟨.pentagon (7,9,1,0,8) true true (.original (.scalar 67)),[((188294728873/1000000000000),[8,11]),((834705271127/1000000000000),[8,13]),((-188294728873/1000000000000),[9,10]),((-834705271127/1000000000000),[9,12]),((188294728873/1000000000000),[10,13]),((-188294728873/1000000000000),[11,12])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,7,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,9]),((-1),[8]),(1,[8,11]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6,7] false) true,[((32/125),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,7,5,8) [6] false) true,[((-449/1000),[]),((-1),[2,8]),(1,[2,10]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,177⟩,[((-209825019/1000000000),[]),((-270939/1000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),99,205⟩,[((-20396486899/100000000000),[]),((-385789/1000000),[0,6]),((1023/1000),[0,8]),((32009/100000),[6,9]),((-32009/100000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,7) true,(0,2,7),(0,6,7),(0,2,6),true,true,true,(1023/1000),182,99⟩,[((-69891214113/500000000000),[]),((1023/1000),[1,7]),((-385789/1000000),[1,9]),((109683/500000),[6,9]),((-109683/500000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (8,6,7,9,0) true,(0,6,8),(0,8,9),(6,8,9),false,true,false,(1023/1000),66,15⟩,[((-64067280512992361/250000000000000000),[]),((-428087/1000000),[6,11]),((1023/1000),[6,13]),((428087/1000000),[7,10]),((-1023/1000),[7,12]),((-106090513697/250000000000),[10,13]),((106090513697/250000000000),[11,12])]⟩]

def polynomialsRootppppmppmmpmp : List Polynomial := factorsRootppppmppmmpmp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : ∀ p ∈ polynomialsRootppppmppmmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmpmp_sound S hp) (signsRootppppmppmmpmp_sound S hp) (recordsRootppppmppmmpmp_sound S hp)
  decide +kernel

def midRootppppmppmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmpmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((394053/1000000),(10993/12500)),((10571/100000),(9242/15625)),((2198/15625),(297739/500000)),((219151/500000),(171459/200000)),((261073/1000000),(318329/500000)),((141901/500000),(638877/1000000)),((8147/15625),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

def cutsRootppppmppmmpmp : List Cut := [
   ⟨16,3,true,(193433/500000)⟩,
   ⟨18,7,false,(318329/500000)⟩,
   ⟨10,8,false,(638877/1000000)⟩,
   ⟨19,9,true,(8147/15625)⟩,
   ⟨21,5,false,(598783/1000000)⟩,
   ⟨4,4,false,(147983/250000)⟩,
   ⟨28,6,true,(398559/1000000)⟩,
   ⟨38,11,false,(471551/1000000)⟩,
   ⟨43,11,false,(17831/62500)⟩,
   ⟨43,12,false,(57053/200000)⟩,
   ⟨45,7,true,(231599/1000000)⟩,
   ⟨46,8,true,(55503/200000)⟩,
   ⟨47,7,true,(260647/1000000)⟩,
   ⟨48,6,true,(219151/500000)⟩,
   ⟨16,3,true,(392447/1000000)⟩,
   ⟨21,5,false,(595539/1000000)⟩,
   ⟨4,4,false,(9242/15625)⟩,
   ⟨25,5,true,(7031/50000)⟩,
   ⟨46,8,true,(56751/200000)⟩,
   ⟨47,7,true,(261073/1000000)⟩,
   ⟨16,3,true,(394031/1000000)⟩,
   ⟨21,5,false,(297739/500000)⟩,
   ⟨25,5,true,(2198/15625)⟩,
   ⟨46,8,true,(141901/500000)⟩,
   ⟨16,3,true,(394053/1000000)⟩]

theorem midRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : midRootppppmppmmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : boxRootppppmppmmpmp.Holds x := by
  have hb := midRootppppmppmmpmp_sound S hp
  have hf := factorsRootppppmppmmpmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((394053/1000000),(10993/12500)),((10571/100000),(9242/15625)),((2198/15625),(297739/500000)),((219151/500000),(171459/200000)),((261073/1000000),(318329/500000)),((141901/500000),(638877/1000000)),((8147/15625),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmpmp.drop 0).take 25) (by decide +kernel)
  exact b0

def combinationRootppppmppmmpmp : Combination := ⟨[.coordinate 11 true,.physical 30,.coordinate 13 true,.coordinate 9 false,.coordinate 0 true,.coordinate 1 false,.physical 31,.coordinate 3 false,.coordinate 7 false,.coordinate 10 false,.coordinate 2 true,.coordinate 12 true,.coordinate 0 false,.physical 29,.coordinate 3 true,.coordinate 6 false,.coordinate 13 false,.coordinate 6 true,.coordinate 7 true,.coordinate 2 false,.coordinate 8 false,.coordinate 8 true,.coordinate 9 true,.coordinate 10 true,.coordinate 11 false,.coordinate 12 false,.physical 23,.physical 24,.physical 3,.coordinate 1 true,.physical 6,.physical 0,.physical 7,.physical 13,.physical 9,.physical 5,.physical 10,.coordinate 4 true,.physical 8,.physical 14,.physical 22,.physical 20,.physical 12,.physical 27,.physical 19,.physical 17,.physical 15,.physical 26,.coordinate 4 false,.physical 28,.physical 11,.physical 39,.physical 40,.physical 41,.physical 42,.physical 43,.physical 44,.physical 1,.physical 2,.physical 36,.physical 37,.physical 33,.physical 34,.physical 35,.physical 32],
   [(42,[0,1]),
    (7,[1,2]),
    (12,[1,3]),
    (1,[4,5,6]),
    (4,[4,7,8]),
    (1,[1,4,9]),
    (27,[10,11,12]),
    (9,[8,10,11]),
    (26,[6,10,13]),
    (1,[14,15,16]),
    (16,[0,1,17]),
    (6,[11,12,17]),
    (2,[6,7,17]),
    (2,[1,3,17]),
    (2,[6,13,17]),
    (2,[1,6,17]),
    (3,[11,12,18]),
    (3,[3,11,18]),
    (14,[2,9,18]),
    (14,[2,13,18]),
    (1,[9,18,19]),
    (1,[13,18,19]),
    (1,[9,18,20]),
    (3,[3,13,18]),
    (1,[0,15,21]),
    (1,[0,6,21]),
    (14,[0,1,21]),
    (4,[12,15,21]),
    (3,[8,13,21]),
    (15,[6,16,21]),
    (31,[11,12,22]),
    (14,[2,13,22]),
    (7,[13,19,22]),
    (3,[15,16,22]),
    (1,[8,13,22]),
    (22,[6,13,22]),
    (30,[11,12,23]),
    (1,[2,16,23]),
    (13,[0,11,20]),
    (20,[0,3,11]),
    (26,[0,6,11]),
    (19,[0,2,5]),
    (14,[0,2,9]),
    (24,[0,5,12]),
    (4,[0,5,19]),
    (6,[0,5,7]),
    (1,[0,5,8]),
    (14,[0,5,9]),
    (49,[11,12,12]),
    (12,[7,11,12]),
    (4,[11,12,16]),
    (13,[3,9,11]),
    (3,[2,7,12]),
    (12,[2,12,13]),
    (1,[2,5,7]),
    (4,[2,7,16]),
    (2,[2,13,20]),
    (20,[2,3,9]),
    (1,[1,2,9]),
    (14,[2,13,24]),
    (2,[12,12,15]),
    (1,[7,12,15]),
    (15,[3,9,12]),
    (14,[6,12,13]),
    (1,[3,5,7]),
    (2,[3,5,9]),
    (5,[15,16,19]),
    (4,[13,19,20]),
    (1,[3,9,19]),
    (29,[13,19,24]),
    (4,[1,19,25]),
    (6,[6,7,25]),
    (2,[1,6,7]),
    (4,[15,16,16]),
    (6,[8,13,25]),
    (7,[1,8,25]),
    (4,[3,13,25]),
    (1,[1,3,25]),
    (12,[13,24,25]),
    (3,[6,13,24]),
    (5,[6,13,25]),
    (27,[6,13,16]),
    (27,[26]),
    (24,[10,26]),
    (16,[17,26]),
    (14,[18,26]),
    (17,[21,26]),
    (18,[22,26]),
    (49,[12,26]),
    (1,[5,26]),
    (5,[7,26]),
    (14,[9,26]),
    (14,[24,26]),
    (12,[25,26]),
    (13,[16,26]),
    (6,[27]),
    (24,[10,27]),
    (10,[14,27]),
    (12,[21,27]),
    (44,[22,27]),
    (49,[12,27]),
    (4,[9,27]),
    (100,[24,27]),
    (4,[16,27]),
    (1,[28,29]),
    (7,[2,28]),
    (10,[19,28]),
    (1,[8,28]),
    (1,[20,28]),
    (16,[6,28]),
    (18,[6,30]),
    (1,[1,31]),
    (11,[32]),
    (12,[22,32]),
    (34,[2,32]),
    (16,[24,32]),
    (1,[25,32]),
    (11,[22,33]),
    (1,[9,33]),
    (16,[24,33]),
    (6,[16,34]),
    (29,[22,35]),
    (2,[12,35]),
    (1,[9,35]),
    (16,[24,35]),
    (20,[16,35]),
    (1,[36,37]),
    (1,[15,36]),
    (1,[13,38]),
    (5,[1,38]),
    (23,[8,39]),
    (3,[16,39]),
    (1,[13,39]),
    (7,[1,39]),
    (12,[40]),
    (10,[18,40]),
    (23,[23,40]),
    (1,[19,40]),
    (19,[3,40]),
    (20,[41]),
    (1,[4,41]),
    (8,[10,41]),
    (5,[17,41]),
    (19,[22,41]),
    (1,[23,41]),
    (7,[8,41]),
    (22,[25,41]),
    (10,[16,41]),
    (4,[14,42]),
    (1,[23,42]),
    (6,[20,42]),
    (28,[43]),
    (9,[10,43]),
    (6,[14,43]),
    (19,[22,43]),
    (2,[23,43]),
    (42,[24,43]),
    (4,[16,43]),
    (1,[14,44]),
    (5,[18,44]),
    (23,[23,44]),
    (8,[2,44]),
    (1,[15,44]),
    (8,[3,45]),
    (1,[46]),
    (3,[15,46]),
    (13,[47]),
    (32,[10,47]),
    (36,[2,47]),
    (1,[5,47]),
    (1,[47,48]),
    (27,[3,47]),
    (1,[9,47]),
    (1,[25,47]),
    (16,[3,49]),
    (2,[15,50]),
    (7,[17,51]),
    (12,[23,51]),
    (5,[7,51]),
    (1,[48,51]),
    (13,[8,51]),
    (31,[20,51]),
    (5,[13,51]),
    (3,[20,52]),
    (30,[0,53]),
    (14,[2,53]),
    (1,[15,53]),
    (45,[8,53]),
    (3,[17,54]),
    (27,[22,54]),
    (1,[23,54]),
    (6,[2,54]),
    (16,[12,54]),
    (42,[8,54]),
    (10,[25,54]),
    (26,[10,55]),
    (12,[14,55]),
    (56,[18,55]),
    (24,[21,55]),
    (2,[15,55]),
    (6,[3,55]),
    (14,[24,55]),
    (1,[16,55]),
    (1,[15,56]),
    (3,[13,57]),
    (4,[1,57]),
    (1,[21,58]),
    (39,[2,58]),
    (7,[19,58]),
    (3,[8,58]),
    (22,[3,58]),
    (14,[24,58]),
    (13,[6,58]),
    (2,[1,59]),
    (4,[1,60]),
    (15,[0,61]),
    (1,[11,62]),
    (2,[1,63]),
    (5,[37,64])]⟩

theorem terminalRootppppmppmmpmp_checked : combinationRootppppmppmmpmp.check polynomialsRootppppmppmmpmp boxRootppppmppmmpmp = true := by decide +kernel

theorem caseRootppppmppmmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmp) : False :=
  Combination.false_of_check (boxRootppppmppmmpmp_sound S hp) (factorsRootppppmppmmpmp_sound S hp) terminalRootppppmppmmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
