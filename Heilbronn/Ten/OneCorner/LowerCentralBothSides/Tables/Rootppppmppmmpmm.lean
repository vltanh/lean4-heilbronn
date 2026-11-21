module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmmpm

/-! Exact signed and affine deductions for rootppppmppmmpmm. -/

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

def pathRootppppmppmmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false,Bracket.fact (6,7,8) false]

def inputRootppppmppmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : inputRootppppmppmmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))) (boxRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmmpmm : List SignStep := [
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
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,4,7,8⟩ (Bracket.fact (6,4,8) false)]

def tableRootppppmppmmpmm : List SFact := conclusions (initial ++ pathRootppppmppmmpmm) traceRootppppmppmmpmm

theorem signsRootppppmppmmpmm_checked :
    replaySigns inputRootppppmppmmpmm (initial ++ pathRootppppmppmmpmm) traceRootppppmppmmpmm = some tableRootppppmppmmpmm := by decide +kernel

theorem signsRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : AllHold (SFact.Holds V) tableRootppppmppmmpmm :=
  S.stage_signs hp (inputRootppppmppmmpmm_sound S hp) signsRootppppmppmmpmm_checked

def seedsRootppppmppmmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(40807379171/200000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.ancestor ⟨67,true,(31763/250000)⟩ 3,(31763/250000)),
   (.ancestor ⟨68,true,(12447/100000)⟩ 4,(12447/100000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(4876933549/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(169219/1000000)⟩ 5,(169219/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(19649/62500)⟩ 6,(19649/62500)),
   (.ancestor ⟨146,true,(298841/1000000)⟩ 7,(298841/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(55231/500000)⟩ 8,(55231/500000)),
   (.ancestor ⟨157,true,(2006/15625)⟩ 9,(2006/15625)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 10,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(4167/40000)⟩ 11,(4167/40000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.ancestor ⟨235,true,(761/2500)⟩ 12,(761/2500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨358,true,(141391/500000)⟩ 13,(141391/500000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨456,true,(28567/250000)⟩ 14,(28567/250000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨568,true,(48391/500000)⟩ 15,(48391/500000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 16,(12089/15625)),
   (.cap (0,1,5) false .box,(3385195513/6250000000)),
   (.ancestor ⟨16,false,(188057/250000)⟩ 17,(188057/250000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,6) true .box,(560337197167/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,4,8) false .box,(191830149507/200000000000)),
   (.cap (0,7,8) false .box,(834705271127/1000000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 18,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.ancestor ⟨135,false,(2168/3125)⟩ 19,(2168/3125)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.ancestor ⟨145,false,(670273/1000000)⟩ 20,(670273/1000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.ancestor ⟨178,false,(148003/250000)⟩ 21,(148003/250000)),
   (.cap (2,3,4) true .box,(609845283897/1000000000000)),
   (.ancestor ⟨247,false,(277909/500000)⟩ 22,(277909/500000)),
   (.cap (2,7,8) false .box,(143641137579/250000000000)),
   (.cap (3,5,8) true .box,(6921894029/10000000000)),
   (.cap (4,5,8) true .box,(79594800719/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmppmmpmm : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨67,true,(31763/250000)⟩,
   ⟨68,true,(12447/100000)⟩,
   ⟨135,true,(169219/1000000)⟩,
   ⟨145,true,(19649/62500)⟩,
   ⟨146,true,(298841/1000000)⟩,
   ⟨156,true,(55231/500000)⟩,
   ⟨157,true,(2006/15625)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨167,true,(4167/40000)⟩,
   ⟨235,true,(761/2500)⟩,
   ⟨358,true,(141391/500000)⟩,
   ⟨456,true,(28567/250000)⟩,
   ⟨568,true,(48391/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨16,false,(188057/250000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨135,false,(2168/3125)⟩,
   ⟨145,false,(670273/1000000)⟩,
   ⟨178,false,(148003/250000)⟩,
   ⟨247,false,(277909/500000)⟩]

theorem seedsRootppppmppmmpmm_checked :
    (seedsRootppppmppmmpmm.all (fun (b,v) => b.check inputRootppppmppmmpmm tableRootppppmppmmpmm ancestorsRootppppmppmmpmm v)) = true := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue3 :
    recordAt recordsRootppppmppmmpm 122 = (⟨67,true,(31763/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue4 :
    recordAt recordsRootppppmppmmpm 72 = (⟨68,true,(12447/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue5 :
    recordAt recordsRootppppmppmmpm 113 = (⟨135,true,(169219/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue6 :
    recordAt recordsRootppppmppmmpm 109 = (⟨145,true,(19649/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue7 :
    recordAt recordsRootppppmppmmpm 102 = (⟨146,true,(298841/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue8 :
    recordAt recordsRootppppmppmmpm 104 = (⟨156,true,(55231/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue9 :
    recordAt recordsRootppppmppmmpm 106 = (⟨157,true,(2006/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue10 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue11 :
    recordAt recordsRootppppmppmmpm 116 = (⟨167,true,(4167/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue12 :
    recordAt recordsRootppppmppmmpm 138 = (⟨235,true,(761/2500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue13 :
    recordAt recordsRootppppmppmmpm 90 = (⟨358,true,(141391/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue14 :
    recordAt recordsRootppppmppmmpm 135 = (⟨456,true,(28567/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue15 :
    recordAt recordsRootppppmppmmpm 74 = (⟨568,true,(48391/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue16 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue17 :
    recordAt recordsRootppppmppmmpm 75 = (⟨16,false,(188057/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue18 :
    recordAt recordsRootppppmppmmpm 54 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue19 :
    recordAt recordsRootppppmppmmpm 58 = (⟨135,false,(2168/3125)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue20 :
    recordAt recordsRootppppmppmmpm 98 = (⟨145,false,(670273/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue21 :
    recordAt recordsRootppppmppmmpm 101 = (⟨178,false,(148003/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmmpmmValue22 :
    recordAt recordsRootppppmppmmpm 66 = (⟨247,false,(277909/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : RecordsHold A ancestorsRootppppmppmmpmm := by
  intro i hi
  have h : i < 23 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 141)
  · change (⟨67,true,(31763/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue3 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 122)
  · change (⟨68,true,(12447/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue4 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 72)
  · change (⟨135,true,(169219/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue5 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 113)
  · change (⟨145,true,(19649/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue6 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 109)
  · change (⟨146,true,(298841/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue7 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 102)
  · change (⟨156,true,(55231/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue8 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 104)
  · change (⟨157,true,(2006/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue9 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 106)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 131)
  · change (⟨167,true,(4167/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue11 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 116)
  · change (⟨235,true,(761/2500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue12 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 138)
  · change (⟨358,true,(141391/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue13 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 90)
  · change (⟨456,true,(28567/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue14 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 135)
  · change (⟨568,true,(48391/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue15 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 74)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue16 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 120)
  · change (⟨16,false,(188057/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue17 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 75)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue18 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 54)
  · change (⟨135,false,(2168/3125)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue19 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 58)
  · change (⟨145,false,(670273/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue20 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 98)
  · change (⟨178,false,(148003/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue21 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 101)
  · change (⟨247,false,(277909/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmmpmmValue22 ▸ (S.area_record (recordsRootppppmppmmpm_sound S (scope_sound (earlier := pathRootppppmppmmpm) (later := pathRootppppmppmmpmm) (by decide +kernel) hp)) 66)

def stepsRootppppmppmmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [31,32,50],⟨178,true,(11607/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [45,47,49],⟨458,true,(6081/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,78,24,67],⟨478,true,(69239/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,77,9,61],⟨128,true,(10461/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [79,32,25,50,70],⟨468,true,(5231/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [22,44,29,39,25,42,75],⟨136,true,(132379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,27,25,42,66],⟨456,true,(16443/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [81,68,32],⟨146,false,(123909/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [83,81,49],⟨458,true,(359101/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,72],⟨248,true,(127413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [56,27,13,3,54,84],⟨145,false,(82373/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [56,27,13,3,9,80,37],⟨258,true,(20439/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),6,3,4,false⟩) [61,50,15,14,11,40,41],⟨346,true,(26963/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [66,44,32,82,18,33,88],⟨256,true,(119973/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [87,46,28,24,54,55],⟨17,false,(631757/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [87,46,28,24,68,29],⟨178,false,(587707/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [87,46,28,24,82,89,42],⟨367,true,(2029/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [87,46,28,24,25,85],⟨478,true,(7431/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,4,9,true⟩) [68,81,32,23,69,76],⟨469,false,(579473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,94,77,24,62,71,35],⟨237,false,(592987/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,94,77,24,63,86],⟨247,false,(465803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [92,50,32,31,91,57],⟨16,false,(701301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [92,50,32,31,19,40,41],⟨346,true,(122433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [92,50,32,31,25,94],⟨468,true,(133337/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [96,93,36,34,18,20,28],⟨156,true,(110503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,4,true⟩) [74,49,44,42,19,22,25],⟨146,true,(339511/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,28,77],⟨167,true,(24849/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,4,7,false⟩) [74,49,44,42,40,46,94],⟨467,true,(12559/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [95,51,48,104,22,101,30],⟨157,true,(131339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,0,1,true⟩) [76,52,48,94,2,4,5],⟨17,true,(2963/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [98,101,13],⟨15,false,(248899/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,105],⟨145,true,(317339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [103,32,50],⟨178,true,(62049/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [34,90,42],⟨235,true,(305973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [83,100,49],⟨458,true,(361663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,108,18,19,63],⟨135,true,(42633/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [80,108,18,25,63],⟨158,true,(66893/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,113,108,109,68],⟨157,true,(65749/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,111,24,87],⟨478,true,(148981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,109,9,61],⟨128,true,(42403/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [115,32,25,50,92],⟨468,true,(26679/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [108,44,113,99,25,42,75],⟨136,true,(27749/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,101,25,42,66],⟨456,true,(131549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,114],⟨145,true,(158749/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [117,68,32],⟨146,false,(24677/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [119,117,49],⟨458,true,(180863/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,97],⟨248,true,(75981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [98,101,13,3,54,121],⟨145,false,(650307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [98,101,13,3,9,116,37],⟨258,true,(103159/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [66,44,32,118,18,110,125],⟨256,true,(12041/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [124,46,114,24,54,107],⟨17,false,(124719/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [124,46,114,24,68,113],⟨178,false,(291491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [124,46,114,24,118,99,42],⟨367,true,(105493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [124,46,114,24,25,122],⟨478,true,(75489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,4,9,true⟩) [68,117,32,102,69,76],⟨469,false,(144599/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,130,109,24,120,113],⟨157,true,(32889/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,130,109,24,62,71,35],⟨237,false,(295171/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,130,109,24,63,123],⟨247,false,(221083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [128,50,32,103,127,57],⟨16,false,(87319/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [128,50,32,103,19,40,41],⟨346,true,(122671/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [128,50,32,103,25,130],⟨468,true,(67397/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [133,129,36,34,18,112,132],⟨156,true,(13911/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,132,109],⟨167,true,(15921/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,4,7,false⟩) [74,49,44,42,40,46,130],⟨467,true,(100789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,5,false⟩) [131,51,48,140,120,138,30],⟨157,true,(132037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [135,138,13],⟨15,false,(61783/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,141],⟨145,true,(318037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [139,32,50],⟨178,true,(39171/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [34,126,42],⟨235,true,(30641/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [119,137,49],⟨458,true,(581/1600)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,143,18,19,63],⟨135,true,(85421/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [116,143,18,25,63],⟨158,true,(134727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,148,143,144,68],⟨157,true,(33259/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,146,24,124],⟨478,true,(75589/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,144,9,61],⟨128,true,(4249/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [150,32,25,50,128],⟨468,true,(67413/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [143,44,148,136,25,42,75],⟨136,true,(34753/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,138,25,42,66],⟨456,true,(32911/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,149],⟨145,true,(79759/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [152,68,32],⟨146,false,(307747/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [154,152,49],⟨458,true,(90813/250000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,134],⟨248,true,(158409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [135,138,13,3,54,156],⟨145,false,(649631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [135,138,13,3,9,151,37],⟨258,true,(20649/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [66,44,32,153,18,145,160],⟨256,true,(120481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [159,46,149,24,54,142],⟨17,false,(622933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [159,46,149,24,68,148],⟨178,false,(582577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [159,46,149,24,153,136,42],⟨367,true,(105663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [159,46,149,24,25,157],⟨478,true,(75677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,165,144,24,155,148],⟨157,true,(133407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,165,144,24,62,71,35],⟨237,false,(58993/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,165,144,24,63,158],⟨247,false,(219099/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [163,50,32,139,162,57],⟨16,false,(698321/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [163,50,32,139,19,40,41],⟨346,true,(30673/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [163,50,32,139,25,165],⟨468,true,(33737/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [167,164,36,34,18,147,166],⟨156,true,(111641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,166,144],⟨167,true,(32009/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [169,172,13],⟨15,false,(6171/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,166],⟨145,true,(319407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [173,32,50],⟨178,true,(78509/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [34,161,42],⟨235,true,(306481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [154,171,49],⟨458,true,(181687/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,175,18,19,63],⟨135,true,(171451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [151,175,18,25,63],⟨158,true,(67559/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,180,175,176,68],⟨157,true,(133841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,178,24,159],⟨478,true,(151371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,176,9,61],⟨128,true,(85017/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [182,32,25,50,163],⟨468,true,(134951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [175,44,180,170,25,42,75],⟨136,true,(34809/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,172,25,42,66],⟨456,true,(65843/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,181],⟨145,true,(319841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [184,68,32],⟨146,false,(615369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [186,184,49],⟨458,true,(363419/1000000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,168],⟨248,true,(159491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [169,172,13,3,54,188],⟨145,false,(649573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [169,172,13,3,9,183,37],⟨258,true,(103259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [66,44,32,185,18,177,192],⟨256,true,(24099/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [191,46,181,24,54,174],⟨17,false,(155709/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [191,46,181,24,68,180],⟨178,false,(291249/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [191,46,181,24,185,170,42],⟨367,true,(105737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [191,46,181,24,25,189],⟨478,true,(151391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,197,176,24,187,180],⟨157,true,(134003/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,197,176,24,62,71,35],⟨237,false,(294921/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,197,176,24,63,190],⟨247,false,(218691/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [195,50,32,173,194,57],⟨16,false,(698281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [195,50,32,173,19,40,41],⟨346,true,(15337/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [195,50,32,173,25,197],⟨468,true,(33743/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [199,196,36,34,18,179,198],⟨156,true,(55917/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,198,176],⟨167,true,(64103/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [201,204,13],⟨15,false,(493447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,198],⟨145,true,(320003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [205,32,50],⟨178,true,(157103/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [34,193,42],⟨235,true,(61299/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [186,203,49],⟨458,true,(4543/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,207,18,19,63],⟨135,true,(42929/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [183,207,18,25,63],⟨158,true,(6763/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,212,207,208,68],⟨157,true,(134143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,210,24,191],⟨478,true,(75697/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,208,9,61],⟨128,true,(170053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [214,32,25,50,195],⟨468,true,(134973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [207,44,212,202,25,42,75],⟨136,true,(2177/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 5)) [16,46,209,24,18,40,65],⟨247,true,(21189/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,204,25,42,66],⟨456,true,(131709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,213],⟨145,true,(320143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [216,68,32],⟨146,false,(615347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [219,216,49],⟨458,true,(45433/125000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,200],⟨248,true,(79857/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [201,204,13,3,54,221],⟨145,false,(649563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [224,46,213,24,54,206],⟨17,false,(1557/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [224,46,213,24,68,212],⟨178,false,(582473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [224,46,213,24,217,202,42],⟨367,true,(21153/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [224,46,213,24,25,222],⟨478,true,(757/5000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,228,208,24,220,212],⟨157,true,(26839/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,228,208,24,62,71,35],⟨237,false,(29491/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,228,208,24,63,223],⟨247,false,(21859/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [226,50,32,205,225,57],⟨16,false,(698267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [226,50,32,205,19,40,41],⟨346,true,(122697/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [226,50,32,205,25,228],⟨468,true,(134979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [230,227,36,34,18,211,229],⟨156,true,(55953/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,229,208],⟨167,true,(25651/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,4,7,false⟩) [74,49,44,42,40,46,228],⟨467,true,(50423/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [232,235,13],⟨15,false,(493361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,229],⟨145,true,(64039/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [236,32,50],⟨178,true,(62851/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [219,234,49],⟨458,true,(36347/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [48,237,51],⟨469,true,(143423/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,239,18,19,63],⟨135,true,(171801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [215,239,18,25,63],⟨158,true,(16913/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,244,239,240,68],⟨157,true,(67119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [46,25,241,24,224],⟨478,true,(151401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,240,9,61],⟨128,true,(170059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,7⟩)) [246,32,25,50,226],⟨468,true,(6749/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [239,44,244,233,25,42,75],⟨136,true,(139357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,235,25,42,66],⟨456,true,(65859/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,245],⟨145,true,(160119/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [248,68,32],⟨146,false,(30767/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [250,248,49],⟨458,true,(9087/25000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,231],⟨248,true,(159769/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [232,235,13,3,54,252],⟨145,false,(649559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [255,46,245,24,54,238],⟨17,false,(622787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,2,true⟩) [255,46,245,24,63,18],⟨127,false,(614299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [255,46,245,24,68,244],⟨178,false,(116493/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [255,46,245,24,249,233,42],⟨367,true,(52887/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [255,46,245,24,25,253],⟨478,true,(151403/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,260,240,24,251,244],⟨157,true,(67127/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,260,240,24,62,71,35],⟨237,false,(589813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,260,240,24,63,254],⟨247,false,(437123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [258,50,32,236,256,57],⟨16,false,(698263/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [258,50,32,236,25,260],⟨468,true,(67491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [262,259,36,34,18,243,261],⟨156,true,(111929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,4,true⟩) [74,49,44,42,19,251,25],⟨146,true,(170149/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,261,240],⟨167,true,(128269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [264,266,13],⟨15,false,(246667/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,261],⟨145,true,(160127/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [68,265,32],⟨146,false,(307669/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [268,32,50],⟨178,true,(314269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,270,18,19,63],⟨135,true,(42957/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [247,270,18,25,63],⟨158,true,(67659/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,274,270,272,68],⟨157,true,(134267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,272,9,61],⟨128,true,(8503/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [270,44,274,233,25,42,75],⟨136,true,(69683/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,266,25,42,66],⟨456,true,(131721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,275],⟨145,true,(320267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [278,265,49],⟨458,true,(72697/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,263],⟨248,true,(19973/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,4,false⟩) [264,266,13,3,54,271],⟨145,false,(324779/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,8,false⟩) [264,266,13,3,57,32],⟨158,false,(158257/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,7,true⟩) [264,266,13,3,59,257,36],⟨257,false,(39123/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,0,1,false⟩) [282,46,275,24,54,269],⟨17,false,(622783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,5,true⟩) [282,46,275,24,282],⟨157,false,(231779/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [282,46,275,24,68,274],⟨178,false,(582463/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [282,46,275,24,277,233,42],⟨367,true,(6611/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,4,8,true⟩) [282,46,275,24,25,280],⟨478,true,(37851/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,5,8,true⟩) [282,46,275,24,283,75],⟨578,false,(658663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,0,2,false⟩) [68,265,32,267,0,7,9],⟨26,true,(158663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,289,272,24,279,274],⟨157,true,(2098/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,3,true⟩) [68,289,272,24,62,71,35],⟨237,false,(589811/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,289,272,24,63,281],⟨247,false,(437107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,1,false⟩) [287,50,32,268,285,57],⟨16,false,(698261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,3,4,false⟩) [287,50,32,268,19,40,41],⟨346,true,(61349/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [293,288,36,34,18,273,292],⟨156,true,(111937/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,292,272],⟨167,true,(64137/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,292],⟨145,true,(20017/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [298,32,50],⟨178,true,(157137/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [16,299,18,19,63],⟨135,true,(42959/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [276,299,18,25,63],⟨158,true,(135321/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,302,299,300,68],⟨157,true,(33569/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [38,4,300,9,61],⟨128,true,(170061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [7,300,281,106,9,24,60],⟨127,true,(42703/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 1 4 5 8)) [299,44,302,296,25,42,75],⟨136,true,(139369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 3 4 8)) [19,49,41,297,25,42,66],⟨456,true,(65861/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,288,6,298,1,36,62],⟨67,true,(137133/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [308,15,50],⟨78,true,(354603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,303],⟨145,true,(80069/250000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,294],⟨248,true,(159789/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [53,18,8,3,309,300,38],⟨578,true,(292327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,8,false⟩) [295,297,13,3,57,32],⟨158,false,(633027/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [282,46,303,24,306,296,42],⟨367,true,(105777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,2,false⟩) [68,289,300,24,0,7,9],⟨27,true,(247683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,289,300,24,310,302],⟨157,true,(134277/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,289,300,24,63,311],⟨247,false,(437101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,2,7,false⟩) [287,50,32,298,305,73],⟨267,false,(181907/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [293,314,36,34,18,301,316],⟨156,true,(111939/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,4,true⟩) [74,49,44,42,19,310,25],⟨146,true,(340303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [74,49,44,42,21,316,300],⟨167,true,(5131/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [319,3,13],⟨16,true,(297939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,316],⟨145,true,(320277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [321,32,50],⟨178,true,(12571/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [304,323,18,25,63],⟨158,true,(135323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [24,325,323,324,68],⟨157,true,(67139/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 8)) [315,32,38,322,9,321,61],⟨126,true,(141473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,314,6,321,1,36,62],⟨67,true,(68567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,24,326],⟨145,true,(160139/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [24,68,324],⟨478,false,(87209/200000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [38,317],⟨248,true,(15979/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [53,18,8,3,328,321,36],⟨567,true,(20509/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,1,8,true⟩) [282,46,326,24,68,325],⟨178,false,(291231/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,5,false⟩) [68,289,324,24,329,325],⟨157,true,(134279/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,4,true⟩) [68,289,324,24,63,331],⟨247,false,(4371/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,0,7,false⟩) [333,50,32,321,106,61],⟨67,false,(544501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,1,5,true⟩) [333,50,32,321,286,313],⟨156,false,(100979/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,1,7,false⟩) [333,50,32,321,333],⟨167,false,(198231/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,5,true⟩) [333,50,32,321,329,46,75],⟨456,false,(118947/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,7,true⟩) [333,50,32,321,24,330],⟨467,false,(8811/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,4,8,true⟩) [333,50,32,321,25,289],⟨468,true,(134983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [46,24,334],⟨145,true,(320279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [68,341,32],⟨146,false,(615337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [307,341,49],⟨458,true,(363487/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,5,6,true⟩) [343,237,321,24,337,339],⟨567,false,(10563/25000)⟩⟩]

def recordsRootppppmppmmpmm : Array Endpoint := recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 269

private theorem areaRootppppmppmmpmmSlice0 :
    runArea tableRootppppmppmmpmm (seedRecords seedsRootppppmppmmpmm) ((stepsRootppppmppmmpmm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 20) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice1 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 20) ((stepsRootppppmppmmpmm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 40) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice2 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 40) ((stepsRootppppmppmmpmm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 60) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice3 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 60) ((stepsRootppppmppmmpmm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 80) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice4 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 80) ((stepsRootppppmppmmpmm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 100) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice5 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 100) ((stepsRootppppmppmmpmm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 120) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice6 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 120) ((stepsRootppppmppmmpmm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 140) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice7 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 140) ((stepsRootppppmppmmpmm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 160) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice8 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 160) ((stepsRootppppmppmmpmm.drop 160).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 180) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice9 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 180) ((stepsRootppppmppmmpmm.drop 180).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 200) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice10 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 200) ((stepsRootppppmppmmpmm.drop 200).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 220) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice11 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 220) ((stepsRootppppmppmmpmm.drop 220).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 240) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice12 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 240) ((stepsRootppppmppmmpmm.drop 240).take 20) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 260) := by decide +kernel

private theorem areaRootppppmppmmpmmSlice13 :
    runArea tableRootppppmppmmpmm (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 260) ((stepsRootppppmppmmpmm.drop 260).take 9) =
      some (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 269) := by decide +kernel

theorem recordsRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : RecordsHold A recordsRootppppmppmmpmm := by
  have hsigns := signsRootppppmppmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmmpmm_sound S hp) (ancestorsRootppppmppmmpmm_sound S hp) seedsRootppppmppmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 20) :=
    S.run_area hsigns hbase areaRootppppmppmmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 40) :=
    S.run_area hsigns h0 areaRootppppmppmmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 60) :=
    S.run_area hsigns h1 areaRootppppmppmmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 80) :=
    S.run_area hsigns h2 areaRootppppmppmmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 100) :=
    S.run_area hsigns h3 areaRootppppmppmmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 120) :=
    S.run_area hsigns h4 areaRootppppmppmmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 140) :=
    S.run_area hsigns h5 areaRootppppmppmmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 160) :=
    S.run_area hsigns h6 areaRootppppmppmmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 180) :=
    S.run_area hsigns h7 areaRootppppmppmmpmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 200) :=
    S.run_area hsigns h8 areaRootppppmppmmpmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 220) :=
    S.run_area hsigns h9 areaRootppppmppmmpmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 240) :=
    S.run_area hsigns h10 areaRootppppmppmmpmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 260) :=
    S.run_area hsigns h11 areaRootppppmppmmpmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppppmppmmpmm stepsRootppppmppmmpmm 269) :=
    S.run_area hsigns h12 areaRootppppmppmmpmmSlice13
  exact h13

def factorsRootppppmppmmpmm : List PhysicalFactor := [
   ⟨.quadArea (0,6,7,1) true (.original (.scalar 295)) [5] 328 322 106 321,[((-15203153/800000000),[]),((-449/1000),[0,6]),((449/1000),[0,8]),((698261/1000000),[6,9]),((-698261/1000000),[7,8])]⟩,
   ⟨.quadArea (4,1,2,8) false (.original (.contact 1)) [6,7] 17 25 331 304,[((-2717404719/100000000000),[]),(1,[0,1,3]),((-1),[0,1,10]),((-864061/1000000),[0,3]),((864061/1000000),[0,10]),((-864061/1000000),[1]),((-1),[1,3,11]),(1,[1,10]),((864061/1000000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),6,0,2,false⟩,68,341,320,32,0,9,7⟩,[((-159863480973/6250000000000),[]),((-134983/1000000),[0,1]),((-93/1000),[1]),((5270749661/6250000000),[1,7]),((-340303/1000000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),7,0,1,true⟩,68,289,24,324,0,4,2⟩,[((-12571/40000),[0,3]),((5270749661/6250000000),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.endpoint (2,4,7) true 335,[((4371/10000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (4,5,6) true 339,[((118947/250000),[]),((-1),[3,5]),(1,[3,7]),(1,[4]),((-1),[4,7]),(1,[5,6]),((-1),[6])]⟩,
   ⟨.endpoint (4,6,7) false 340,[((8811/31250),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (5,6,7) true 345,[((10563/25000),[]),((-1),[4,7]),(1,[4,9]),(1,[5,6]),((-1),[5,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,4,7) true 218,[((-21189/200000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,7,8) false 38,[((-279/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,6,7) true 36,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 37,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,5,8) true 43,[((-141391/500000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 42,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,8) true 44,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 289,[((-37851/250000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,7,9) false 48,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) false 46,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,8) true 344,[((-363487/1000000),[]),(1,[3,5]),((-1),[3,11]),((-1),[4]),(1,[4,11]),((-1),[5,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,8) true 341,[((-134983/1000000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,9) false 242,[((-143423/500000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 21,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 24,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 25,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 342,[((-320279/1000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,4,6) false 320,[((-340303/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,8) false 324,[((-12571/40000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,6,8) false 32,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,6) true 291,[((-158663/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) true 12,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 13,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,6,7) true 332,[((-20509/200000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,8) false 50,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 51,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,8,3,4,7) true true (.original (.scalar 335)),[((-1023/1000),[1]),((5859/10000),[1,9]),((4371/10000),[1,11]),((-1023/1000),[3,11]),((5859/10000),[8,11]),((-5859/10000),[9,10]),((1023/1000),[10])]⟩,
   ⟨.pentagon (2,7,9,1,5) true false (.original (.scalar 284)),[((-49629/125000),[0,1]),((-39123/62500),[0,4]),((1023/1000),[0,8]),((49629/125000),[1,5]),((1023/1000),[4,9]),((-1023/1000),[5,8])]⟩,
   ⟨.pentagon (1,5,2,6,7) true false (.original (.scalar 286)),[((279721/500000),[0,6]),((-279721/500000),[0,8]),((1023/1000),[4,7]),((-1023/1000),[4,9]),((-1023/1000),[5,6]),((1023/1000),[5,8]),((231779/500000),[6,9]),((-231779/500000),[7,8])]⟩,
   ⟨.pentagon (6,3,4,1,5) true true (.original (.scalar 337)),[((1023/1000),[0]),((-1023/1000),[0,6]),((103621/200000),[2,4]),((100979/200000),[2,6]),((-103621/200000),[4,7]),((-103621/200000),[5]),((103621/200000),[5,6]),((-100979/200000),[7])]⟩,
   ⟨.pentagon (6,7,9,1,5) true false (.original (.scalar 345)),[((-10563/25000),[0,4]),((-3753/6250),[0,6]),((1023/1000),[0,8]),((-3753/6250),[4,7]),((1023/1000),[4,9]),((3753/6250),[5,6]),((-1023/1000),[5,8])]⟩,
   ⟨.pentagon (1,0,2,8,6) true false (.original (.scalar 295)),[((-324739/1000000),[0,6]),((324739/1000000),[0,10]),((-698261/1000000),[6,11]),((698261/1000000),[7,10])]⟩,
   ⟨.pentagon (6,7,1,0,2) true true (.original (.scalar 58)),[((-462662802833/1000000000000),[1,7]),((462662802833/1000000000000),[1,9]),((560337197167/1000000000000),[6,9]),((-560337197167/1000000000000),[7,8])]⟩,
   ⟨.pentagon (7,9,0,2,6) true true (.original (.scalar 318)),[((1023/1000),[1,9]),((-1023/1000),[1,13]),((-329593/500000),[6,9]),((329593/500000),[6,13]),((329593/500000),[7,8]),((-329593/500000),[7,12]),((181907/500000),[8,13]),((-181907/500000),[9,12])]⟩,
   ⟨.relation (.quad (0,2,3,1) [5,6] false) true,[((-93/125),[]),(1,[0]),(1,[1,2])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,8,4,1) [5,6,7] false) true,[((-93/91),[]),(1,[0,3]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (0,8,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.relation (.quad (0,8,7,9) [6] false) true,[((-449/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,8,7,9) [6] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,4,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,7,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,9]),(1,[5,8]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.quadSupport (7,1,0,6) true (.original (.scalar 338)) [5] (.opposite [] [5] (149/20)),[((13857/20000),[0,6]),((-74097/250000),[0,8])]⟩,
   ⟨.quadSupport (8,4,1,5) true (.original (.scalar 75)) [6,7] (.standard 1),[((79594800719/100000000000),[0,3]),((-53103/62500),[0,4]),((5369999281/100000000000),[0,10]),((-53103/62500),[3,5]),((5369999281/100000000000),[3,11]),((53103/62500),[4]),((-5369999281/100000000000),[10])]⟩,
   ⟨.quadSupport (5,8,7,1) false (.original (.scalar 290)) [6] (.opposite [] [6] (149/20)),[((-658663/1000000),[0,4]),((13857/20000),[0,8]),((-34187/1000000),[0,10]),((13857/20000),[4,9]),((-34187/1000000),[4,11]),((-13857/20000),[5,8]),((34187/1000000),[5,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,3,7) [6] true (.standard 0),(1,7,8),(1,3,8),(1,3,7),false,false,true,(2697/5000),324,66⟩,[((-4865041662169247/20000000000000000),[]),((-1801/8000),[0]),((387005143757/500000000000),[0,8]),((-274442643757/500000000000),[0,10]),((-2697/5000),[2,8]),((12571/40000),[2,10]),((-117305143757/500000000000),[8,11]),((2697/5000),[9]),((117305143757/500000000000),[9,10]),((-12571/40000),[11])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,295⟩,[((-194814819/1000000000),[]),((-324739/1000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (6,7,9,1,0) true,(0,6,7),(0,1,6),(1,6,7),true,false,true,(1023/1000),336,322⟩,[((-162228083439/1000000000000),[]),((-478499/1000000),[0,6]),((1023/1000),[0,8]),((297939/1000000),[6,9]),((-297939/1000000),[7,8])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),58,10⟩,[((-210049682741613121/1000000000000000000),[]),((374863/1000000),[1,7]),((-462662802833/1000000000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),327,64⟩,[((-92734572035593437/1000000000000000000),[]),((226033923331/1000000000000),[0,1]),((-367506923331/1000000000000),[0,6]),((141473/1000000),[0,12]),((655493076669/1000000000000),[1,7]),((-881527/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmmpmm : List Polynomial := factorsRootppppmppmmpmm.map PhysicalFactor.polynomial

theorem factorsRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : ∀ p ∈ polynomialsRootppppmppmmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmmpmm_sound S hp) (signsRootppppmppmmpmm_sound S hp) (recordsRootppppmppmmpmm_sound S hp)
  decide +kernel

def midRootppppmppmmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((77257/200000),(10993/12500)),((10571/100000),(307829/500000)),((68517/500000),(599997/1000000)),((91053/250000),(171459/200000)),((57891/250000),(637153/1000000)),((263877/1000000),(729677/1000000)),((20289/40000),(86261/100000)),((356243/500000),1),((105749/1000000),(117939/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmmpmm : Box := [((539033/1000000),(8753/10000)),((539033/1000000),(425391/500000)),((374061/1000000),(8753/10000)),((539033/1000000),(425391/500000)),((106249/1000000),(113239/200000)),((148937/1000000),(582613/1000000)),((405703/1000000),(820813/1000000)),((276253/1000000),(76423/125000)),((143581/500000),(43563/62500)),((561713/1000000),(86261/100000)),((39121/50000),1),((109153/1000000),(266019/1000000)),((106227/1000000),(7049/15625)),((417837/500000),1)]

def cutsRootppppmppmmpmm : List Cut := [
   ⟨25,3,true,(525981/1000000)⟩,
   ⟨25,11,false,(275539/1000000)⟩,
   ⟨21,7,false,(629269/1000000)⟩,
   ⟨10,1,false,(54391/62500)⟩,
   ⟨27,5,false,(2399/4000)⟩,
   ⟨19,4,false,(9208/15625)⟩,
   ⟨29,9,true,(528169/1000000)⟩,
   ⟨20,6,false,(210613/250000)⟩,
   ⟨40,1,true,(525981/1000000)⟩,
   ⟨40,3,false,(54391/62500)⟩,
   ⟨1,10,true,(715437/1000000)⟩,
   ⟨67,9,true,(544897/1000000)⟩,
   ⟨58,8,false,(143981/200000)⟩,
   ⟨68,7,true,(61761/250000)⟩,
   ⟨69,8,true,(26857/100000)⟩,
   ⟨70,6,true,(388443/1000000)⟩,
   ⟨71,6,true,(39439/100000)⟩,
   ⟨2,7,true,(68087/250000)⟩,
   ⟨3,8,true,(274911/1000000)⟩,
   ⟨31,11,true,(21373/200000)⟩,
   ⟨25,3,true,(263687/500000)⟩,
   ⟨25,11,false,(272873/1000000)⟩,
   ⟨26,0,false,(21959/25000)⟩,
   ⟨35,4,true,(105879/1000000)⟩,
   ⟨21,7,false,(39051/62500)⟩,
   ⟨10,1,false,(862409/1000000)⟩,
   ⟨10,10,true,(153999/200000)⟩,
   ⟨18,8,false,(2243/3125)⟩,
   ⟨27,5,false,(592703/1000000)⟩,
   ⟨19,4,false,(588639/1000000)⟩,
   ⟨36,5,true,(7231/50000)⟩,
   ⟨20,6,false,(824827/1000000)⟩,
   ⟨42,2,false,(21959/25000)⟩,
   ⟨40,1,true,(263687/500000)⟩,
   ⟨40,3,false,(862409/1000000)⟩,
   ⟨67,9,true,(552103/1000000)⟩,
   ⟨58,8,false,(178843/250000)⟩,
   ⟨63,4,false,(585371/1000000)⟩,
   ⟨69,8,true,(277247/1000000)⟩,
   ⟨71,6,true,(396423/1000000)⟩,
   ⟨2,7,true,(54623/200000)⟩,
   ⟨3,8,true,(281447/1000000)⟩,
   ⟨31,11,true,(107837/1000000)⟩,
   ⟨34,12,true,(105879/1000000)⟩,
   ⟨25,3,true,(264297/500000)⟩,
   ⟨25,11,false,(5411/20000)⟩,
   ⟨26,0,false,(877071/1000000)⟩,
   ⟨35,4,true,(53017/500000)⟩,
   ⟨21,7,false,(15521/25000)⟩,
   ⟨28,7,false,(124123/200000)⟩,
   ⟨10,1,false,(857117/1000000)⟩,
   ⟨10,10,true,(386839/500000)⟩,
   ⟨18,8,false,(177297/250000)⟩,
   ⟨27,5,false,(294567/500000)⟩,
   ⟨36,5,true,(7393/50000)⟩,
   ⟨20,6,false,(205803/250000)⟩,
   ⟨42,2,false,(877071/1000000)⟩,
   ⟨40,1,true,(264297/500000)⟩,
   ⟨40,3,false,(857117/1000000)⟩,
   ⟨41,0,true,(264297/500000)⟩,
   ⟨67,9,true,(111041/200000)⟩,
   ⟨63,4,false,(2321/4000)⟩,
   ⟨71,6,true,(49809/125000)⟩,
   ⟨2,7,true,(273787/1000000)⟩,
   ⟨3,8,true,(282307/1000000)⟩,
   ⟨31,11,true,(108503/1000000)⟩,
   ⟨34,12,true,(53017/500000)⟩,
   ⟨25,3,true,(52987/100000)⟩,
   ⟨25,11,false,(134447/500000)⟩,
   ⟨26,0,false,(876179/1000000)⟩,
   ⟨35,4,true,(53071/500000)⟩,
   ⟨21,7,false,(618091/1000000)⟩,
   ⟨10,1,false,(427561/500000)⟩,
   ⟨10,10,true,(387629/500000)⟩,
   ⟨18,8,false,(703341/1000000)⟩,
   ⟨27,5,false,(293167/500000)⟩,
   ⟨36,5,true,(148273/1000000)⟩,
   ⟨20,6,false,(411049/500000)⟩,
   ⟨42,2,false,(876179/1000000)⟩,
   ⟨40,1,true,(52987/100000)⟩,
   ⟨40,3,false,(427561/500000)⟩,
   ⟨41,0,true,(52987/100000)⟩,
   ⟨67,9,true,(111483/200000)⟩,
   ⟨63,4,false,(575579/1000000)⟩,
   ⟨71,6,true,(199973/500000)⟩,
   ⟨2,7,true,(274343/1000000)⟩,
   ⟨3,8,true,(282957/1000000)⟩,
   ⟨31,11,true,(27189/250000)⟩,
   ⟨34,12,true,(53071/500000)⟩,
   ⟨25,3,true,(531613/1000000)⟩,
   ⟨25,11,false,(33509/125000)⟩,
   ⟨26,0,false,(109479/125000)⟩,
   ⟨35,4,true,(13273/125000)⟩,
   ⟨21,7,false,(308509/500000)⟩,
   ⟨28,7,false,(616757/1000000)⟩,
   ⟨10,1,false,(854037/1000000)⟩,
   ⟨10,10,true,(388287/500000)⟩,
   ⟨18,8,false,(17521/25000)⟩,
   ⟨27,5,false,(146217/250000)⟩,
   ⟨36,5,true,(148559/1000000)⟩,
   ⟨20,6,false,(821629/1000000)⟩,
   ⟨42,2,false,(109479/125000)⟩,
   ⟨40,1,true,(531613/1000000)⟩,
   ⟨40,3,false,(854037/1000000)⟩,
   ⟨41,0,true,(531613/1000000)⟩,
   ⟨67,9,true,(279281/500000)⟩,
   ⟨63,4,false,(572891/1000000)⟩,
   ⟨71,6,true,(401113/1000000)⟩,
   ⟨2,7,true,(274769/1000000)⟩,
   ⟨3,8,true,(35469/125000)⟩,
   ⟨31,11,true,(54447/500000)⟩,
   ⟨34,12,true,(13273/125000)⟩,
   ⟨25,3,true,(266859/500000)⟩,
   ⟨25,11,false,(267441/1000000)⟩,
   ⟨26,0,false,(175129/200000)⟩,
   ⟨13,2,true,(372079/1000000)⟩,
   ⟨35,4,true,(106207/1000000)⟩,
   ⟨21,7,false,(616441/1000000)⟩,
   ⟨28,7,false,(615061/1000000)⟩,
   ⟨10,1,false,(426537/500000)⟩,
   ⟨10,10,true,(778203/1000000)⟩,
   ⟨18,8,false,(139889/200000)⟩,
   ⟨27,5,false,(292023/500000)⟩,
   ⟨36,5,true,(148707/1000000)⟩,
   ⟨20,6,false,(102669/125000)⟩,
   ⟨42,2,false,(175129/200000)⟩,
   ⟨40,1,true,(266859/500000)⟩,
   ⟨40,3,false,(426537/500000)⟩,
   ⟨41,0,true,(266859/500000)⟩,
   ⟨67,9,true,(69931/125000)⟩,
   ⟨63,4,false,(22831/40000)⟩,
   ⟨71,6,true,(80497/200000)⟩,
   ⟨2,7,true,(275201/1000000)⟩,
   ⟨3,8,true,(71179/250000)⟩,
   ⟨31,11,true,(109017/1000000)⟩,
   ⟨34,12,true,(106207/1000000)⟩,
   ⟨25,3,true,(67023/125000)⟩,
   ⟨25,11,false,(13339/50000)⟩,
   ⟨26,0,false,(21887/25000)⟩,
   ⟨13,2,true,(373039/1000000)⟩,
   ⟨35,4,true,(106227/1000000)⟩,
   ⟨28,7,false,(153329/250000)⟩,
   ⟨10,1,false,(852011/1000000)⟩,
   ⟨10,10,true,(156029/200000)⟩,
   ⟨18,8,false,(698269/1000000)⟩,
   ⟨27,5,false,(583353/1000000)⟩,
   ⟨36,5,true,(7441/50000)⟩,
   ⟨20,6,false,(821097/1000000)⟩,
   ⟨42,2,false,(21887/25000)⟩,
   ⟨40,1,true,(67023/125000)⟩,
   ⟨40,3,false,(852011/1000000)⟩,
   ⟨41,0,true,(67023/125000)⟩,
   ⟨67,9,true,(280257/500000)⟩,
   ⟨59,12,false,(113503/250000)⟩,
   ⟨63,4,false,(113723/200000)⟩,
   ⟨71,6,true,(403991/1000000)⟩,
   ⟨2,7,true,(27569/100000)⟩,
   ⟨3,8,true,(285849/1000000)⟩,
   ⟨31,11,true,(109153/1000000)⟩,
   ⟨34,12,true,(106227/1000000)⟩,
   ⟨25,3,true,(539033/1000000)⟩,
   ⟨25,11,false,(266019/1000000)⟩,
   ⟨26,0,false,(8753/10000)⟩,
   ⟨13,2,true,(374061/1000000)⟩,
   ⟨35,4,true,(106249/1000000)⟩,
   ⟨28,7,false,(76423/125000)⟩,
   ⟨10,1,false,(425391/500000)⟩,
   ⟨10,10,true,(39121/50000)⟩,
   ⟨18,8,false,(43563/62500)⟩,
   ⟨27,5,false,(582613/1000000)⟩,
   ⟨36,5,true,(148937/1000000)⟩,
   ⟨20,6,false,(820813/1000000)⟩,
   ⟨42,2,false,(8753/10000)⟩,
   ⟨40,1,true,(539033/1000000)⟩,
   ⟨40,3,false,(425391/500000)⟩,
   ⟨41,0,true,(539033/1000000)⟩,
   ⟨67,9,true,(561713/1000000)⟩,
   ⟨59,12,false,(7049/15625)⟩,
   ⟨63,4,false,(113239/200000)⟩,
   ⟨71,6,true,(405703/1000000)⟩,
   ⟨2,7,true,(276253/1000000)⟩,
   ⟨3,8,true,(143581/500000)⟩]

theorem midRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : midRootppppmppmmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : boxRootppppmppmmpmm.Holds x := by
  have hb := midRootppppmppmmpmm_sound S hp
  have hf := factorsRootppppmppmmpmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(21959/25000)),((525981/1000000),(862409/1000000)),((93/250),(879759/1000000)),((263687/500000),(54391/62500)),((105879/1000000),(588639/1000000)),((7231/50000),(592703/1000000)),((39439/100000),(824827/1000000)),((68087/250000),(39051/62500)),((274911/1000000),(2243/3125)),((544897/1000000),(86261/100000)),((153999/200000),1),((21373/200000),(272873/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((264297/500000),(877071/1000000)),((264297/500000),(857117/1000000)),((93/250),(877071/1000000)),((264297/500000),(857117/1000000)),((53017/500000),(2321/4000)),((7393/50000),(294567/500000)),((49809/125000),(205803/250000)),((273787/1000000),(124123/200000)),((281447/1000000),(177297/250000)),((111041/200000),(86261/100000)),((386839/500000),1),((107837/1000000),(5411/20000)),((105879/1000000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmppmmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((52987/100000),(109479/125000)),((52987/100000),(854037/1000000)),((93/250),(876179/1000000)),((531613/1000000),(427561/500000)),((13273/125000),(575579/1000000)),((148273/1000000),(293167/500000)),((199973/500000),(411049/500000)),((274343/1000000),(616757/1000000)),((282957/1000000),(703341/1000000)),((111483/200000),(86261/100000)),((387629/500000),1),((27189/250000),(33509/125000)),((53071/500000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmppmmpmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((531613/1000000),(175129/200000)),((266859/500000),(426537/500000)),((372079/1000000),(175129/200000)),((266859/500000),(426537/500000)),((106207/1000000),(572891/1000000)),((148707/1000000),(292023/500000)),((401113/1000000),(102669/125000)),((274769/1000000),(615061/1000000)),((35469/125000),(139889/200000)),((279281/500000),(86261/100000)),((778203/1000000),1),((54447/500000),(267441/1000000)),((13273/125000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmppmmpmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((67023/125000),(21887/25000)),((67023/125000),(852011/1000000)),((373039/1000000),(21887/25000)),((67023/125000),(852011/1000000)),((106227/1000000),(113723/200000)),((7441/50000),(583353/1000000)),((403991/1000000),(821097/1000000)),((27569/100000),(153329/250000)),((285849/1000000),(698269/1000000)),((280257/500000),(86261/100000)),((156029/200000),1),((109153/1000000),(13339/50000)),((106227/1000000),(113503/250000)),((417837/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppppmppmmpmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((539033/1000000),(8753/10000)),((539033/1000000),(425391/500000)),((374061/1000000),(8753/10000)),((539033/1000000),(425391/500000)),((106249/1000000),(113239/200000)),((148937/1000000),(582613/1000000)),((405703/1000000),(820813/1000000)),((276253/1000000),(76423/125000)),((143581/500000),(43563/62500)),((561713/1000000),(86261/100000)),((39121/50000),1),((109153/1000000),(266019/1000000)),((106227/1000000),(7049/15625)),((417837/500000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppppmppmmpmm.drop 160).take 22) (by decide +kernel)
  exact b5

def combinationRootppppmppmmpmm : Combination := ⟨[.coordinate 9 true,.coordinate 10 false,.coordinate 0 true,.coordinate 4 true,.coordinate 2 false,.coordinate 8 false,.coordinate 5 true,.coordinate 7 true,.physical 40,.coordinate 11 true,.coordinate 6 false,.coordinate 12 true,.coordinate 3 false,.coordinate 7 false,.coordinate 1 false,.coordinate 9 false,.coordinate 13 false,.coordinate 1 true,.coordinate 6 true,.physical 42,.coordinate 8 true,.coordinate 2 true,.coordinate 3 true,.coordinate 0 false,.physical 41,.coordinate 10 true,.coordinate 4 false,.coordinate 11 false,.coordinate 5 false,.coordinate 13 true,.physical 31,.physical 25,.physical 22,.physical 32,.physical 12,.physical 15,.physical 10,.physical 17,.physical 24,.coordinate 12 false,.physical 14,.physical 39,.physical 23,.physical 11,.physical 6,.physical 18,.physical 33,.physical 30,.physical 38,.physical 27,.physical 5,.physical 9,.physical 4,.physical 16,.physical 36,.physical 37,.physical 7,.physical 51,.physical 52,.physical 53,.physical 0,.physical 64,.physical 54,.physical 55,.physical 56,.physical 65,.physical 66,.physical 57,.physical 60,.physical 61,.physical 62,.physical 8,.physical 49,.physical 48,.physical 50,.physical 45,.physical 44,.physical 46,.physical 47,.physical 43],
   [(14,[0,1]),
    (2,[2,3,4]),
    (6,[2,3,5]),
    (2,[1,2,6]),
    (16,[2,7,8]),
    (14,[2,9,10]),
    (6,[2,11,12]),
    (4,[2,11,13]),
    (12,[2,14,15]),
    (1,[2,8,12]),
    (10,[2,10,15]),
    (4,[2,10,16]),
    (15,[2,5,8]),
    (6,[6,12,17]),
    (1,[17,18,19]),
    (10,[1,7,17]),
    (15,[16,17,20]),
    (13,[11,13,17]),
    (26,[14,15,17]),
    (4,[12,15,17]),
    (13,[10,16,17]),
    (7,[1,5,17]),
    (1,[10,15,21]),
    (4,[6,12,22]),
    (16,[6,15,22]),
    (14,[16,20,22]),
    (3,[11,22,23]),
    (1,[10,16,22]),
    (2,[3,16,20]),
    (1,[3,4,9]),
    (1,[3,9,15]),
    (1,[3,9,19]),
    (4,[3,11,13]),
    (1,[3,10,16]),
    (12,[0,6,8]),
    (3,[5,6,9]),
    (1,[6,10,11]),
    (4,[6,11,15]),
    (3,[4,6,8]),
    (4,[5,6,10]),
    (9,[18,19,20]),
    (1,[0,8,18]),
    (1,[7,19,20]),
    (1,[7,20,24]),
    (1,[7,12,24]),
    (6,[7,8,24]),
    (7,[20,24,25]),
    (9,[9,10,20]),
    (39,[9,20,24]),
    (6,[11,20,23]),
    (1,[11,16,20]),
    (20,[1,20,23]),
    (3,[19,20,23]),
    (2,[12,19,20]),
    (2,[19,20,26]),
    (9,[1,13,20]),
    (24,[8,20,27]),
    (3,[0,1,14]),
    (2,[0,1,4]),
    (2,[0,1,12]),
    (4,[0,1,28]),
    (21,[0,8,13]),
    (12,[0,8,27]),
    (2,[4,24,25]),
    (5,[15,24,25]),
    (1,[8,9,29]),
    (3,[9,12,15]),
    (1,[11,11,23]),
    (7,[11,14,15]),
    (6,[11,12,15]),
    (5,[8,23,29]),
    (3,[8,14,29]),
    (1,[12,23,24]),
    (28,[15,23,26]),
    (3,[5,16,23]),
    (1,[1,16,23]),
    (3,[8,19,23]),
    (11,[8,14,27]),
    (5,[4,15,26]),
    (2,[4,10,24]),
    (5,[12,15,26]),
    (3,[12,24,28]),
    (4,[10,15,26]),
    (2,[1,13,28]),
    (3,[8,15,28]),
    (1,[8,27,28]),
    (1,[5,10,16]),
    (14,[8,13,27]),
    (100,[20,30]),
    (36,[0,30]),
    (24,[23,30]),
    (19,[14,30]),
    (1,[4,30]),
    (12,[12,30]),
    (21,[10,30]),
    (15,[13,30]),
    (1,[16,30]),
    (31,[22,31]),
    (30,[18,31]),
    (37,[0,31]),
    (14,[13,31]),
    (21,[5,31]),
    (1,[16,31]),
    (1,[9,32]),
    (4,[23,32]),
    (2,[14,32]),
    (3,[4,32]),
    (9,[12,32]),
    (4,[1,33]),
    (38,[15,34]),
    (11,[24,34]),
    (1,[15,35]),
    (45,[2,36]),
    (15,[17,36]),
    (31,[22,36]),
    (19,[7,36]),
    (3,[3,37]),
    (4,[6,37]),
    (3,[14,37]),
    (27,[38]),
    (3,[21,38]),
    (25,[7,38]),
    (5,[0,38]),
    (47,[25,38]),
    (4,[29,38]),
    (15,[14,38]),
    (16,[26,38]),
    (28,[28,38]),
    (31,[10,38]),
    (20,[27,38]),
    (6,[38,39]),
    (5,[24,38]),
    (3,[40]),
    (1,[2,40]),
    (1,[17,40]),
    (1,[22,40]),
    (9,[20,40]),
    (1,[0,40]),
    (2,[27,40]),
    (6,[2,41]),
    (11,[17,41]),
    (1,[22,41]),
    (4,[3,41]),
    (2,[22,42]),
    (35,[43]),
    (4,[0,43]),
    (38,[25,43]),
    (11,[23,43]),
    (19,[27,43]),
    (1,[39,43]),
    (8,[24,44]),
    (25,[45]),
    (3,[21,45]),
    (4,[7,45]),
    (9,[0,45]),
    (4,[29,45]),
    (22,[23,45]),
    (1,[27,45]),
    (7,[5,46]),
    (5,[15,46]),
    (34,[47]),
    (18,[0,47]),
    (3,[4,47]),
    (2,[28,47]),
    (40,[5,47]),
    (1,[39,47]),
    (93,[48]),
    (27,[2,48]),
    (7,[17,48]),
    (4,[28,48]),
    (1,[39,48]),
    (9,[20,49]),
    (4,[24,50]),
    (16,[6,51]),
    (1,[24,52]),
    (30,[10,53]),
    (2,[54]),
    (9,[22,54]),
    (4,[20,54]),
    (1,[11,54]),
    (3,[4,54]),
    (12,[15,54]),
    (3,[19,55]),
    (5,[8,56]),
    (2,[1,57]),
    (9,[1,58]),
    (30,[8,59]),
    (89,[1,60]),
    (3,[8,61]),
    (2,[24,62]),
    (2,[8,63]),
    (3,[26,64]),
    (5,[8,65]),
    (4,[8,66]),
    (16,[22,67]),
    (1,[18,67]),
    (1,[11,67]),
    (1,[15,68]),
    (2,[7,69]),
    (4,[15,70]),
    (10,[2,71]),
    (6,[0,71]),
    (8,[29,71]),
    (2,[12,71]),
    (7,[28,71]),
    (43,[27,71]),
    (13,[1,72]),
    (10,[8,72]),
    (1,[24,73]),
    (3,[24,74]),
    (8,[15,75]),
    (6,[24,76]),
    (3,[8,77]),
    (1,[8,78]),
    (3,[24,78]),
    (22,[24,79])]⟩

theorem terminalRootppppmppmmpmm_checked : combinationRootppppmppmmpmm.check polynomialsRootppppmppmmpmm boxRootppppmppmmpmm = true := by decide +kernel

theorem caseRootppppmppmmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmmpmm) : False :=
  Combination.false_of_check (boxRootppppmppmmpmm_sound S hp) (factorsRootppppmppmmpmm_sound S hp) terminalRootppppmppmmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
