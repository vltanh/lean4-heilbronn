module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmppm

/-! Exact signed and affine deductions for rootpmpmppmm. -/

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

def pathRootpmpmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) false,Bracket.fact (4,5,6) false]

def inputRootpmpmppmm : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(137761/500000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : inputRootpmpmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp))) (boxRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmppmm : List SignStep := [
   .box (0,5,9) true (2252580449/125000000000),
   .box (0,6,8) false (-5896881649/31250000000),
   .box (0,7,8) false (-2544372419/62500000000),
   .box (1,3,5) false (-33226983311/1000000000000),
   .box (1,4,5) false (-2278690901/15625000000),
   .box (1,5,6) true (56761635929/1000000000000),
   .box (2,3,5) true (28047943869/1000000000000),
   .box (2,4,5) true (88563/1000000),
   .box (3,5,9) false (-147392302741/1000000000000),
   .box (4,5,8) true (-21274866141/1000000000000),
   .box (4,7,8) true (89689740311/1000000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,6),[],2,Bracket.fact (5,6,2) false⟩,
   .extreme 8 3 true ⟨(1,5,6),[],3,Bracket.fact (5,6,3) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,6),[],9,Bracket.fact (5,6,9) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (6,8,1) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(0,2,8),[],5,Bracket.fact (8,0,5) false⟩ true (121152396079/500000000000) .box,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (6627622107/12500000000) .box,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (332037665969/500000000000) .box,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) true),
   .capacity ⟨(4,5,9),[6],7,Bracket.fact (5,9,7) true⟩ false (69190882623/100000000000) .box]

def tableRootpmpmppmm : List SFact := conclusions (initial ++ pathRootpmpmppmm) traceRootpmpmppmm

theorem signsRootpmpmppmm_checked :
    replaySigns inputRootpmpmppmm (initial ++ pathRootpmpmppmm) traceRootpmpmppmm = some tableRootpmpmppmm := by decide +kernel

theorem signsRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : AllHold (SFact.Holds V) tableRootpmpmppmm :=
  S.stage_signs hp (inputRootpmpmppmm_sound S hp) signsRootpmpmppmm_checked

def seedsRootpmpmppmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(8257/15625)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨45,true,(69747/500000)⟩ 1,(69747/500000)),
   (.floor (0,4,8) false,(2938630827/6250000000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(469790298139/1000000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨128,true,(56007/500000)⟩ 2,(56007/500000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [7],(279/1000)),
   (.cost (1,4,5) false [6,7],(347/500)),
   (.cost (1,4,6) false [],(93/1000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 3,(124879/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296520648887/1000000000000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 5,(123477/1000000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 6,(18341/125000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 7,(113207/1000000)),
   (.cost (4,5,6) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 8,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,5) false .box,(1179508807/1562500000)),
   (.cap (1,4,8) false .box,(10541130107/12500000000)),
   (.cap (1,5,9) true .box,(48347610301/100000000000)),
   (.cap (4,5,8) true .box,(692228073837/1000000000000))]

def ancestorsRootpmpmppmm : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨45,true,(69747/500000)⟩,
   ⟨128,true,(56007/500000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨358,true,(113207/1000000)⟩,
   ⟨123,false,(721/1000)⟩]

theorem seedsRootpmpmppmm_checked :
    (seedsRootpmpmppmm.all (fun (b,v) => b.check inputRootpmpmppmm tableRootpmpmppmm ancestorsRootpmpmppmm v)) = true := by decide +kernel

private theorem ancestorRootpmpmppmmValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue1 :
    recordAt recordsRootpmpmppm 61 = (⟨45,true,(69747/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue2 :
    recordAt recordsRootpmpmppm 64 = (⟨128,true,(56007/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue3 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue4 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue5 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue6 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue7 :
    recordAt recordsGlobalFinal 142 = (⟨358,true,(113207/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmmValue8 :
    recordAt recordsRootpmpmppm 40 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : RecordsHold A ancestorsRootpmpmppmm := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 135)
  · change (⟨45,true,(69747/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue1 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 61)
  · change (⟨128,true,(56007/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue2 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 64)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 130)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 136)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 132)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 127)
  · change (⟨358,true,(113207/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 142)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmmValue8 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmm) (by decide +kernel) hp)) 40)

def stepsRootpmpmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [29,2,5],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [38,5,9],⟨38,true,(299207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 6)) [49,39,20],⟨156,false,(284443/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,8⟩)) [17,1,26,0,48],⟨17,true,(2801/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [14,19,13,21,47],⟨158,true,(20223/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,23,55],⟨147,true,(8041/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [58,57,19,26,50],⟨157,true,(50609/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,4,8⟩)) [19,9,57,6,52],⟨15,true,(125839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,57,33,21,52],⟨128,true,(121331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [28,60,15,2,12,5,46],⟨45,true,(73273/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,7,44],⟨245,true,(196429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 3 5 9)) [29,22,34,15,31,19,47],⟨359,true,(143187/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 5 8 9)) [33,22,36,19,34,21,47],⟨589,true,(223063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 4 5 8)) [19,30,57,28,21,29,46],⟨458,true,(59193/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,18,42,51],⟨378,true,(151661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [24,56,10],⟨16,true,(7451/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [66,62,9],⟨48,true,(238159/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [67,17,26],⟨138,true,(337661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [61,19,13,21,47],⟨158,true,(10571/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,59,55],⟨147,true,(13/100)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [72,71,19,26,50],⟨157,true,(102609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,63,21,47],⟨458,true,(49973/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,4,8⟩)) [19,9,71,62,52],⟨15,true,(32261/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,71,33,21,52],⟨128,true,(122607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [28,75,15,2,12,5,46],⟨45,true,(73541/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,69,44],⟨245,true,(98539/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,70,42,51],⟨378,true,(32589/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [74,77,9],⟨48,true,(489947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [79,17,26],⟨138,true,(69789/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [76,19,13,21,47],⟨158,true,(170143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,73,55],⟨147,true,(130227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [83,82,19,26,50],⟨157,true,(10281/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,78,21,47],⟨458,true,(250377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,4,8⟩)) [19,9,82,77,52],⟨15,true,(129389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,82,33,21,52],⟨128,true,(61391/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [28,86,15,2,12,5,46],⟨45,true,(7357/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,80,44],⟨245,true,(99259/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,81,42,51],⟨378,true,(33023/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [85,88,9],⟨48,true,(490517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [90,17,26],⟨138,true,(70223/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [87,19,13,21,47],⟨158,true,(170281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,84,55],⟨147,true,(6513/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [94,93,19,26,50],⟨157,true,(51419/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,89,21,47],⟨458,true,(125757/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,4,8⟩)) [19,9,93,88,52],⟨15,true,(16179/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,93,33,21,52],⟨128,true,(61403/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [28,97,15,2,12,5,46],⟨45,true,(147147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,91,44],⟨245,true,(198579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,92,42,51],⟨378,true,(165533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 2 4 8)) [12,43,32,25,98,40,50],⟨269,true,(20667/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 4 5 8)) [19,43,96,25,93,40,50],⟨569,true,(30763/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [96,99,9],⟨48,true,(491661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [101,17,26],⟨138,true,(351533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,9))) [39,40,103],⟨459,true,(77263/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [98,19,13,21,47],⟨158,true,(1703/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,95,55],⟨147,true,(16283/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [108,107,19,26,50],⟨157,true,(51421/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,100,21,47],⟨458,true,(125781/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,4,8⟩)) [19,9,107,99,52],⟨15,true,(64719/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,107,33,21,52],⟨128,true,(122809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [28,111,15,2,12,5,46],⟨45,true,(36787/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,104,44],⟨245,true,(1987/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,105,42,51],⟨378,true,(165613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 7 8)) [108,65,26,106,21,42,51],⟨478,true,(63261/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 4 5)) [114,26,19,35,13,116,47],⟨578,true,(121161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [110,113,9],⟨48,true,(49171/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [115,17,26],⟨138,true,(351613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [112,19,13,21,47],⟨158,true,(170303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [12,26,112,108,50],⟨127,true,(47753/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,6,7⟩)) [19,24,20,109,55],⟨147,true,(26053/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,5,7,8⟩)) [122,120,19,26,50],⟨157,true,(102843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,114,21,47],⟨458,true,(251657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,2,4,5⟩)) [32,120,33,21,52],⟨128,true,(12281/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,118,44],⟨245,true,(39741/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 5 7 8 9)) [117,22,65,122,42,21,49],⟨789,true,(69459/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,119,42,51],⟨378,true,(41407/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 4 5 8)) [19,43,124,25,120,40,50],⟨569,true,(12307/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [124,113,9],⟨48,true,(98361/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [128,17,26],⟨138,true,(87907/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,7,9))) [27,123,42],⟨159,true,(288843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [26,27,127],⟨189,true,(162459/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,9))) [39,40,129],⟨459,true,(30907/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,5,8⟩)) [125,19,13,21,47],⟨158,true,(2661/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,126,21,47],⟨458,true,(251661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [12,9,19,4,13,130,44],⟨245,true,(39743/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,131,42,51],⟨378,true,(165631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 4 7 8)) [122,65,26,134,21,42,51],⟨478,true,(31631/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 4 5 8)) [19,43,136,25,135,40,50],⟨569,true,(123071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 4 5)) [137,26,19,35,13,139,47],⟨578,true,(121163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 4 5)) [12,42,137,27,13,41,49],⟨279,true,(121437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [8,9,141],⟨78,true,(307163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [142,121,27],⟨129,true,(309943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [138,17,26],⟨138,true,(351631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,9))) [39,40,140],⟨459,true,(309071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [137,20,39,12,49],⟨246,true,(5499/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,8⟩)) [32,19,137,21,47],⟨458,true,(251669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,4,7,9⟩)) [146,123,19,42,51],⟨457,true,(4981/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 1 3 7 8)) [17,65,26,64,145,42,51],⟨378,true,(2588/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 4 5 8)) [19,43,148,25,135,40,50],⟨569,true,(1923/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [150,17,26],⟨138,true,(21977/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [147,102,40],⟨249,true,(61263/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,9))) [39,40,151],⟨459,true,(19317/62500)⟩⟩]

def recordsRootpmpmppmm : Array Endpoint := recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 102

theorem recordsRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : RecordsHold A recordsRootpmpmppmm := by
  have hsigns := signsRootpmpmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmppmm_sound S hp) (ancestorsRootpmpmppmm_sound S hp) seedsRootpmpmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmpmppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmpmppmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmpmppmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmpmppmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmpmppmm stepsRootpmpmppmm 102) :=
    S.run_area hsigns h3 (ss := (stepsRootpmpmppmm.drop 96).take 6) (by decide +kernel)
  exact h4

def factorsRootpmpmppmm : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 46)) [7] 125 11 152 30,[((-2043861/62500000),[]),((-158209701861/1000000000000),[0,1]),((158209701861/1000000000000),[0,10]),((-562790298139/1000000000000),[1,2]),((721/1000),[1,11]),((562790298139/1000000000000),[2,10]),((-562790298139/1000000000000),[11])]⟩,
   ⟨.quadArea (1,2,8,4) true (.original (.scalar 47)) [6,7] 125 12 21 32,[((-20855047/250000000),[]),((-782873497/12500000000),[0,1]),((782873497/12500000000),[0,10]),((-81681/100000),[1]),((10992998497/12500000000),[1,11]),((-81681/100000),[3,11]),((81681/100000),[10])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 47)) [6,7] 12 144 22 153,[((-5697459/200000000),[]),((-1155498497/12500000000),[0,1]),((-787/1000),[0,3]),((10992998497/12500000000),[0,12]),((1155498497/12500000000),[1,13]),((787/1000),[3,13]),((-787/1000),[12])]⟩,
   ⟨.quadArea (1,5,4,9) false (.original (.scalar 49)) [6,7] 19 132 22 154,[((-1796481/62500000),[]),((-787/1000),[0,3]),((50178693/1562500000),[0,4]),((1179508807/1562500000),[0,12]),((787/1000),[3,13]),((-50178693/1562500000),[4,13]),((50178693/1562500000),[5,12]),((-787/1000),[12])]⟩,
   ⟨.endpoint (2,3,8) false 30,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,6) true 147,[((-5499/50000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 142,[((-121437/1000000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,8) false 33,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (3,4,8) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,7) false 149,[((-4981/25000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,6) false 39,[((-93/1000),[]),((-1),[3,5]),(1,[3,7]),(1,[4]),((-1),[4,7]),(1,[5,6]),((-1),[6])]⟩,
   ⟨.endpoint (4,6,9) false 40,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,4) true 12,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 121,[((-47753/500000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 144,[((-309943/1000000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,7) false 17,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,6) true 16,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,8) false 21,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 19,[((-347/500),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,8) false 26,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,8,9) true 133,[((-162459/500000),[]),((-1),[0,10]),(1,[0,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (1,5,9) true 132,[((-288843/1000000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,7) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 3,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,5) false 5,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,5) false 113,[((-36787/250000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,1,6) false 68,[((-7451/25000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,8) false 143,[((-307163/1000000),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,5,8) false 9,[((-93/1000),[]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (5,7,9) false 42,[((-93/1000),[]),((-1),[4,9]),(1,[4,13]),(1,[5,8]),((-1),[5,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 43,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [6] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,8,3,6) [7] false) true,[((-449/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[2,6]),(1,[2,10]),(1,[7]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,5,4,9) [6,7] false) true,[((-93/125),[]),((-1),[0,4]),(1,[0,12]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,8,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.quadSupport (0,2,8,3) true (.original (.scalar 45)) [5] (.opposite [5] [] (149/20)),[((-13857/20000),[1,2]),((773694375201/1000000000000),[1,11]),((13857/20000),[2,10]),((-13857/20000),[11])]⟩,
   ⟨.quadSupport (1,2,8,3) true (.original (.scalar 46)) [7] (.opposite [7] [] (149/20)),[((-563/20000),[0,1]),((563/20000),[0,10]),((-13857/20000),[1,2]),((721/1000),[1,11]),((13857/20000),[2,10]),((-13857/20000),[11])]⟩,
   ⟨.quadSupport (5,4,9,1) true (.original (.scalar 49)) [6,7] (.standard 1),[((-53103/62500),[0,3]),((53103/62500),[0,12]),((148066193/1562500000),[3,5]),((1179508807/1562500000),[3,13]),((-148066193/1562500000),[4]),((148066193/1562500000),[4,13]),((-148066193/1562500000),[5,12]),((-1179508807/1562500000),[12])]⟩]

def polynomialsRootpmpmppmm : List Polynomial := factorsRootpmpmppmm.map PhysicalFactor.polynomial

theorem factorsRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : ∀ p ∈ polynomialsRootpmpmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmppmm_sound S hp) (signsRootpmpmppmm_sound S hp) (recordsRootpmpmppmm_sound S hp)
  decide +kernel

def midRootpmpmppmm : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(137761/500000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmpmppmm : Box := [((829603/1000000),(107869/125000)),((829603/1000000),(6731/8000)),((286281/500000),(24633/40000)),((829603/1000000),(6731/8000)),((389213/1000000),(476553/1000000)),((67079/500000),(28679/200000)),((514913/1000000),(699747/1000000)),((181519/250000),(422177/500000)),((3022/15625),(328291/1000000)),((69453/125000),(724907/1000000)),((482803/500000),1),((110533/1000000),(3237/25000)),((130967/500000),(385577/1000000)),((974959/1000000),1)]

def cutsRootpmpmppmm : List Cut := [
   ⟨12,3,true,(264263/500000)⟩,
   ⟨17,11,false,(137753/500000)⟩,
   ⟨28,6,true,(169387/500000)⟩,
   ⟨6,8,false,(623497/1000000)⟩,
   ⟨16,7,true,(568993/1000000)⟩,
   ⟨5,6,false,(38473/50000)⟩,
   ⟨26,5,false,(449821/1000000)⟩,
   ⟨10,6,false,(146967/200000)⟩,
   ⟨29,9,true,(65523/200000)⟩,
   ⟨19,0,true,(647751/1000000)⟩,
   ⟨19,3,true,(800777/1000000)⟩,
   ⟨19,5,false,(87491/500000)⟩,
   ⟨27,4,true,(231829/1000000)⟩,
   ⟨30,5,true,(23503/200000)⟩,
   ⟨23,9,false,(766859/1000000)⟩,
   ⟨9,8,false,(584339/1000000)⟩,
   ⟨31,8,false,(474399/1000000)⟩,
   ⟨33,1,true,(800777/1000000)⟩,
   ⟨34,0,true,(800777/1000000)⟩,
   ⟨42,10,true,(203373/250000)⟩,
   ⟨43,10,true,(82003/100000)⟩,
   ⟨0,10,true,(846003/1000000)⟩,
   ⟨1,10,true,(176121/200000)⟩,
   ⟨2,13,true,(424461/500000)⟩,
   ⟨35,6,true,(401919/1000000)⟩,
   ⟨36,11,false,(33967/125000)⟩,
   ⟨37,2,false,(138407/200000)⟩,
   ⟨38,7,true,(2853/5000)⟩,
   ⟨3,13,true,(217517/250000)⟩,
   ⟨44,13,true,(897239/1000000)⟩,
   ⟨40,6,true,(86089/200000)⟩,
   ⟨41,6,true,(110311/250000)⟩,
   ⟨4,1,false,(6731/8000)⟩,
   ⟨4,2,true,(286281/500000)⟩,
   ⟨4,10,true,(482803/500000)⟩,
   ⟨4,11,false,(112611/500000)⟩,
   ⟨14,12,true,(177729/1000000)⟩,
   ⟨8,3,false,(859441/1000000)⟩,
   ⟨17,11,false,(225081/1000000)⟩,
   ⟨21,12,true,(11303/62500)⟩,
   ⟨18,0,false,(107869/125000)⟩,
   ⟨18,12,false,(98157/250000)⟩,
   ⟨18,13,true,(237727/250000)⟩,
   ⟨7,4,false,(551509/1000000)⟩,
   ⟨22,12,true,(130967/500000)⟩,
   ⟨11,7,false,(422177/500000)⟩,
   ⟨24,9,true,(829/2500)⟩,
   ⟨13,9,true,(111411/250000)⟩,
   ⟨16,7,true,(181519/250000)⟩,
   ⟨20,9,true,(69453/125000)⟩,
   ⟨26,4,true,(304197/1000000)⟩,
   ⟨10,6,false,(699747/1000000)⟩,
   ⟨19,3,true,(829603/1000000)⟩,
   ⟨19,4,true,(389213/1000000)⟩,
   ⟨19,5,false,(28679/200000)⟩,
   ⟨30,4,false,(476553/1000000)⟩,
   ⟨30,5,true,(67079/500000)⟩,
   ⟨30,11,false,(3237/25000)⟩,
   ⟨15,9,false,(11514/15625)⟩,
   ⟨32,6,true,(28793/62500)⟩,
   ⟨23,9,false,(724907/1000000)⟩,
   ⟨31,8,false,(328291/1000000)⟩,
   ⟨33,1,true,(829603/1000000)⟩,
   ⟨33,3,false,(6731/8000)⟩,
   ⟨34,0,true,(829603/1000000)⟩,
   ⟨37,2,false,(24633/40000)⟩,
   ⟨37,13,true,(956737/1000000)⟩,
   ⟨39,12,false,(385577/1000000)⟩,
   ⟨39,13,true,(974959/1000000)⟩,
   ⟨40,6,true,(514913/1000000)⟩,
   ⟨25,11,true,(110533/1000000)⟩]

theorem midRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : midRootpmpmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : boxRootpmpmppmm.Holds x := by
  have hb := midRootpmpmppmm_sound S hp
  have hf := factorsRootpmpmppmm_sound S hp
  have b0 : Box.Holds [((800777/1000000),(10997/12500)),((800777/1000000),(879439/1000000)),((461749/1000000),(138407/200000)),((800777/1000000),(10993/12500)),((231829/1000000),(617011/1000000)),((23503/200000),(87491/500000)),((110311/250000),(146967/200000)),((2853/5000),(430813/500000)),((3022/15625),(474399/1000000)),((65523/200000),(766859/1000000)),((176121/200000),1),((105749/1000000),(33967/125000)),((10571/100000),(227731/500000)),((897239/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((800777/1000000),(107869/125000)),((829603/1000000),(6731/8000)),((286281/500000),(138407/200000)),((829603/1000000),(6731/8000)),((389213/1000000),(476553/1000000)),((67079/500000),(28679/200000)),((28793/62500),(699747/1000000)),((181519/250000),(422177/500000)),((3022/15625),(328291/1000000)),((69453/125000),(724907/1000000)),((482803/500000),1),((105749/1000000),(3237/25000)),((130967/500000),(98157/250000)),((237727/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmpmppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((829603/1000000),(107869/125000)),((829603/1000000),(6731/8000)),((286281/500000),(24633/40000)),((829603/1000000),(6731/8000)),((389213/1000000),(476553/1000000)),((67079/500000),(28679/200000)),((514913/1000000),(699747/1000000)),((181519/250000),(422177/500000)),((3022/15625),(328291/1000000)),((69453/125000),(724907/1000000)),((482803/500000),1),((110533/1000000),(3237/25000)),((130967/500000),(385577/1000000)),((974959/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmpmppmm.drop 64).take 7) (by decide +kernel)
  exact b2

theorem terminalRootpmpmppmm_checked : emptyBox polynomialsRootpmpmppmm[4]! boxRootpmpmppmm = true := by decide +kernel

theorem caseRootpmpmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmppmm) : False :=
  by
  apply emptyBox_sound terminalRootpmpmppmm_checked (boxRootpmpmppmm_sound S hp)
  apply factorsRootpmpmppmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmpmppmm) (n := 4) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
