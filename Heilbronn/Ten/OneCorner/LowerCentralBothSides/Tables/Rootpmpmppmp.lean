module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmppm

/-! Exact signed and affine deductions for rootpmpmppmp. -/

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

def pathRootpmpmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) false,Bracket.fact (4,5,6) true]

def inputRootpmpmppmp : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(137761/500000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : inputRootpmpmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmp) (by decide +kernel) hp))) (boxRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmppmp : List SignStep := [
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
   .capacity ⟨(2,4,5),[6],7,Bracket.fact (4,5,7) false⟩ true (653526454067/1000000000000) .box,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,5,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpmppmp : List SFact := conclusions (initial ++ pathRootpmpmppmp) traceRootpmpmppmp

theorem signsRootpmpmppmp_checked :
    replaySigns inputRootpmpmppmp (initial ++ pathRootpmpmppmp) traceRootpmpmppmp = some tableRootpmpmppmp := by decide +kernel

theorem signsRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : AllHold (SFact.Holds V) tableRootpmpmppmp :=
  S.stage_signs hp (inputRootpmpmppmp_sound S hp) signsRootpmpmppmp_checked

def seedsRootpmpmppmp : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(8257/15625)),
   (.floor (0,1,5) false,(1865363641/15625000000)),
   (.floor (0,1,7) false,(24952654/244140625)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨45,true,(69747/500000)⟩ 1,(69747/500000)),
   (.cost (0,4,8) false [5,6],(347/500)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(469790298139/1000000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,5) false [7],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨147,true,(1961/15625)⟩ 2,(1961/15625)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 3,(124879/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,5) true [6],(279/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨267,true,(96421/1000000)⟩ 5,(96421/1000000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,5) true [6],(279/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.ancestor ⟨358,true,(113207/1000000)⟩ 6,(113207/1000000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,3,4) true .box,(11812338507/15625000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,4,8) false .box,(14751830507/15625000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 7,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,3,4) true .box,(6627622107/12500000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,8) false .box,(10541130107/12500000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 8,(153/500))]

def ancestorsRootpmpmppmp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨45,true,(69747/500000)⟩,
   ⟨147,true,(1961/15625)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨267,true,(96421/1000000)⟩,
   ⟨358,true,(113207/1000000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨234,false,(153/500)⟩]

theorem seedsRootpmpmppmp_checked :
    (seedsRootpmpmppmp.all (fun (b,v) => b.check inputRootpmpmppmp tableRootpmpmppmp ancestorsRootpmpmppmp v)) = true := by decide +kernel

private theorem ancestorRootpmpmppmpValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue1 :
    recordAt recordsRootpmpmppm 61 = (⟨45,true,(69747/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue2 :
    recordAt recordsRootpmpmppm 42 = (⟨147,true,(1961/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue3 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue4 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue5 :
    recordAt recordsRootpmpmppm 37 = (⟨267,true,(96421/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue6 :
    recordAt recordsGlobalFinal 142 = (⟨358,true,(113207/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue7 :
    recordAt recordsRootpmpmppm 40 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmppmpValue8 :
    recordAt recordsRootpmpmppm 41 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : RecordsHold A ancestorsRootpmpmppmp := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 135)
  · change (⟨45,true,(69747/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue1 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 61)
  · change (⟨147,true,(1961/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue2 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 42)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 130)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 136)
  · change (⟨267,true,(96421/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue5 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 37)
  · change (⟨358,true,(113207/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 142)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue7 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 40)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmppmpValue8 ▸ (S.area_record (recordsRootpmpmppm_sound S (scope_sound (earlier := pathRootpmpmppm) (later := pathRootpmpmppmp) (by decide +kernel) hp)) 41)

def stepsRootpmpmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [26,2,13],⟨16,true,(144103/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [47,6,9],⟨245,false,(129389/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [42,8,12],⟨38,true,(299207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [53,39,19],⟨146,false,(34421/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [45,21,25],⟨145,true,(19469/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,7) 6)) [33,36,46],⟨247,true,(282421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,7,8⟩)) [20,3,27,0,54],⟨17,true,(2801/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,4,5,8⟩)) [31,38,30,41,56],⟨358,true,(122747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,9,44,5,58],⟨46,true,(14977/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,61,44,15,58],⟨146,true,(144543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,3,4,5⟩)) [39,24,44,19,60],⟨356,true,(25127/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [29,1,17,6,15,8,51],⟨45,true,(145467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 2 3 4 5)) [29,12,38,7,32,59,50],⟨235,true,(63889/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [32,19,44,14,33,18,53],⟨256,true,(45069/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,62,19,53],⟨267,true,(148251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,34,63,7,21,50],⟨127,true,(94989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [0,33,19,5,57,29,52],⟨36,true,(84391/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,63,13],⟨16,true,(7451/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [69,6,8],⟨23,true,(156889/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,68],⟨245,false,(160243/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,73,65],⟨34,true,(190799/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [64,8,12],⟨38,true,(308747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,66],⟨134,true,(330543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,70,44],⟨245,true,(91569/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,71,46],⟨247,true,(334251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [39,67,44],⟨345,true,(71627/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [5],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [75],⟨12,true,(156889/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [79],⟨123,false,(669457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,8⟩)) [8,3,83,12,49],⟨15,true,(131931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [72,83,20,84,85],⟨17,true,(7103/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,72,79,85],⟨147,true,(14331/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,5⟩)) [82,83,79,8,48],⟨135,true,(303677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,68,44,5,76],⟨46,true,(609/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [34,79,41,15,55],⟨234,true,(123651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,61,44,15,76],⟨146,true,(14589/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [91,86,79,6,15,8,85],⟨45,true,(20837/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [80,19,44,14,33,89,53],⟨256,true,(199913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,81,19,53],⟨267,true,(157343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,34,87,7,88,50],⟨127,true,(20113/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,80,8,15,86,91,47],⟨135,true,(190491/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,74,91,52],⟨36,true,(47171/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [77,35,41,6,78,80,50],⟨235,true,(16653/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [80,78,93,31,6,41,47],⟨358,true,(39013/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,87,13],⟨16,true,(16403/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [99,6,8],⟨23,true,(35253/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,93],⟨245,false,(619743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,98,90],⟨34,true,(100871/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [100,8,12],⟨38,true,(85513/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,92],⟨134,true,(33189/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,88,25],⟨145,true,(32931/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,94,44],⟨245,true,(385913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,95,46],⟨247,true,(343343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [102],⟨12,true,(35253/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [106],⟨123,false,(66811/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [91],⟨124,false,(876349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [96,83,20,110,111],⟨17,true,(153533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,96,106,111],⟨147,true,(458/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,93,44,5,103],⟨46,true,(129157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [34,106,41,15,55],⟨234,true,(123843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,107,44,15,103],⟨146,true,(3839/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [116,86,106,6,15,8,111],⟨45,true,(167257/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [108,19,44,14,33,97,53],⟨256,true,(216917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,109,19,53],⟨267,true,(158937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,34,113,7,114,50],⟨127,true,(51173/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,108,8,15,86,116,47],⟨135,true,(396507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,101,116,112],⟨36,true,(193657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [104,35,41,6,105,108,50],⟨235,true,(188721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [108,105,118,31,6,41,47],⟨358,true,(8881/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [111,50,110,41,83,34,22],⟨23,false,(370727/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [111,102,83],⟨12,true,(18921/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,113,13],⟨16,true,(339533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [124,6,8],⟨23,true,(374721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,118],⟨245,false,(309591/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,123,115],⟨34,true,(207907/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [125,8,12],⟨38,true,(18181/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,117],⟨134,true,(8489/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,114,25],⟨145,true,(4157/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,119,44],⟨245,true,(402917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,120,46],⟨247,true,(344937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [133],⟨123,false,(16511/25000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [116],⟨124,false,(876157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,127,126],⟨15,true,(8407/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [121,83,20,127,137],⟨17,true,(160833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,121,133,137],⟨147,true,(75173/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [34,127,15,7,47],⟨128,true,(15639/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [116,142,31,15,137],⟨248,true,(60593/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,118,44,5,130],⟨46,true,(129359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [143,133,41,15,55],⟨234,true,(31333/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,134,44,15,130],⟨146,true,(154187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [145,139,133,6,15,8,137],⟨45,true,(171067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [135,19,44,14,33,122,53],⟨256,true,(222623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,136,19,53],⟨267,true,(159217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,143,140,7,141,50],⟨127,true,(12977/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,135,8,15,139,145,47],⟨135,true,(410517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,128,145,138],⟨36,true,(195899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [131,35,41,6,132,135,50],⟨235,true,(205301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [135,132,147,31,6,41,47],⟨358,true,(97259/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [137,50,127,41,83,143,22],⟨23,false,(363283/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [137,129,83],⟨12,true,(408281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,140,13],⟨16,true,(346833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [153,6,8],⟨23,true,(391301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,147],⟨245,false,(153843/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,152,144],⟨34,true,(209129/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [154,8,12],⟨38,true,(190259/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,146],⟨134,true,(340187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,141,25],⟨145,true,(168173/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,148,44],⟨245,true,(408623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,149,46],⟨247,true,(345217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [162],⟨123,false,(659813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [145],⟨124,false,(218667/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,156,155],⟨15,true,(141091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [150,83,20,156,166],⟨17,true,(166741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,150,162,166],⟨147,true,(9459/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [143,156,15,7,47],⟨128,true,(2593/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [145,171,31,15,166],⟨248,true,(24489/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,147,44,5,159],⟨46,true,(26147/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [172,162,41,15,55],⟨234,true,(12593/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,163,44,15,159],⟨146,true,(77857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [174,168,162,6,15,8,166],⟨45,true,(34539/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [164,19,44,14,33,151,53],⟨256,true,(226081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,165,19,53],⟨267,true,(79633/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,172,169,7,170,50],⟨127,true,(20979/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,164,8,15,168,174,47],⟨135,true,(416053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,157,174,167],⟨36,true,(39503/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [160,35,41,6,161,164,50],⟨235,true,(215053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [164,161,176,31,6,41,47],⟨358,true,(204901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [166,50,156,41,83,172,22],⟨23,false,(720453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [166,158,83],⟨12,true,(26593/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,169,13],⟨16,true,(352741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [182,6,8],⟨23,true,(401053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,176],⟨245,false,(38359/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,181,173],⟨34,true,(337/800)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [183,8,12],⟨38,true,(390901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,175],⟨134,true,(170857/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,170,25],⟨145,true,(5271/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,177,44],⟨245,true,(412081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,178,46],⟨247,true,(172633/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [191],⟨123,false,(329143/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [174],⟨124,false,(87407/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,185,184],⟨15,true,(144509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [179,83,20,185,195],⟨17,true,(170697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,179,191,195],⟨147,true,(9531/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [172,185,15,7,47],⟨128,true,(132631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [174,200,31,15,195],⟨248,true,(123417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,176,44,5,188],⟨46,true,(131329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [201,191,41,15,55],⟨234,true,(63273/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,192,44,15,188],⟨146,true,(78139/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [203,197,191,6,15,8,195],⟨45,true,(174101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [193,19,44,14,33,180,53],⟨256,true,(113829/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,194,19,53],⟨267,true,(6371/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,201,198,7,199,50],⟨127,true,(105697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,193,8,15,197,203,47],⟨135,true,(419373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,186,203,196],⟨36,true,(159/800)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [189,35,41,6,190,193,50],⟨235,true,(221273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [193,190,205,31,6,41,47],⟨358,true,(211411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [195,50,185,41,83,201,22],⟨23,false,(357549/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [195,187,83],⟨12,true,(436767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,198,13],⟨16,true,(356697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [211,6,8],⟨23,true,(407273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,205],⟨245,false,(306169/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,210,202],⟨34,true,(423079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [212,8,12],⟨38,true,(397411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,204],⟨134,true,(171139/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,199,25],⟨145,true,(5289/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,206,44],⟨245,true,(206829/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,207,46],⟨247,true,(13811/40000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [220],⟨123,false,(328861/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [203],⟨124,false,(436727/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,214,213],⟨15,true,(73529/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [208,83,20,214,224],⟨17,true,(43321/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,208,220,224],⟨147,true,(76567/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [201,214,15,7,47],⟨128,true,(33671/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [203,229,31,15,224],⟨248,true,(62021/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,205,44,5,217],⟨46,true,(32961/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [230,220,41,15,55],⟨234,true,(63441/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,221,44,15,217],⟨146,true,(39203/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [232,226,220,6,15,8,224],⟨45,true,(34979/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [222,19,44,14,33,209,53],⟨256,true,(228517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 6 7)) [33,20,46,14,223,19,53],⟨267,true,(39819/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,230,227,7,228,50],⟨127,true,(106213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,222,8,15,226,232,47],⟨135,true,(5263/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,215,232,225],⟨36,true,(199601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [218,35,41,6,219,222,50],⟨235,true,(112479/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [222,219,234,31,6,41,47],⟨358,true,(107629/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [224,50,214,41,83,230,22],⟨23,false,(356097/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [224,216,83],⟨12,true,(443551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,227,13],⟨16,true,(89821/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [240,6,8],⟨23,true,(205479/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,234],⟨245,false,(76443/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,239,231],⟨34,true,(84889/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [241,8,12],⟨38,true,(200629/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,233],⟨134,true,(85703/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,228,25],⟨145,true,(169567/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,235,44],⟨245,true,(414517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [33,236,46],⟨247,true,(86319/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [249],⟨123,false,(164297/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [232],⟨124,false,(436559/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,243,242],⟨15,true,(2321/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [237,83,20,243,253],⟨17,true,(17493/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,237,249,253],⟨147,true,(153613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [230,243,15,7,47],⟨128,true,(135951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [232,258,31,15,253],⟨248,true,(124457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,234,44,5,246],⟨46,true,(16517/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [259,249,41,15,55],⟨234,true,(127129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,250,44,15,246],⟨146,true,(19639/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [261,255,249,6,15,8,253],⟨45,true,(5483/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [251,19,44,14,33,238,53],⟨256,true,(1431/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,259,256,7,257,50],⟨127,true,(106553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,251,8,15,255,261,47],⟨135,true,(210987/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,244,261,254],⟨36,true,(40031/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [247,35,41,6,248,251,50],⟨235,true,(28393/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [251,248,263,31,6,41,47],⟨358,true,(108759/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [253,50,243,41,83,259,22],⟨23,false,(710143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [253,245,83],⟨12,true,(44777/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,256,13],⟨16,true,(36093/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [268,6,8],⟨23,true,(51643/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,263],⟨245,false,(610983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,267,260],⟨34,true,(425291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [269,8,12],⟨38,true,(201759/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,262],⟨134,true,(42889/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,257,25],⟨145,true,(339613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,264,44],⟨245,true,(5187/12500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [277],⟨123,false,(82111/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [261],⟨124,false,(872871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,271,270],⟨15,true,(5981/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [265,83,20,271,280],⟨17,true,(87983/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,265,277,280],⟨147,true,(153909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [259,271,15,7,47],⟨128,true,(136757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [261,285,31,15,280],⟨248,true,(124721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,263,44,5,274],⟨46,true,(132343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [286,277,41,15,55],⟨234,true,(127281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,278,44,15,274],⟨146,true,(15733/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [288,282,277,6,15,8,280],⟨45,true,(175803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [279,19,44,14,33,266,53],⟨256,true,(114601/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,286,283,7,284,50],⟨127,true,(6673/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,279,8,15,282,288,47],⟨135,true,(422491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,272,288,281],⟨36,true,(100257/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [275,35,41,6,276,279,50],⟨235,true,(228409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [279,276,290,31,6,41,47],⟨358,true,(27353/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [280,50,271,41,83,286,22],⟨23,false,(354453/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [280,273,83],⟨12,true,(28141/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,283,13],⟨16,true,(180983/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [295,6,8],⟨23,true,(414409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,290],⟨245,false,(152659/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,294,287],⟨34,true,(425857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [296,8,12],⟨38,true,(50603/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,289],⟨134,true,(34333/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,284,25],⟨145,true,(339909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,291,44],⟨245,true,(207601/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [304],⟨123,false,(65667/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [288],⟨124,false,(872719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,298,297],⟨15,true,(4691/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [292,83,20,298,307],⟨17,true,(44151/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,292,304,307],⟨147,true,(38527/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [286,298,15,7,47],⟨128,true,(34311/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [288,312,31,15,307],⟨248,true,(15611/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,290,44,5,301],⟨46,true,(132471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [313,304,41,15,55],⟨234,true,(127381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,305,44,15,301],⟨146,true,(19683/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [315,309,304,6,15,8,307],⟨45,true,(176029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [306,19,44,14,33,293,53],⟨256,true,(45867/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,313,310,7,311,50],⟨127,true,(106903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,306,8,15,309,315,47],⟨135,true,(6606/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,299,315,308],⟨36,true,(100371/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [302,35,41,6,303,306,50],⟨235,true,(114571/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [306,303,317,31,6,41,47],⟨358,true,(8783/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [307,50,298,41,83,313,22],⟨23,false,(708109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [307,300,83],⟨12,true,(451739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,310,13],⟨16,true,(90651/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [322,6,8],⟨23,true,(207571/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,317],⟨245,false,(61041/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,321,314],⟨34,true,(426213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [323,8,12],⟨38,true,(16223/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,316],⟨134,true,(42933/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,311,25],⟨145,true,(85027/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,318,44],⟨245,true,(83067/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [331],⟨123,false,(82067/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [315],⟨124,false,(872619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,325,324],⟨15,true,(37619/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [319,83,20,325,334],⟨17,true,(176993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,319,331,334],⟨147,true,(19279/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [313,325,15,7,47],⟨128,true,(6877/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [315,339,31,15,334],⟨248,true,(1953/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,317,44,5,328],⟨46,true,(66277/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [340,331,41,15,55],⟨234,true,(127443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,332,44,15,328],⟨146,true,(157553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [342,336,331,6,15,8,334],⟨45,true,(22021/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [333,19,44,14,33,320,53],⟨256,true,(22941/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,340,337,7,338,50],⟨127,true,(106987/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,333,8,15,336,342,47],⟨135,true,(422953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,326,342,335],⟨36,true,(50221/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [329,35,41,6,330,333,50],⟨235,true,(45913/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [333,330,344,31,6,41,47],⟨358,true,(110003/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [334,50,325,41,83,340,22],⟨23,false,(88453/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [334,327,83],⟨12,true,(226303/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,337,13],⟨16,true,(362993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [349,6,8],⟨23,true,(83113/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,344],⟨245,false,(610271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,348,341],⟨34,true,(213219/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [350,8,12],⟨38,true,(203003/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,343],⟨134,true,(343553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,338,25],⟨145,true,(42529/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,345,44],⟨245,true,(41541/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [358],⟨123,false,(656447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [342],⟨124,false,(872557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,352,351],⟨15,true,(150693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [346,83,20,352,361],⟨17,true,(44307/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,346,358,361],⟨147,true,(19289/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [340,352,15,7,47],⟨128,true,(137717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [342,366,31,15,361],⟨248,true,(1954/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,344,44,5,355],⟨46,true,(66303/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [367,358,41,15,55],⟨234,true,(127483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,359,44,15,355],⟨146,true,(157607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [369,363,358,6,15,8,361],⟨45,true,(2754/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [360,19,44,14,33,347,53],⟨256,true,(229453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,367,364,7,365,50],⟨127,true,(53519/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,360,8,15,363,369,47],⟨135,true,(8461/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,353,369,362],⟨36,true,(200971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [356,35,41,6,357,360,50],⟨235,true,(229809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [360,357,371,31,6,41,47],⟨358,true,(220253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [361,50,352,41,83,367,22],⟨23,false,(707323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [361,354,83],⟨12,true,(226559/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,364,13],⟨16,true,(90807/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [376,6,8],⟨23,true,(415809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,371],⟨245,false,(610183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,375,368],⟨34,true,(426577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [377,8,12],⟨38,true,(406253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,370],⟨134,true,(343607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,365,25],⟨145,true,(42539/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,372,44],⟨245,true,(415453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [385],⟨123,false,(656393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [369],⟨124,false,(872517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,379,378],⟨15,true,(18853/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [373,83,20,379,388],⟨17,true,(177369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,373,385,388],⟨147,true,(3859/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [367,379,15,7,47],⟨128,true,(137823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [369,393,31,15,388],⟨248,true,(25019/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,371,44,5,382],⟨46,true,(66319/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [394,385,41,15,55],⟨234,true,(127507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,386,44,15,382],⟨146,true,(78821/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [396,390,385,6,15,8,388],⟨45,true,(176309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [387,19,44,14,33,374,53],⟨256,true,(229477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,394,391,7,392,50],⟨127,true,(26767/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,387,8,15,390,396,47],⟨135,true,(423107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,380,396,389],⟨36,true,(8041/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [383,35,41,6,384,387,50],⟨235,true,(229949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [387,384,398,31,6,41,47],⟨358,true,(44079/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [388,50,379,41,83,394,22],⟨23,false,(353571/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [388,381,83],⟨12,true,(56677/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [403,6,8],⟨23,true,(415949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,398],⟨245,false,(61013/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,402,395],⟨34,true,(426663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [404,8,12],⟨38,true,(81279/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,397],⟨134,true,(171821/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,392,25],⟨145,true,(8509/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,399,44],⟨245,true,(415477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [411],⟨123,false,(328179/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,406,405],⟨15,true,(75451/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [400,83,20,406,414],⟨17,true,(177453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,400,411,414],⟨147,true,(154389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [394,406,15,7,47],⟨128,true,(27577/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [396,418,31,15,414],⟨248,true,(125119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [419,411,41,15,55],⟨234,true,(63761/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,412,44,15,408],⟨146,true,(157663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [420,415,411,6,15,8,414],⟨45,true,(88171/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [413,19,44,14,33,401,53],⟨256,true,(229491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,419,416,7,417,50],⟨127,true,(107087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,413,8,15,415,420,47],⟨135,true,(21157/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [409,35,41,6,410,413,50],⟨235,true,(230031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [413,410,422,31,6,41,47],⟨358,true,(220477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [414,50,406,41,83,419,22],⟨23,false,(70703/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [414,407,83],⟨12,true,(453591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,416,13],⟨16,true,(363453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [426,6,8],⟨23,true,(416031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,422],⟨245,false,(610097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [427,8,12],⟨38,true,(406477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,421],⟨134,true,(343663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,417,25],⟨145,true,(340389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,423,44],⟨245,true,(415491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [434],⟨123,false,(656337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [420],⟨124,false,(436239/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,429,428],⟨15,true,(150949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [424,83,20,429,437],⟨17,true,(177503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,424,434,437],⟨147,true,(19301/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [419,429,15,7,47],⟨128,true,(68961/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [420,442,31,15,437],⟨248,true,(62567/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,6⟩)) [33,422,44,5,432],⟨46,true,(13267/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [443,434,41,15,55],⟨234,true,(127531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,435,44,15,432],⟨146,true,(39419/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,8⟩)) [443,446,33,22,438],⟨468,true,(96589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [445,439,434,6,15,8,437],⟨45,true,(88181/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [436,19,44,14,33,425,53],⟨256,true,(459/2000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,443,440,7,441,50],⟨127,true,(53549/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 5)) [83,436,8,15,439,445,47],⟨135,true,(10579/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [83,33,19,5,430,445,438],⟨36,true,(201077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [436,433,448,31,6,41,47],⟨358,true,(55131/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [437,50,429,41,83,443,22],⟨23,false,(706963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 3 4 8)) [41,13,10,43,433,46,48],⟨678,true,(73409/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [437,431,83],⟨12,true,(226847/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [47,6,448],⟨245,false,(610077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [39,452,444],⟨34,true,(426747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [453,8,12],⟨38,true,(101631/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,446],⟨134,true,(85919/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [45,441,25],⟨145,true,(42551/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,449,44],⟨245,true,(831/2000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [46,447,455],⟨478,true,(336407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [460],⟨123,false,(164081/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,83,8,456,454],⟨15,true,(150977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [450,83,20,456,464],⟨17,true,(177533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [15,20,450,460,464],⟨147,true,(154419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [443,456,15,7,47],⟨128,true,(27589/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [445,468,31,15,464],⟨248,true,(62571/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,8⟩)) [469,460,41,15,55],⟨234,true,(7971/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [33,461,44,15,457],⟨146,true,(39421/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [470,465,460,6,15,8,464],⟨45,true,(88187/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [462,19,44,14,33,451,53],⟨256,true,(45901/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [5,27,469,466,7,467,50],⟨127,true,(21421/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [458,35,41,6,459,462,50],⟨235,true,(115053/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 1 4 7 8)) [467,35,463,16,27,462,55],⟨257,true,(99951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 0 2 4 5)) [462,459,472,31,6,41,47],⟨358,true,(27569/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,466,13],⟨16,true,(363533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [475,6,8],⟨23,true,(208053/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [462,47,472],⟨25,false,(57513/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [476,6,11],⟨27,true,(285951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,8))) [477,8,12],⟨38,true,(50819/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [37,474,28],⟨129,true,(58621/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [39,19,471],⟨134,true,(85921/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [33,473,44],⟨245,true,(83101/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [484],⟨123,false,(164079/250000)⟩⟩]

def recordsRootpmpmppmp : Array Endpoint := recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 430

private theorem areaRootpmpmppmpSlice0 :
    runArea tableRootpmpmppmp (seedRecords seedsRootpmpmppmp) ((stepsRootpmpmppmp.drop 0).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 12) := by decide +kernel

private theorem areaRootpmpmppmpSlice1 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 12) ((stepsRootpmpmppmp.drop 12).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 24) := by decide +kernel

private theorem areaRootpmpmppmpSlice2 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 24) ((stepsRootpmpmppmp.drop 24).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 36) := by decide +kernel

private theorem areaRootpmpmppmpSlice3 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 36) ((stepsRootpmpmppmp.drop 36).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 48) := by decide +kernel

private theorem areaRootpmpmppmpSlice4 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 48) ((stepsRootpmpmppmp.drop 48).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 60) := by decide +kernel

private theorem areaRootpmpmppmpSlice5 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 60) ((stepsRootpmpmppmp.drop 60).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 72) := by decide +kernel

private theorem areaRootpmpmppmpSlice6 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 72) ((stepsRootpmpmppmp.drop 72).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 84) := by decide +kernel

private theorem areaRootpmpmppmpSlice7 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 84) ((stepsRootpmpmppmp.drop 84).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 96) := by decide +kernel

private theorem areaRootpmpmppmpSlice8 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 96) ((stepsRootpmpmppmp.drop 96).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 108) := by decide +kernel

private theorem areaRootpmpmppmpSlice9 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 108) ((stepsRootpmpmppmp.drop 108).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 120) := by decide +kernel

private theorem areaRootpmpmppmpSlice10 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 120) ((stepsRootpmpmppmp.drop 120).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 132) := by decide +kernel

private theorem areaRootpmpmppmpSlice11 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 132) ((stepsRootpmpmppmp.drop 132).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 144) := by decide +kernel

private theorem areaRootpmpmppmpSlice12 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 144) ((stepsRootpmpmppmp.drop 144).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 156) := by decide +kernel

private theorem areaRootpmpmppmpSlice13 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 156) ((stepsRootpmpmppmp.drop 156).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 168) := by decide +kernel

private theorem areaRootpmpmppmpSlice14 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 168) ((stepsRootpmpmppmp.drop 168).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 180) := by decide +kernel

private theorem areaRootpmpmppmpSlice15 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 180) ((stepsRootpmpmppmp.drop 180).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 192) := by decide +kernel

private theorem areaRootpmpmppmpSlice16 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 192) ((stepsRootpmpmppmp.drop 192).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 204) := by decide +kernel

private theorem areaRootpmpmppmpSlice17 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 204) ((stepsRootpmpmppmp.drop 204).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 216) := by decide +kernel

private theorem areaRootpmpmppmpSlice18 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 216) ((stepsRootpmpmppmp.drop 216).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 228) := by decide +kernel

private theorem areaRootpmpmppmpSlice19 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 228) ((stepsRootpmpmppmp.drop 228).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 240) := by decide +kernel

private theorem areaRootpmpmppmpSlice20 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 240) ((stepsRootpmpmppmp.drop 240).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 252) := by decide +kernel

private theorem areaRootpmpmppmpSlice21 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 252) ((stepsRootpmpmppmp.drop 252).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 264) := by decide +kernel

private theorem areaRootpmpmppmpSlice22 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 264) ((stepsRootpmpmppmp.drop 264).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 276) := by decide +kernel

private theorem areaRootpmpmppmpSlice23 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 276) ((stepsRootpmpmppmp.drop 276).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 288) := by decide +kernel

private theorem areaRootpmpmppmpSlice24 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 288) ((stepsRootpmpmppmp.drop 288).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 300) := by decide +kernel

private theorem areaRootpmpmppmpSlice25 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 300) ((stepsRootpmpmppmp.drop 300).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 312) := by decide +kernel

private theorem areaRootpmpmppmpSlice26 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 312) ((stepsRootpmpmppmp.drop 312).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 324) := by decide +kernel

private theorem areaRootpmpmppmpSlice27 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 324) ((stepsRootpmpmppmp.drop 324).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 336) := by decide +kernel

private theorem areaRootpmpmppmpSlice28 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 336) ((stepsRootpmpmppmp.drop 336).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 348) := by decide +kernel

private theorem areaRootpmpmppmpSlice29 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 348) ((stepsRootpmpmppmp.drop 348).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 360) := by decide +kernel

private theorem areaRootpmpmppmpSlice30 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 360) ((stepsRootpmpmppmp.drop 360).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 372) := by decide +kernel

private theorem areaRootpmpmppmpSlice31 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 372) ((stepsRootpmpmppmp.drop 372).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 384) := by decide +kernel

private theorem areaRootpmpmppmpSlice32 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 384) ((stepsRootpmpmppmp.drop 384).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 396) := by decide +kernel

private theorem areaRootpmpmppmpSlice33 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 396) ((stepsRootpmpmppmp.drop 396).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 408) := by decide +kernel

private theorem areaRootpmpmppmpSlice34 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 408) ((stepsRootpmpmppmp.drop 408).take 12) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 420) := by decide +kernel

private theorem areaRootpmpmppmpSlice35 :
    runArea tableRootpmpmppmp (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 420) ((stepsRootpmpmppmp.drop 420).take 10) =
      some (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 430) := by decide +kernel

theorem recordsRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : RecordsHold A recordsRootpmpmppmp := by
  have hsigns := signsRootpmpmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmppmp_sound S hp) (ancestorsRootpmpmppmp_sound S hp) seedsRootpmpmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 12) :=
    S.run_area hsigns hbase areaRootpmpmppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 24) :=
    S.run_area hsigns h0 areaRootpmpmppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 36) :=
    S.run_area hsigns h1 areaRootpmpmppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 48) :=
    S.run_area hsigns h2 areaRootpmpmppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 60) :=
    S.run_area hsigns h3 areaRootpmpmppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 72) :=
    S.run_area hsigns h4 areaRootpmpmppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 84) :=
    S.run_area hsigns h5 areaRootpmpmppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 96) :=
    S.run_area hsigns h6 areaRootpmpmppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 108) :=
    S.run_area hsigns h7 areaRootpmpmppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 120) :=
    S.run_area hsigns h8 areaRootpmpmppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 132) :=
    S.run_area hsigns h9 areaRootpmpmppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 144) :=
    S.run_area hsigns h10 areaRootpmpmppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 156) :=
    S.run_area hsigns h11 areaRootpmpmppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 168) :=
    S.run_area hsigns h12 areaRootpmpmppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 180) :=
    S.run_area hsigns h13 areaRootpmpmppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 192) :=
    S.run_area hsigns h14 areaRootpmpmppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 204) :=
    S.run_area hsigns h15 areaRootpmpmppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 216) :=
    S.run_area hsigns h16 areaRootpmpmppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 228) :=
    S.run_area hsigns h17 areaRootpmpmppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 240) :=
    S.run_area hsigns h18 areaRootpmpmppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 252) :=
    S.run_area hsigns h19 areaRootpmpmppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 264) :=
    S.run_area hsigns h20 areaRootpmpmppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 276) :=
    S.run_area hsigns h21 areaRootpmpmppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 288) :=
    S.run_area hsigns h22 areaRootpmpmppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 300) :=
    S.run_area hsigns h23 areaRootpmpmppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 312) :=
    S.run_area hsigns h24 areaRootpmpmppmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 324) :=
    S.run_area hsigns h25 areaRootpmpmppmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 336) :=
    S.run_area hsigns h26 areaRootpmpmppmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 348) :=
    S.run_area hsigns h27 areaRootpmpmppmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 360) :=
    S.run_area hsigns h28 areaRootpmpmppmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 372) :=
    S.run_area hsigns h29 areaRootpmpmppmpSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 384) :=
    S.run_area hsigns h30 areaRootpmpmppmpSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 396) :=
    S.run_area hsigns h31 areaRootpmpmppmpSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 408) :=
    S.run_area hsigns h32 areaRootpmpmppmpSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 420) :=
    S.run_area hsigns h33 areaRootpmpmppmpSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmpmppmp stepsRootpmpmppmp 430) :=
    S.run_area hsigns h34 areaRootpmpmppmpSlice35
  exact h35

def factorsRootpmpmppmp : List PhysicalFactor := [
   ⟨.endpoint (1,2,3) true 486,[((164079/250000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,2,5) true 480,[((57513/200000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (2,3,8) false 31,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,5) true 475,[((-115053/500000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,4,7) true 252,[((-86319/250000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,5) true 485,[((-83101/200000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,4,6) true 33,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,5,8) false 35,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (3,4,7) true 40,[((721/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 39,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,5,8) true 477,[((-27569/125000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,6) true 44,[((-93/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (1,2,4) true 15,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,9) true 483,[((-58621/200000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,4) true 484,[((164079/250000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) false 20,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,6) true 19,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,7) false 467,[((-154419/1000000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,8) false 22,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 471,[((-39421/250000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,7,8) false 27,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,6,7) false 26,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 479,[((-208053/500000),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,4) true 5,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 481,[((-285951/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,8) false 482,[((-50819/125000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 8,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,4,8) false 10,[((-347/500),[]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (0,1,3) false 83,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 466,[((-177533/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,6) false 478,[((-363533/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,8) false 12,[((-93/1000),[]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩]

def polynomialsRootpmpmppmp : List Polynomial := factorsRootpmpmppmp.map PhysicalFactor.polynomial

theorem factorsRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : ∀ p ∈ polynomialsRootpmpmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpmppmp_sound S hp) (signsRootpmpmppmp_sound S hp) (recordsRootpmpmppmp_sound S hp)
  decide +kernel

def midRootpmpmppmp : Box := [((8257/15625),(10997/12500)),((8257/15625),(879439/1000000)),((461749/1000000),(879759/1000000)),((8257/15625),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(454067/1000000)),((317131/1000000),(19661/25000)),((71121/125000),(430813/500000)),((3022/15625),(672629/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(137761/500000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmpmppmp : Box := [((764767/1000000),(858161/1000000)),((764767/1000000),(164133/200000)),((112611/200000),(626877/1000000)),((755273/1000000),(786503/1000000)),((363079/1000000),(202117/500000)),((67303/500000),(32081/200000)),((85241/125000),(175943/250000)),((69943/100000),(785287/1000000)),((108731/500000),(375207/1000000)),((612581/1000000),(89691/125000)),((119307/125000),1),((129773/1000000),(45367/250000)),((130833/1000000),(391151/1000000)),((461071/500000),1)]

def cutsRootpmpmppmp : List Cut := [
   ⟨23,2,true,(473149/1000000)⟩,
   ⟨24,1,true,(347/500)⟩,
   ⟨27,2,true,(512301/1000000)⟩,
   ⟨29,10,true,(374941/500000)⟩,
   ⟨30,0,true,(347/500)⟩,
   ⟨2,10,true,(209123/250000)⟩,
   ⟨0,2,false,(13023/20000)⟩,
   ⟨12,3,true,(122447/200000)⟩,
   ⟨18,3,true,(329791/500000)⟩,
   ⟨18,11,false,(252811/1000000)⟩,
   ⟨19,13,true,(83653/100000)⟩,
   ⟨1,5,false,(414359/1000000)⟩,
   ⟨10,4,false,(119123/200000)⟩,
   ⟨33,6,true,(206609/500000)⟩,
   ⟨20,7,false,(819787/1000000)⟩,
   ⟨25,9,true,(325151/1000000)⟩,
   ⟨8,8,false,(558559/1000000)⟩,
   ⟨31,8,true,(201797/1000000)⟩,
   ⟨17,9,false,(780541/1000000)⟩,
   ⟨16,7,true,(80513/125000)⟩,
   ⟨21,9,true,(412379/1000000)⟩,
   ⟨28,4,true,(305227/1000000)⟩,
   ⟨28,5,false,(58967/200000)⟩,
   ⟨11,6,true,(612623/1000000)⟩,
   ⟨3,4,false,(145161/250000)⟩,
   ⟨5,4,false,(92787/200000)⟩,
   ⟨4,8,false,(133541/250000)⟩,
   ⟨34,5,true,(125277/1000000)⟩,
   ⟨15,9,false,(185157/250000)⟩,
   ⟨27,11,false,(122299/500000)⟩,
   ⟨2,1,false,(207371/250000)⟩,
   ⟨2,10,true,(886519/1000000)⟩,
   ⟨0,2,false,(64857/100000)⟩,
   ⟨9,6,false,(776727/1000000)⟩,
   ⟨20,7,false,(815281/1000000)⟩,
   ⟨8,8,false,(497673/1000000)⟩,
   ⟨16,7,true,(645869/1000000)⟩,
   ⟨21,9,true,(468673/1000000)⟩,
   ⟨28,4,true,(336551/1000000)⟩,
   ⟨28,5,false,(41579/200000)⟩,
   ⟨11,6,true,(632571/1000000)⟩,
   ⟨5,1,true,(359311/500000)⟩,
   ⟨5,4,false,(84873/200000)⟩,
   ⟨34,5,true,(128589/1000000)⟩,
   ⟨15,9,false,(740107/1000000)⟩,
   ⟨35,3,false,(207371/250000)⟩,
   ⟨36,0,true,(359311/500000)⟩,
   ⟨26,11,true,(112117/1000000)⟩,
   ⟨27,2,true,(518669/1000000)⟩,
   ⟨27,11,false,(121009/500000)⟩,
   ⟨2,1,false,(10333/12500)⟩,
   ⟨2,10,true,(182131/200000)⟩,
   ⟨0,2,false,(2573/4000)⟩,
   ⟨18,3,true,(680327/1000000)⟩,
   ⟨18,11,false,(110589/500000)⟩,
   ⟨19,0,false,(871507/1000000)⟩,
   ⟨19,13,true,(433299/500000)⟩,
   ⟨9,6,false,(190431/250000)⟩,
   ⟨20,7,false,(801889/1000000)⟩,
   ⟨8,8,false,(226781/500000)⟩,
   ⟨31,8,true,(50927/250000)⟩,
   ⟨16,7,true,(659313/1000000)⟩,
   ⟨21,9,true,(518669/1000000)⟩,
   ⟨6,6,false,(735921/1000000)⟩,
   ⟨28,2,true,(261083/500000)⟩,
   ⟨28,4,true,(344483/1000000)⟩,
   ⟨28,5,false,(179973/1000000)⟩,
   ⟨11,3,false,(205029/250000)⟩,
   ⟨11,6,true,(10222/15625)⟩,
   ⟨5,1,true,(746791/1000000)⟩,
   ⟨5,4,false,(410297/1000000)⟩,
   ⟨34,5,true,(65811/500000)⟩,
   ⟨15,9,false,(73201/100000)⟩,
   ⟨22,9,false,(90733/125000)⟩,
   ⟨36,0,true,(746791/1000000)⟩,
   ⟨26,11,true,(112503/1000000)⟩,
   ⟨32,12,true,(106711/1000000)⟩,
   ⟨2,1,false,(103097/125000)⟩,
   ⟨2,10,true,(187131/200000)⟩,
   ⟨0,2,false,(127419/200000)⟩,
   ⟨13,12,true,(22567/200000)⟩,
   ⟨18,3,true,(347469/500000)⟩,
   ⟨18,11,false,(104659/500000)⟩,
   ⟨14,2,false,(79559/125000)⟩,
   ⟨19,0,false,(868511/1000000)⟩,
   ⟨19,12,false,(452831/1000000)⟩,
   ⟨19,13,true,(895027/1000000)⟩,
   ⟨7,11,true,(29473/250000)⟩,
   ⟨20,7,false,(794231/1000000)⟩,
   ⟨8,8,false,(104587/250000)⟩,
   ⟨31,8,true,(20441/100000)⟩,
   ⟨16,7,true,(168621/250000)⟩,
   ⟨21,9,true,(282497/500000)⟩,
   ⟨6,3,true,(177443/250000)⟩,
   ⟨6,6,false,(728633/1000000)⟩,
   ⟨28,2,true,(547461/1000000)⟩,
   ⟨28,4,true,(352917/1000000)⟩,
   ⟨28,5,false,(168143/1000000)⟩,
   ⟨11,3,false,(786503/1000000)⟩,
   ⟨11,6,true,(85241/125000)⟩,
   ⟨11,7,false,(785287/1000000)⟩,
   ⟨5,1,true,(764767/1000000)⟩,
   ⟨5,4,false,(202117/500000)⟩,
   ⟨34,5,true,(67303/500000)⟩,
   ⟨22,9,false,(89691/125000)⟩,
   ⟨36,0,true,(764767/1000000)⟩,
   ⟨37,12,false,(17891/40000)⟩,
   ⟨2,1,false,(164133/200000)⟩,
   ⟨2,10,true,(119307/125000)⟩,
   ⟨0,2,false,(632617/1000000)⟩,
   ⟨13,12,true,(130833/1000000)⟩,
   ⟨18,11,false,(45367/250000)⟩,
   ⟨14,2,false,(626877/1000000)⟩,
   ⟨19,0,false,(858161/1000000)⟩,
   ⟨19,12,false,(391151/1000000)⟩,
   ⟨19,13,true,(461071/500000)⟩,
   ⟨7,11,true,(129773/1000000)⟩,
   ⟨8,8,false,(375207/1000000)⟩,
   ⟨31,8,true,(51719/250000)⟩,
   ⟨16,7,true,(69943/100000)⟩,
   ⟨21,8,true,(108731/500000)⟩,
   ⟨21,9,true,(612581/1000000)⟩,
   ⟨6,3,true,(755273/1000000)⟩,
   ⟨6,6,false,(175943/250000)⟩,
   ⟨28,2,true,(112611/200000)⟩,
   ⟨28,4,true,(363079/1000000)⟩,
   ⟨28,5,false,(32081/200000)⟩]

theorem midRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : midRootpmpmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : boxRootpmpmppmp.Holds x := by
  have hb := midRootpmpmppmp_sound S hp
  have hf := factorsRootpmpmppmp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(207371/250000)),((512301/1000000),(13023/20000)),((329791/500000),(10993/12500)),((305227/1000000),(92787/200000)),((125277/1000000),(58967/200000)),((612623/1000000),(19661/25000)),((80513/125000),(819787/1000000)),((201797/1000000),(133541/250000)),((412379/1000000),(185157/250000)),((886519/1000000),1),((105749/1000000),(122299/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpmppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((359311/500000),(871507/1000000)),((359311/500000),(10333/12500)),((518669/1000000),(2573/4000)),((680327/1000000),(207371/250000)),((336551/1000000),(84873/200000)),((128589/1000000),(41579/200000)),((632571/1000000),(735921/1000000)),((659313/1000000),(801889/1000000)),((50927/250000),(226781/500000)),((518669/1000000),(740107/1000000)),((182131/200000),1),((112117/1000000),(110589/500000)),((10571/100000),(227731/500000)),((433299/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmpmppmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((746791/1000000),(868511/1000000)),((746791/1000000),(103097/125000)),((547461/1000000),(79559/125000)),((177443/250000),(205029/250000)),((344483/1000000),(410297/1000000)),((65811/500000),(179973/1000000)),((10222/15625),(728633/1000000)),((168621/250000),(794231/1000000)),((20441/100000),(104587/250000)),((282497/500000),(90733/125000)),((187131/200000),1),((29473/250000),(104659/500000)),((22567/200000),(452831/1000000)),((895027/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmpmppmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((764767/1000000),(858161/1000000)),((764767/1000000),(164133/200000)),((112611/200000),(626877/1000000)),((755273/1000000),(786503/1000000)),((363079/1000000),(202117/500000)),((67303/500000),(32081/200000)),((85241/125000),(175943/250000)),((69943/100000),(785287/1000000)),((108731/500000),(375207/1000000)),((612581/1000000),(89691/125000)),((119307/125000),1),((129773/1000000),(45367/250000)),((130833/1000000),(391151/1000000)),((461071/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmpmppmp.drop 96).take 31) (by decide +kernel)
  exact b3

theorem terminalRootpmpmppmp_checked : emptyBox polynomialsRootpmpmppmp[11]! boxRootpmpmppmp = true := by decide +kernel

theorem caseRootpmpmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmppmp) : False :=
  by
  apply emptyBox_sound terminalRootpmpmppmp_checked (boxRootpmpmppmp_sound S hp)
  apply factorsRootpmpmppmp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmpmppmp) (n := 11) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
