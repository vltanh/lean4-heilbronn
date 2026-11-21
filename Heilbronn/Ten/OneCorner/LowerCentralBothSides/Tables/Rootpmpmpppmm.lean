module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmpmpppm

/-! Exact signed and affine deductions for rootpmpmpppmm. -/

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

def pathRootpmpmpppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) false,Bracket.fact (0,5,7) true,Bracket.fact (2,4,6) true,Bracket.fact (0,3,5) true,Bracket.fact (0,4,5) false,Bracket.fact (0,4,6) false]

def inputRootpmpmpppmm : Box := [((347/500),(875177/1000000)),((663523/1000000),(53207/62500)),((96409/250000),(7347/10000)),((663523/1000000),(53207/62500)),((103947/500000),(576599/1000000)),((173171/1000000),(503541/1000000)),((223307/500000),(94789/125000)),((553163/1000000),(430813/500000)),((209449/1000000),(24281/40000)),((382183/1000000),(374397/500000)),((105017/125000),1),((109243/1000000),(238233/1000000)),((53131/500000),(227731/500000)),((420719/500000),1)]

theorem inputRootpmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmm) : inputRootpmpmpppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmpmpppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmpmpppmm) (by decide +kernel) hp))) (boxRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp))
  exact b₀

def traceRootpmpmpppmm : List SignStep := [
   .box (0,3,6) true (4961033/1250000000),
   .box (0,3,7) true (25519307/400000000),
   .box (0,5,8) false (-8122281689/1000000000000),
   .box (0,5,9) true (5441387937/100000000000),
   .box (0,6,8) false (-17754825467/62500000000),
   .box (0,6,9) true (415997757/25000000000),
   .box (0,7,8) false (-176472310063/1000000000000),
   .box (1,3,5) false (-3164156491/250000000000),
   .box (1,4,5) false (-189989491057/1000000000000),
   .box (1,5,6) true (9847554941/500000000000),
   .box (1,6,8) false (1173309137/31250000000),
   .box (2,3,5) true (-91789082231/1000000000000),
   .box (2,4,5) true (-21731/250000),
   .box (2,4,7) true (-28249/500000),
   .box (2,5,6) false (61139434157/1000000000000),
   .box (3,5,6) false (8792819053/100000000000),
   .box (3,5,9) false (-1368919433/15625000000),
   .box (4,5,8) true (-6155877923/40000000000),
   .box (4,6,8) true (59995318011/1000000000000),
   .box (4,7,8) true (-21851139311/250000000000),
   .box (5,6,8) false (9543898129/250000000000),
   .box (5,6,9) true (61444276661/1000000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (19920541179/31250000000) .box,
   .capacity ⟨(0,3,4),[5,6],7,Bracket.fact (4,0,7) false⟩ true (186030411093/250000000000) .box,
   .capacity ⟨(1,3,4),[6],7,Bracket.fact (1,3,7) false⟩ true (8883030837/15625000000) .box,
   .capacity ⟨(1,8,9),[7],6,Bracket.fact (8,9,6) false⟩ true (286167296367/500000000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,0,1,5,6⟩ (Bracket.fact (7,5,6) true),
   .capacity ⟨(0,1,6),[7],5,Bracket.fact (6,0,5) true⟩ false (82957152653/125000000000) .box,
   .capacity ⟨(1,4,5),[7],6,Bracket.fact (4,5,6) true⟩ false (669598948849/1000000000000) .box]

def tableRootpmpmpppmm : List SFact := conclusions (initial ++ pathRootpmpmpppmm) traceRootpmpmpppmm

theorem signsRootpmpmpppmm_checked :
    replaySigns inputRootpmpmpppmm (initial ++ pathRootpmpmpppmm) traceRootpmpmpppmm = some tableRootpmpmpppmm := by decide +kernel

theorem signsRootpmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmm) : AllHold (SFact.Holds V) tableRootpmpmpppmm :=
  S.stage_signs hp (inputRootpmpmpppmm_sound S hp) signsRootpmpmpppmm_checked

def seedsRootpmpmpppmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(230242481/500000000)),
   (.cost (0,1,3) false [5,7],(347/500)),
   (.floor (0,1,4) false,(230242481/500000000)),
   (.ancestor ⟨16,true,(73861/200000)⟩ 0,(73861/200000)),
   (.ancestor ⟨17,true,(36661/200000)⟩ 1,(36661/200000)),
   (.floor (0,1,8) false,(36440899/62500000)),
   (.floor (0,2,3) true,(63969588907/250000000000)),
   (.cost (0,2,4) true [5,6],(347/500)),
   (.floor (0,2,6) true,(367036373249/1000000000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [5,6],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.ancestor ⟨36,true,(319789/1000000)⟩ 2,(319789/1000000)),
   (.ancestor ⟨38,true,(6413/31250)⟩ 3,(6413/31250)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,4,8) false [5,6],(347/500)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,3) true,(6741969163/15625000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(320551/1000000)⟩ 4,(320551/1000000)),
   (.ancestor ⟨127,true,(13197/125000)⟩ 5,(13197/125000)),
   (.ancestor ⟨135,true,(36141/125000)⟩ 6,(36141/125000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨138,true,(81503/250000)⟩ 7,(81503/250000)),
   (.ancestor ⟨147,true,(69831/500000)⟩ 8,(69831/500000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,5,6) true [7],(279/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨168,true,(38051/125000)⟩ 9,(38051/125000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.floor (2,3,4) true,(9293/62500)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨256,true,(149617/1000000)⟩ 10,(149617/1000000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.ancestor ⟨356,true,(133789/1000000)⟩ 11,(133789/1000000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cap (0,1,2) false .box,(46565542639/62500000000)),
   (.cap (0,1,3) false .box,(875177/1000000)),
   (.cap (0,1,4) false .box,(46565542639/62500000000)),
   (.cap (0,1,6) false .box,(82957152653/125000000000)),
   (.cap (0,1,8) false .box,(875177/1000000)),
   (.cap (0,2,3) true .box,(390911829/625000000)),
   (.cap (0,2,4) true .box,(53207/62500)),
   (.cap (0,3,4) true .box,(186030411093/250000000000)),
   (.cap (0,4,8) false .box,(927514756911/1000000000000)),
   (.cap (1,2,4) true .box,(53207/62500)),
   (.cap (1,3,4) true .box,(8883030837/15625000000)),
   (.cap (1,4,8) false .box,(50238165699/62500000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 12,(153/500)),
   (.ancestor ⟨245,false,(321703/500000)⟩ 13,(321703/500000)),
   (.ancestor ⟨345,false,(279061/500000)⟩ 14,(279061/500000)),
   (.cap (3,4,8) true .box,(252863814189/1000000000000))]

def ancestorsRootpmpmpppmm : Array Endpoint := #[
   ⟨16,true,(73861/200000)⟩,
   ⟨17,true,(36661/200000)⟩,
   ⟨36,true,(319789/1000000)⟩,
   ⟨38,true,(6413/31250)⟩,
   ⟨126,true,(320551/1000000)⟩,
   ⟨127,true,(13197/125000)⟩,
   ⟨135,true,(36141/125000)⟩,
   ⟨138,true,(81503/250000)⟩,
   ⟨147,true,(69831/500000)⟩,
   ⟨168,true,(38051/125000)⟩,
   ⟨256,true,(149617/1000000)⟩,
   ⟨356,true,(133789/1000000)⟩,
   ⟨234,false,(153/500)⟩,
   ⟨245,false,(321703/500000)⟩,
   ⟨345,false,(279061/500000)⟩]

theorem seedsRootpmpmpppmm_checked :
    (seedsRootpmpmpppmm.all (fun (b,v) => b.check inputRootpmpmpppmm tableRootpmpmpppmm ancestorsRootpmpmpppmm v)) = true := by decide +kernel

private theorem ancestorRootpmpmpppmmValue0 :
    recordAt recordsRootpmpmpppm 69 = (⟨16,true,(73861/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue1 :
    recordAt recordsRootpmpmpppm 54 = (⟨17,true,(36661/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue2 :
    recordAt recordsRootpmpmpppm 125 = (⟨36,true,(319789/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue3 :
    recordAt recordsRootpmpmpppm 144 = (⟨38,true,(6413/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue4 :
    recordAt recordsRootpmpmpppm 85 = (⟨126,true,(320551/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue5 :
    recordAt recordsRootpmpmpppm 77 = (⟨127,true,(13197/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue6 :
    recordAt recordsRootpmpmpppm 126 = (⟨135,true,(36141/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue7 :
    recordAt recordsRootpmpmpppm 147 = (⟨138,true,(81503/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue8 :
    recordAt recordsRootpmpmpppm 56 = (⟨147,true,(69831/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue9 :
    recordAt recordsRootpmpmpppm 148 = (⟨168,true,(38051/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue10 :
    recordAt recordsRootpmpmpppm 119 = (⟨256,true,(149617/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue11 :
    recordAt recordsRootpmpmpppm 121 = (⟨356,true,(133789/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue12 :
    recordAt recordsRootpmpmpppm 49 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue13 :
    recordAt recordsRootpmpmpppm 70 = (⟨245,false,(321703/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmpmpppmmValue14 :
    recordAt recordsRootpmpmpppm 51 = (⟨345,false,(279061/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmm) : RecordsHold A ancestorsRootpmpmpppmm := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · change (⟨16,true,(73861/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue0 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 69)
  · change (⟨17,true,(36661/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue1 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 54)
  · change (⟨36,true,(319789/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue2 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 125)
  · change (⟨38,true,(6413/31250)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue3 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 144)
  · change (⟨126,true,(320551/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue4 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 85)
  · change (⟨127,true,(13197/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue5 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 77)
  · change (⟨135,true,(36141/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue6 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 126)
  · change (⟨138,true,(81503/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue7 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 147)
  · change (⟨147,true,(69831/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue8 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 56)
  · change (⟨168,true,(38051/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue9 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 148)
  · change (⟨256,true,(149617/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue10 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 119)
  · change (⟨356,true,(133789/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue11 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 121)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue12 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 49)
  · change (⟨245,false,(321703/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue13 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 70)
  · change (⟨345,false,(279061/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmpmpppmmValue14 ▸ (S.area_record (recordsRootpmpmpppm_sound S (scope_sound (earlier := pathRootpmpmpppm) (later := pathRootpmpmpppmm) (by decide +kernel) hp)) 51)

def stepsRootpmpmpppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,4) 6)) [57,38,15],⟨26,false,(20791/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [58,44,15],⟨36,false,(279061/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [49,29,32],⟨145,true,(162831/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [38,39,48],⟨245,true,(335617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 6)) [44,46,48],⟨345,true,(319789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [11,3,1,18,68],⟨15,true,(88589/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [6,14,7,11,58],⟨25,true,(23743/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,18,11,15,68],⟨45,true,(131137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,8⟩)) [13,74,11,17,58],⟨58,true,(122901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [36,9,37,7,56],⟨248,true,(125299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [37,10,45,6,63],⟨38,true,(18043/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [76,10,45,7,59],⟨234,true,(163339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [44,74,48,10,65],⟨46,true,(34373/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [38,69,48,21,64],⟨146,true,(29477/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,8⟩)) [76,80,38,30,60],⟨468,true,(97507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,4⟩)) [76,5,30,9,59],⟨128,true,(148351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 5 8)) [22,17,41,2,82,74,57],⟨158,true,(148971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [23,16,33,7,24,79,53],⟨267,true,(146123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 5 7)) [25,16,32,10,27,74,53],⟨357,true,(139087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 7 8)) [27,17,35,10,28,16,53],⟨378,true,(213949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 6 7 8)) [33,17,35,79,34,16,53],⟨678,true,(141787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 8)) [86,7,43,10,37,16,59],⟨237,true,(47799/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [70,26,48,20,38,25,61],⟨256,true,(86391/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [7,33,38,4,79,24,67],⟨147,true,(144451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [7,35,76,4,9,90,59],⟨127,true,(3401/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 4 6 7)) [79,35,50,5,16,34,62],⟨67,true,(59293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 5 6 8)) [31,76,34,70,83,38,60],⟨568,true,(88673/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [10,41,45,73,77,70,59],⟨235,true,(185949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 3 4 8)) [10,42,45,8,77,38,59],⟨236,true,(67667/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 4 8)) [76,32,30,40,82,49,60],⟨578,true,(105709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [63,57,10],⟨23,false,(28957/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [38,57,79],⟨26,false,(31041/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [89,73,18],⟨26,true,(384497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [58,11,74],⟨345,false,(103997/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,8))) [66,10,77],⟨48,true,(22807/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,8))) [66,10,59],⟨38,false,(486379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [85,11,19],⟨37,true,(325087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [19,75,96],⟨78,true,(32161/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [88,91,27],⟨123,true,(440827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [84,91,33],⟨126,true,(69591/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [44,26,80],⟨134,true,(66677/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [85,27,32],⟨135,true,(325087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [86,27,35],⟨138,true,(399949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [35,33,87],⟨168,true,(327787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [38,89,48],⟨245,true,(179391/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [38,84,50],⟨247,true,(332123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [48,81,93],⟨458,true,(367853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [50,81,87],⟨478,true,(166147/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [107],⟨123,false,(133323/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [105],⟨134,false,(559173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [78],⟨124,false,(836661/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,8,true⟩) [51,22,73,72,104,35,43],⟨578,true,(1899/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,2,8,false⟩) [52,108,11,72,9,82,37],⟨258,true,(98881/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,0,8,true⟩) [52,27,103,4,55,102],⟨78,false,(87593/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,5,6,false⟩) [53,90,16,4,18,31,48],⟨567,true,(116217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [54,33,92,4,51,98],⟨27,false,(606331/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,0,3,true⟩) [57,38,79,99,6,58],⟨36,false,(250663/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,4,true⟩) [57,38,79,99,2,21],⟨146,true,(162389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,8,true⟩) [57,38,79,99,5,82,62],⟨168,false,(249263/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,4,false⟩) [57,38,79,99,10,78],⟨346,true,(51097/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,8,true⟩) [57,38,79,99,77,37,45],⟨368,true,(114377/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [98,89,18,73,16,112,50],⟨457,true,(128821/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,6,false⟩) [122,40,19,73,12,95,47],⟨356,true,(67139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [58,71,74,11,6,7],⟨25,true,(131829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,8,false⟩) [58,71,74,11,77,101],⟨58,true,(17761/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [123,129,18,11,10,79],⟨45,true,(19281/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),5,2,4,true⟩) [59,113,131,132,57,76],⟨245,false,(111697/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,7),5,3,6,false⟩) [120,118,131,19,12,47,127],⟨356,true,(135171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,true⟩) [115,88,27,91,51,97],⟨27,false,(59511/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,4,true⟩) [115,88,27,91,21,107],⟨147,true,(151249/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,8,true⟩) [117,38,124,106,109,37,45],⟨368,true,(127119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,4,8,true⟩) [117,38,124,106,30,76],⟨468,true,(101461/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [117,112,136,91,109,37,45],⟨378,true,(214847/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,2,5,true⟩) [62,138,110,124,22,111,119],⟨256,true,(202571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,5,true⟩) [62,114,35,136,22,111,119],⟨257,true,(124857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,6),7,1,4,true⟩) [125,87,35,33,124,30],⟨147,true,(159759/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,8,true⟩) [133,48,140,38,82,62,83],⟨168,false,(121649/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,4,true⟩) [100,48,134,126,10,132],⟨46,true,(154437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [100,48,134,126,103,16,19],⟨67,true,(134509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [33,4,145],⟨16,true,(205407/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 6)) [57,38,144],⟨26,false,(4831/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [141,130,19],⟨27,true,(174843/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [58,11,132],⟨345,false,(248437/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [58,126,144],⟨36,false,(487491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,6) 5)) [134,11,18],⟨36,true,(321171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [139,27,35],⟨138,true,(400847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [128,142,32],⟨145,true,(19079/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [32,33,121],⟨156,true,(302217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [38,140,48],⟨245,true,(388571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [11,146,1,18,150],⟨15,true,(13173/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [6,132,7,11,58],⟨25,true,(2184/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,8⟩)) [7,77,9,10,59],⟨23,true,(35699/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,18,11,144,150],⟨45,true,(80929/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,6,7,8⟩)) [35,146,33,5,143],⟨17,true,(189951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [21,35,82,142,62],⟨127,true,(5489/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [78,9,37,7,97],⟨248,true,(43023/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,7,8⟩)) [88,9,37,148,97],⟨278,true,(23633/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [37,10,45,158,102],⟨234,true,(93653/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [37,10,45,158,63],⟨38,true,(297719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,6⟩)) [164,144,38,10,57],⟨346,true,(54897/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [162,10,45,7,59],⟨234,true,(198351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [63,59,162,10,7],⟨348,false,(23687/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [166,159,48,10,149],⟨46,true,(165661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [38,153,48,21,133],⟨146,true,(179107/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,5,152,9,102],⟨128,true,(18813/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [105,16,27,7,161,10,53],⟨237,true,(243911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [37,2,152,7,171,10,59],⟨123,true,(97373/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 5 8)) [22,101,119,2,171,159,57],⟨158,true,(84491/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 7 8)) [27,101,35,10,152,16,53],⟨378,true,(113881/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 5 7)) [94,16,141,10,172,159,57],⟨357,true,(21059/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 8)) [175,7,163,10,37,16,59],⟨237,true,(268159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 3 6 7 8)) [47,101,175,169,137,16,58],⟨678,true,(78903/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 6)) [7,33,38,160,169,161,147],⟨147,true,(166249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [7,35,162,160,9,179,59],⟨127,true,(121499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 5)) [10,32,159,27,11,179,149],⟨17,true,(191307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [108,38,154,167,26,155,117],⟨356,true,(6039/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 5 6 8)) [154,162,110,155,174,38,117],⟨568,true,(11659/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [10,119,45,157,165,155,59],⟨235,true,(212727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 8)) [7,137,162,151,9,166,59],⟨236,true,(82857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 2 3 6 7)) [185,128,47,155,177,48,149],⟨267,true,(165883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 2 3 8)) [37,169,165,38,9,166,97],⟨468,true,(28763/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,4))) [116,10,52],⟨14,false,(14807/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [38,57,169],⟨26,false,(592651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [140,157,18],⟨26,true,(435347/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,5))) [58,11,159],⟨345,false,(30579/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,8))) [168,10,165],⟨48,true,(754849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,8))) [168,10,59],⟨38,false,(94077/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [182,11,18],⟨36,true,(13479/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [176,11,19],⟨37,true,(44309/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [186,180,33],⟨126,true,(190191/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [166,26,170],⟨134,true,(381901/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [176,27,32],⟨135,true,(44309/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [175,27,35],⟨138,true,(206881/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [128,179,32],⟨145,true,(38807/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [35,33,178],⟨168,true,(171903/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [38,186,50],⟨247,true,(351883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,6,7))) [166,47,50],⟨347,true,(147897/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [48,187,183],⟨458,true,(27577/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [50,187,178],⟨478,true,(182929/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [197],⟨123,false,(618099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [173],⟨134,false,(102627/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [167],⟨124,false,(801649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,2,8,false⟩) [52,198,11,156,9,171,37],⟨258,true,(25777/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,5,6,false⟩) [188,179,16,181,18,154,48],⟨567,true,(119281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,3,4,false⟩) [57,155,159,157,10,167],⟨345,true,(354479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,0,3,true⟩) [57,38,169,190,158,58],⟨36,false,(92491/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,0,8,true⟩) [57,38,169,190,9,59],⟨68,false,(156901/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,4,true⟩) [57,38,169,190,2,21],⟨146,true,(185353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,8,true⟩) [57,38,169,190,5,171,62],⟨168,false,(459279/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,4,false⟩) [57,38,169,190,10,167],⟨346,true,(28603/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,6,false⟩) [135,141,19,157,194,185,47],⟨356,true,(3111/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [58,211,159,11,158,7],⟨25,true,(18607/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,8,false⟩) [58,211,159,11,165,192],⟨58,true,(159099/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,4,false⟩) [58,211,159,11,188,207],⟨145,false,(598399/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,4,8,false⟩) [58,211,159,11,59,45],⟨458,false,(589617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),6,2,8,false⟩) [58,216,169,194,9,37,162],⟨268,true,(8051/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [212,217,18,11,10,169],⟨45,true,(86439/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,7,true⟩) [212,217,18,11,195,145],⟨57,true,(49167/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,3,false⟩) [212,217,18,11,52,26],⟨135,false,(252239/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,2,6,true⟩) [212,217,18,11,189,185],⟨256,false,(320961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,4,7,false⟩) [212,217,18,11,16,203,50],⟨457,true,(66891/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,6,8,false⟩) [212,217,18,11,213,137],⟨568,false,(174809/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),5,2,4,true⟩) [59,204,219,223,57,162],⟨245,false,(257267/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,0,3,true⟩) [213,183,219,18,212,165],⟨35,false,(17799/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [206,177,27,180,0,1],⟨17,true,(205703/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,4,true⟩) [206,177,27,180,21,197],⟨147,true,(17949/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,4,true⟩) [206,177,27,180,207,63],⟨347,false,(381103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,8,true⟩) [208,38,214,196,199,37,45],⟨368,true,(130211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,4,8,true⟩) [208,38,214,196,30,162],⟨468,true,(120301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [208,202,232,180,199,37,45],⟨378,true,(116899/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,2,8,false⟩) [220,227,32,232,171,162,209],⟨278,true,(132837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,2,5,true⟩) [62,235,201,214,22,155,209],⟨256,true,(27719/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,1,2,false⟩) [62,205,35,232,21,171],⟨127,true,(1911/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,2,5,true⟩) [62,205,35,232,22,155,209],⟨257,true,(64727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,6),7,1,5,false⟩) [215,178,35,33,154,174],⟨157,true,(95413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,0,3,true⟩) [229,48,238,38,158,58,230],⟨36,false,(455679/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,2,true⟩) [229,48,238,38,208,22],⟨126,false,(9901/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,4,true⟩) [229,48,238,38,21,200],⟨146,true,(195579/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,8,true⟩) [229,48,238,38,171,62,174],⟨168,false,(448693/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,4,true⟩) [191,48,217,216,10,223],⟨46,true,(172343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [191,48,217,216,195,16,224],⟨67,true,(35987/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,3,4,true⟩) [233,50,47,216,233],⟨346,false,(195103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [33,231,247],⟨16,true,(442651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [155,218,223],⟨24,true,(142061/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 6)) [57,38,246],⟨26,false,(585969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [238,218,18],⟨26,true,(57951/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 5)) [58,11,223],⟨345,false,(119561/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,6) 5)) [217,11,18],⟨36,true,(6831/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [206,239,27],⟨237,false,(80559/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [216,26,244],⟨134,true,(402991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [176,27,241],⟨135,true,(71377/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [236,27,35],⟨138,true,(209899/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [227,232,241],⟨145,true,(81737/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [241,33,210],⟨156,true,(153847/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [38,238,48],⟨245,true,(50969/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [11,249,1,18,242],⟨15,true,(11599/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,8⟩)) [250,165,9,10,59],⟨23,true,(297583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,5,6⟩)) [10,18,11,246,242],⟨45,true,(44203/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,6,7,8⟩)) [35,249,33,5,245],⟨17,true,(53149/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [21,27,239,256,206],⟨147,true,(1151/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [21,35,171,266,62],⟨127,true,(123397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,5,6,8⟩)) [171,260,22,201,243],⟨158,true,(181517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,4,6,7,8⟩)) [30,33,244,35,245],⟨147,true,(184381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,8⟩)) [35,260,268,33,245],⟨157,true,(50699/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [167,9,37,250,97],⟨248,true,(182393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [37,1,258,263,206],⟨38,true,(306531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,5⟩)) [167,264,261,10,57],⟨345,true,(467/1250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,6⟩)) [167,246,38,10,57],⟨346,true,(115969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [271,10,45,250,59],⟨234,true,(207693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [63,59,271,10,250],⟨348,false,(27671/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,5,6⟩)) [274,264,48,10,253],⟨46,true,(177831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [38,259,48,21,229],⟨146,true,(39861/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,8⟩)) [271,278,38,30,208],⟨468,true,(125857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,4⟩)) [184,264,261,11,253],⟨25,true,(157939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,4,5,8⟩)) [48,201,279,260,228],⟨146,true,(101109/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,5,258,9,193],⟨128,true,(99137/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [173,16,27,250,267,10,255],⟨14,true,(244509/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [37,283,258,250,282,10,59],⟨123,true,(129719/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [37,283,258,250,282,10,206],⟨48,true,(778621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 7 8)) [27,285,35,10,258,16,188],⟨378,true,(118859/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 3 7 8)) [286,250,237,10,37,16,59],⟨237,true,(145383/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 2 5 7 8)) [240,285,237,264,209,16,57],⟨578,true,(157253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 8)) [37,262,258,280,282,11,206],⟨58,true,(43001/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 3 8)) [37,249,258,252,282,254,206],⟨68,true,(98207/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 5 8)) [22,290,209,249,282,18,251],⟨158,true,(18729/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [261,26,48,284,38,257,207],⟨256,true,(116311/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 6 7)) [292,27,210,284,240,26,225],⟨267,true,(189433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 5 6 8)) [292,258,222,257,209,26,206],⟨568,true,(123941/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 5 6 7 8)) [210,258,288,26,294,27,225],⟨678,true,(34789/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 4 8)) [250,35,271,265,9,269,59],⟨127,true,(65757/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 4 5)) [10,270,264,27,11,269,253],⟨17,true,(217381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 4 5 6)) [261,33,48,296,38,270,226],⟨147,true,(37127/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [257,38,260,275,26,261,208],⟨356,true,(21053/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 5 6 8)) [260,271,201,261,291,38,208],⟨568,true,(16663/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 3 4 8)) [10,209,45,280,272,261,59],⟨235,true,(227741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 4 8)) [250,234,271,254,9,274,59],⟨236,true,(17851/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 0 2 3 8)) [37,264,272,261,9,273,221],⟨23,true,(149399/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 8)) [37,281,258,38,282,274,206],⟨468,true,(130789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 3 6)) [284,210,302,270,26,240,243],⟨357,true,(11619/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 1 2 4 8)) [271,270,30,240,282,227,208],⟨578,true,(168229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,4))) [207,10,52],⟨14,false,(86789/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [298,16,297],⟨14,true,(31001/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,8))) [291,262,289],⟨18,true,(295637/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [33,297,247],⟨16,true,(454329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,5))) [261,280,264],⟨24,true,(742503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,6))) [38,57,277],⟨26,false,(580481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,6))) [292,280,18],⟨26,true,(483561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [233,10,16],⟨37,true,(405897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,8))) [276,10,59],⟨38,false,(454883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,6))) [299,11,18],⟨36,true,(44303/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,8))) [59,264,289],⟨458,false,(578699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,8))) [289,18,300],⟨68,true,(132903/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [293,296,33],⟨126,true,(413947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [274,26,281],⟨134,true,(411187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [305,27,270],⟨135,true,(190151/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [286,27,35],⟨138,true,(211859/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [227,298,270],⟨145,true,(84163/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [270,33,210],⟨156,true,(313679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,7,8))) [35,33,295],⟨168,true,(71989/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [38,292,48],⟨245,true,(209311/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [38,293,50],⟨247,true,(375433/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [317,48,300],⟨468,false,(219091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,6,8))) [48,304,300],⟨458,true,(490397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,8))) [50,304,295],⟨478,true,(198867/500000)⟩⟩,
   ⟨.support (.pentagon (3,8,2,5,1) false) [322,225],⟨358,true,(214767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [311],⟨13,true,(742503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [308],⟨12,true,(31001/62500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [320],⟨123,false,(588813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [284],⟨134,false,(120281/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [275],⟨124,false,(792307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,2,8,false⟩) [52,321,11,262,9,282,37],⟨258,true,(52093/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,5,6,false⟩) [307,298,16,297,18,324,48],⟨567,true,(61279/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,3,4,false⟩) [57,326,264,280,10,275],⟨345,true,(192201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,0,3,true⟩) [57,38,277,313,303,58],⟨36,false,(27811/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,0,8,true⟩) [57,38,277,313,9,59],⟨68,false,(122603/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,2,true⟩) [57,38,277,313,333,336],⟨126,false,(243031/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,1,8,true⟩) [57,38,277,313,309,282,62],⟨168,false,(221041/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),6,3,4,false⟩) [57,38,277,313,10,275],⟨346,true,(119199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,3,6,false⟩) [312,292,18,280,316,302],⟨356,true,(170631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,0,2,false⟩) [58,339,264,11,303,311],⟨25,true,(32759/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,4),5,1,4,false⟩) [58,339,264,11,307,335],⟨145,false,(278441/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,1,true⟩) [340,345,18,11,332,310],⟨15,true,(250137/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,4,true⟩) [340,345,18,11,10,277],⟨45,true,(45553/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,7,true⟩) [340,345,18,11,314,247],⟨57,true,(114917/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,0,8,false⟩) [340,345,18,11,272,318],⟨58,true,(175171/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,1,3,false⟩) [340,345,18,11,52,26],⟨135,false,(122479/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,3,4,true⟩) [340,345,18,11,58,248],⟨345,false,(7404/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,4,8,false⟩) [340,345,18,11,59,45,328],⟨458,false,(566167/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,6),5,6,8,false⟩) [340,345,18,11,341,234],⟨568,false,(329561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),5,0,4,false⟩) [59,329,351,349,59],⟨45,false,(261947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),5,2,4,true⟩) [59,329,351,349,57,271],⟨245,false,(24373/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),6,0,3,true⟩) [59,304,318,277,58,272],⟨36,false,(437753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,4),6,1,4,true⟩) [59,304,318,277,308,30],⟨146,true,(101501/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,0,3,true⟩) [341,300,351,18,358,272],⟨35,false,(67227/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,0,8,true⟩) [341,300,351,18,341],⟨58,false,(253407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,3,6,false⟩) [341,300,351,18,316,234],⟨356,true,(173897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,6),5,4,7,false⟩) [341,300,351,18,16,50,330],⟨457,true,(13923/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,true⟩) [334,287,27,296,333,332],⟨17,true,(30523/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,1,4,true⟩) [334,287,27,296,21,320],⟨147,true,(100727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,3,true⟩) [334,287,27,296,334],⟨237,false,(364299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,3,4,true⟩) [334,287,27,296,335,63],⟨347,false,(346003/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,8,true⟩) [336,38,359,319,322,37,45],⟨368,true,(131819/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [336,327,365,296,322,37,45],⟨378,true,(24971/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,1,5,false⟩) [342,293,33,296,22,324],⟨157,true,(51333/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),6,1,5,true⟩) [335,344,359,26,352,347],⟨156,false,(390659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,2,5,true⟩) [62,304,325,359,22,326,337],⟨256,true,(241637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,2,3,false⟩) [371,338,33,370,284,301,302],⟨237,true,(297009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,6,8,true⟩) [371,338,33,370,325,300],⟨678,true,(17639/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,6),7,1,5,false⟩) [343,374,35,33,324,291],⟨157,true,(105387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,0,3,true⟩) [357,48,372,38,303,58,360],⟨36,false,(428833/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,0,8,true⟩) [357,48,372,38,9,59,361],⟨68,false,(604207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,1,4,true⟩) [357,48,372,38,21,323],⟨146,true,(212689/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,5),6,4,7,false⟩) [357,48,372,38,327,363],⟨467,true,(98189/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,0,7,true⟩) [353,48,362,344,314,16,350],⟨67,true,(159923/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,5,8,false⟩) [367,379,47,344,331,329,306],⟨568,true,(268029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [22,346,348],⟨12,true,(126733/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [27,314,364],⟨13,true,(743081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [326,346,349],⟨24,true,(764629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,6) 5)) [372,346,18],⟨26,true,(7788/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,6) 5)) [362,11,18],⟨36,true,(359897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,6) 5)) [376,11,18],⟨356,false,(242833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [351,18,381],⟨68,true,(2681/5000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [373,296,27],⟨123,true,(521523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 6)) [38,319,378],⟨124,true,(179909/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 6)) [344,26,378],⟨134,true,(53111/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [305,27,375],⟨135,true,(384291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [369,27,35],⟨138,true,(43571/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [363,365,375],⟨145,true,(446071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 6)) [304,378,325],⟨148,true,(703423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [38,372,48],⟨245,true,(427637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [48,304,381],⟨458,true,(245909/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,5,6,7⟩)) [314,18,11,380,376],⟨57,true,(30677/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,8⟩)) [282,383,393,382,334],⟨18,true,(625341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [390,27,296,391,334],⟨147,true,(208563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,4,7,8⟩)) [390,35,282,400,62],⟨127,true,(67353/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [275,9,37,384,97],⟨248,true,(48793/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,8⟩)) [37,392,301,393,334],⟨358,true,(11461/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,5,6⟩)) [38,394,48,390,357],⟨146,true,(222399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,6,8⟩)) [402,404,38,395,336],⟨468,true,(137351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,6⟩)) [301,18,372,11,387],⟨25,true,(89881/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,3,6,8⟩)) [403,18,11,381,387],⟨58,true,(47609/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,4,6,8⟩)) [397,18,48,407,355],⟨45,true,(192527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,4,5,8⟩)) [48,388,405,18,355],⟨46,true,(190071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [37,399,393,9,315],⟨128,true,(216929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,2,3,6⟩)) [37,388,368,9,315],⟨268,true,(5463/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [389,16,27,384,401,10,366],⟨14,true,(584953/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [37,412,393,384,410,10,59],⟨123,true,(290079/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 8)) [37,412,393,384,410,10,334],⟨48,true,(456941/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [413,398,27,406,401,11,366],⟨15,true,(55139/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 8)) [37,415,393,406,410,11,334],⟨58,true,(210827/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 3 7)) [413,380,27,385,401,386,366],⟨16,true,(257501/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 3 8)) [334,377,37,417,410,386,393],⟨26,false,(52741/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 4 6)) [418,335,38,383,409,413,384],⟨136,false,(48633/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 4 6)) [418,335,384,26,38,383,413],⟨46,false,(195693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 4 6)) [384,26,38,383,409,413,418],⟨134,true,(23747/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 6)) [48,383,18,421,356,419,420],⟨135,true,(56081/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 4 5 6)) [396,26,48,413,38,422,335],⟨256,true,(140763/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 4 5 8)) [354,418,416,38,414,423,411],⟨45,false,(39747/250000)⟩⟩]

def recordsRootpmpmpppmm : Array Endpoint := recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 358

private theorem areaRootpmpmpppmmSlice0 :
    runArea tableRootpmpmpppmm (seedRecords seedsRootpmpmpppmm) ((stepsRootpmpmpppmm.drop 0).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 12) := by decide +kernel

private theorem areaRootpmpmpppmmSlice1 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 12) ((stepsRootpmpmpppmm.drop 12).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 24) := by decide +kernel

private theorem areaRootpmpmpppmmSlice2 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 24) ((stepsRootpmpmpppmm.drop 24).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 36) := by decide +kernel

private theorem areaRootpmpmpppmmSlice3 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 36) ((stepsRootpmpmpppmm.drop 36).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 48) := by decide +kernel

private theorem areaRootpmpmpppmmSlice4 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 48) ((stepsRootpmpmpppmm.drop 48).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 60) := by decide +kernel

private theorem areaRootpmpmpppmmSlice5 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 60) ((stepsRootpmpmpppmm.drop 60).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 72) := by decide +kernel

private theorem areaRootpmpmpppmmSlice6 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 72) ((stepsRootpmpmpppmm.drop 72).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 84) := by decide +kernel

private theorem areaRootpmpmpppmmSlice7 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 84) ((stepsRootpmpmpppmm.drop 84).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 96) := by decide +kernel

private theorem areaRootpmpmpppmmSlice8 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 96) ((stepsRootpmpmpppmm.drop 96).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 108) := by decide +kernel

private theorem areaRootpmpmpppmmSlice9 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 108) ((stepsRootpmpmpppmm.drop 108).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 120) := by decide +kernel

private theorem areaRootpmpmpppmmSlice10 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 120) ((stepsRootpmpmpppmm.drop 120).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 132) := by decide +kernel

private theorem areaRootpmpmpppmmSlice11 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 132) ((stepsRootpmpmpppmm.drop 132).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 144) := by decide +kernel

private theorem areaRootpmpmpppmmSlice12 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 144) ((stepsRootpmpmpppmm.drop 144).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 156) := by decide +kernel

private theorem areaRootpmpmpppmmSlice13 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 156) ((stepsRootpmpmpppmm.drop 156).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 168) := by decide +kernel

private theorem areaRootpmpmpppmmSlice14 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 168) ((stepsRootpmpmpppmm.drop 168).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 180) := by decide +kernel

private theorem areaRootpmpmpppmmSlice15 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 180) ((stepsRootpmpmpppmm.drop 180).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 192) := by decide +kernel

private theorem areaRootpmpmpppmmSlice16 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 192) ((stepsRootpmpmpppmm.drop 192).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 204) := by decide +kernel

private theorem areaRootpmpmpppmmSlice17 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 204) ((stepsRootpmpmpppmm.drop 204).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 216) := by decide +kernel

private theorem areaRootpmpmpppmmSlice18 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 216) ((stepsRootpmpmpppmm.drop 216).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 228) := by decide +kernel

private theorem areaRootpmpmpppmmSlice19 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 228) ((stepsRootpmpmpppmm.drop 228).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 240) := by decide +kernel

private theorem areaRootpmpmpppmmSlice20 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 240) ((stepsRootpmpmpppmm.drop 240).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 252) := by decide +kernel

private theorem areaRootpmpmpppmmSlice21 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 252) ((stepsRootpmpmpppmm.drop 252).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 264) := by decide +kernel

private theorem areaRootpmpmpppmmSlice22 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 264) ((stepsRootpmpmpppmm.drop 264).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 276) := by decide +kernel

private theorem areaRootpmpmpppmmSlice23 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 276) ((stepsRootpmpmpppmm.drop 276).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 288) := by decide +kernel

private theorem areaRootpmpmpppmmSlice24 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 288) ((stepsRootpmpmpppmm.drop 288).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 300) := by decide +kernel

private theorem areaRootpmpmpppmmSlice25 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 300) ((stepsRootpmpmpppmm.drop 300).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 312) := by decide +kernel

private theorem areaRootpmpmpppmmSlice26 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 312) ((stepsRootpmpmpppmm.drop 312).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 324) := by decide +kernel

private theorem areaRootpmpmpppmmSlice27 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 324) ((stepsRootpmpmpppmm.drop 324).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 336) := by decide +kernel

private theorem areaRootpmpmpppmmSlice28 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 336) ((stepsRootpmpmpppmm.drop 336).take 12) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 348) := by decide +kernel

private theorem areaRootpmpmpppmmSlice29 :
    runArea tableRootpmpmpppmm (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 348) ((stepsRootpmpmpppmm.drop 348).take 10) =
      some (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 358) := by decide +kernel

theorem recordsRootpmpmpppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpmpppmm) : RecordsHold A recordsRootpmpmpppmm := by
  have hsigns := signsRootpmpmpppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpmpppmm_sound S hp) (ancestorsRootpmpmpppmm_sound S hp) seedsRootpmpmpppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 12) :=
    S.run_area hsigns hbase areaRootpmpmpppmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 24) :=
    S.run_area hsigns h0 areaRootpmpmpppmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 36) :=
    S.run_area hsigns h1 areaRootpmpmpppmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 48) :=
    S.run_area hsigns h2 areaRootpmpmpppmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 60) :=
    S.run_area hsigns h3 areaRootpmpmpppmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 72) :=
    S.run_area hsigns h4 areaRootpmpmpppmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 84) :=
    S.run_area hsigns h5 areaRootpmpmpppmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 96) :=
    S.run_area hsigns h6 areaRootpmpmpppmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 108) :=
    S.run_area hsigns h7 areaRootpmpmpppmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 120) :=
    S.run_area hsigns h8 areaRootpmpmpppmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 132) :=
    S.run_area hsigns h9 areaRootpmpmpppmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 144) :=
    S.run_area hsigns h10 areaRootpmpmpppmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 156) :=
    S.run_area hsigns h11 areaRootpmpmpppmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 168) :=
    S.run_area hsigns h12 areaRootpmpmpppmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 180) :=
    S.run_area hsigns h13 areaRootpmpmpppmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 192) :=
    S.run_area hsigns h14 areaRootpmpmpppmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 204) :=
    S.run_area hsigns h15 areaRootpmpmpppmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 216) :=
    S.run_area hsigns h16 areaRootpmpmpppmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 228) :=
    S.run_area hsigns h17 areaRootpmpmpppmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 240) :=
    S.run_area hsigns h18 areaRootpmpmpppmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 252) :=
    S.run_area hsigns h19 areaRootpmpmpppmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 264) :=
    S.run_area hsigns h20 areaRootpmpmpppmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 276) :=
    S.run_area hsigns h21 areaRootpmpmpppmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 288) :=
    S.run_area hsigns h22 areaRootpmpmpppmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 300) :=
    S.run_area hsigns h23 areaRootpmpmpppmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 312) :=
    S.run_area hsigns h24 areaRootpmpmpppmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 324) :=
    S.run_area hsigns h25 areaRootpmpmpppmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 336) :=
    S.run_area hsigns h26 areaRootpmpmpppmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 348) :=
    S.run_area hsigns h27 areaRootpmpmpppmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmpmpppmm stepsRootpmpmpppmm 358) :=
    S.run_area hsigns h28 areaRootpmpmpppmmSlice29
  exact h29

def endRootpmpmpppmm : ScalarEnd := .interval 408 424

theorem terminalRootpmpmpppmm_checked : endRootpmpmpppmm.check tableRootpmpmpppmm recordsRootpmpmpppmm = true := by decide +kernel

theorem caseRootpmpmpppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpmpppmm) : False :=
  S.scalar_end (signsRootpmpmpppmm_sound S hp) (recordsRootpmpmpppmm_sound S hp) terminalRootpmpmpppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
