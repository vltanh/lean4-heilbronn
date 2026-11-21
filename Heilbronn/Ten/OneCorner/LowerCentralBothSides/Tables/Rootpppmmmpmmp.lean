module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm

/-! Exact signed and affine deductions for rootpppmmmpmmp. -/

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

def pathRootpppmmmpmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) true]

def inputRootpppmmmpmmp : Box := [((528203/1000000),(10997/12500)),((96383/200000),(879439/1000000)),((494297/1000000),(879759/1000000)),((96383/200000),(10993/12500)),((176037/1000000),(586273/1000000)),((105749/1000000),(237393/500000)),((127819/250000),(171459/200000)),((10551/40000),(696761/1000000)),((14923/50000),(626419/1000000)),((170411/500000),(176893/250000)),((356243/500000),1),((105749/1000000),(58449/125000)),((10571/100000),(281963/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmp) : inputRootpppmmmpmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmmp) (by decide +kernel) hp))) (boxRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmmp : List SignStep := [
   .box (0,5,9) true (-661872951/50000000000),
   .box (0,6,9) true (-230799238181/1000000000000),
   .box (0,7,8) false (12519402389/250000000000),
   .box (0,7,9) true (-12476534551/250000000000),
   .box (1,3,5) false (-16769413831/500000000000),
   .box (1,4,5) false (-27199045511/250000000000),
   .box (2,3,5) true (37022919057/1000000000000),
   .box (3,5,9) false (-77623250993/500000000000),
   .box (3,7,9) false (63197738713/1000000000000),
   .box (4,5,8) true (-3392837341/500000000000),
   .box (4,7,8) true (15449357529/250000000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (155566603027/250000000000) .box,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (84508114383/125000000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,0,1,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,1,3) false),
   .capacity ⟨(0,3,7),[5],6,Bracket.fact (0,3,6) false⟩ true (28002205869/50000000000) .box]

def tableRootpppmmmpmmp : List SFact := conclusions (initial ++ pathRootpppmmmpmmp) traceRootpppmmmpmmp

theorem signsRootpppmmmpmmp_checked :
    replaySigns inputRootpppmmmpmmp (initial ++ pathRootpppmmmpmmp) traceRootpppmmmpmmp = some tableRootpppmmmpmmp := by decide +kernel

theorem signsRootpppmmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmp) : AllHold (SFact.Holds V) tableRootpppmmmpmmp :=
  S.stage_signs hp (inputRootpppmmmpmmp_sound S hp) signsRootpppmmmpmmp_checked

def seedsRootpppmmmpmmp : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.ancestor ⟨17,true,(23443/125000)⟩ 0,(23443/125000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨26,true,(150637/1000000)⟩ 1,(150637/1000000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.floor (0,2,9) true,(40272383571/100000000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [5],(279/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [5],(279/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(306581/1000000)⟩ 2,(306581/1000000)),
   (.ancestor ⟨129,true,(57447/500000)⟩ 3,(57447/500000)),
   (.ancestor ⟨135,true,(100887/250000)⟩ 4,(100887/250000)),
   (.ancestor ⟨136,true,(163617/1000000)⟩ 5,(163617/1000000)),
   (.ancestor ⟨137,true,(78587/500000)⟩ 6,(78587/500000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(39371/125000)⟩ 8,(39371/125000)),
   (.ancestor ⟨157,true,(16121/125000)⟩ 9,(16121/125000)),
   (.ancestor ⟨159,true,(3851/40000)⟩ 10,(3851/40000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(157579/500000)⟩ 11,(157579/500000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(147193/500000)⟩ 12,(147193/500000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.ancestor ⟨269,true,(145743/500000)⟩ 13,(145743/500000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨357,true,(58703/500000)⟩ 14,(58703/500000)),
   (.ancestor ⟨367,true,(25789/250000)⟩ 15,(25789/250000)),
   (.ancestor ⟨379,true,(54463/250000)⟩ 16,(54463/250000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨459,true,(353573/1000000)⟩ 17,(353573/1000000)),
   (.ancestor ⟨469,true,(22471/125000)⟩ 18,(22471/125000)),
   (.ancestor ⟨579,true,(5073/50000)⟩ 19,(5073/50000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,3,9) true .box,(94774786413/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.ancestor ⟨69,false,(414701/500000)⟩ 20,(414701/500000)),
   (.cap (1,2,3) true .box,(175951903617/200000000000)),
   (.ancestor ⟨126,false,(120719/200000)⟩ 21,(120719/200000)),
   (.ancestor ⟨134,false,(153/500)⟩ 22,(153/500)),
   (.cap (2,3,9) true .box,(169810946919/200000000000)),
   (.ancestor ⟨269,false,(72857/125000)⟩ 23,(72857/125000))]

def ancestorsRootpppmmmpmmp : Array Endpoint := #[
   ⟨17,true,(23443/125000)⟩,
   ⟨26,true,(150637/1000000)⟩,
   ⟨126,true,(306581/1000000)⟩,
   ⟨129,true,(57447/500000)⟩,
   ⟨135,true,(100887/250000)⟩,
   ⟨136,true,(163617/1000000)⟩,
   ⟨137,true,(78587/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(39371/125000)⟩,
   ⟨157,true,(16121/125000)⟩,
   ⟨159,true,(3851/40000)⟩,
   ⟨235,true,(157579/500000)⟩,
   ⟨237,true,(147193/500000)⟩,
   ⟨269,true,(145743/500000)⟩,
   ⟨357,true,(58703/500000)⟩,
   ⟨367,true,(25789/250000)⟩,
   ⟨379,true,(54463/250000)⟩,
   ⟨459,true,(353573/1000000)⟩,
   ⟨469,true,(22471/125000)⟩,
   ⟨579,true,(5073/50000)⟩,
   ⟨69,false,(414701/500000)⟩,
   ⟨126,false,(120719/200000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨269,false,(72857/125000)⟩]

theorem seedsRootpppmmmpmmp_checked :
    (seedsRootpppmmmpmmp.all (fun (b,v) => b.check inputRootpppmmmpmmp tableRootpppmmmpmmp ancestorsRootpppmmmpmmp v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue0 :
    recordAt recordsRootpppmmmpmm 336 = (⟨17,true,(23443/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue1 :
    recordAt recordsRootpppmmmpmm 351 = (⟨26,true,(150637/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue2 :
    recordAt recordsRootpppmmmpmm 315 = (⟨126,true,(306581/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue3 :
    recordAt recordsRootpppmmmpmm 69 = (⟨129,true,(57447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue4 :
    recordAt recordsRootpppmmmpmm 348 = (⟨135,true,(100887/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue5 :
    recordAt recordsRootpppmmmpmm 357 = (⟨136,true,(163617/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue6 :
    recordAt recordsRootpppmmmpmm 344 = (⟨137,true,(78587/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue7 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue8 :
    recordAt recordsRootpppmmmpmm 272 = (⟨156,true,(39371/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue9 :
    recordAt recordsRootpppmmmpmm 269 = (⟨157,true,(16121/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue10 :
    recordAt recordsRootpppmmmpmm 252 = (⟨159,true,(3851/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue11 :
    recordAt recordsRootpppmmmpmm 230 = (⟨235,true,(157579/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue12 :
    recordAt recordsRootpppmmmpmm 340 = (⟨237,true,(147193/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue13 :
    recordAt recordsRootpppmmmpmm 320 = (⟨269,true,(145743/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue14 :
    recordAt recordsRootpppmmmpmm 72 = (⟨357,true,(58703/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue15 :
    recordAt recordsRootpppmmmpmm 338 = (⟨367,true,(25789/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue16 :
    recordAt recordsRootpppmmmpmm 326 = (⟨379,true,(54463/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue17 :
    recordAt recordsRootpppmmmpmm 410 = (⟨459,true,(353573/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue18 :
    recordAt recordsRootpppmmmpmm 403 = (⟨469,true,(22471/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue19 :
    recordAt recordsRootpppmmmpmm 292 = (⟨579,true,(5073/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue20 :
    recordAt recordsRootpppmmmpmm 323 = (⟨69,false,(414701/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue21 :
    recordAt recordsRootpppmmmpmm 356 = (⟨126,false,(120719/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue22 :
    recordAt recordsRootpppmmmpmm 56 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmpValue23 :
    recordAt recordsRootpppmmmpmm 359 = (⟨269,false,(72857/125000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmp) : RecordsHold A ancestorsRootpppmmmpmmp := by
  intro i hi
  have h : i < 24 := hi
  interval_cases i
  · change (⟨17,true,(23443/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue0 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 336)
  · change (⟨26,true,(150637/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue1 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 351)
  · change (⟨126,true,(306581/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue2 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 315)
  · change (⟨129,true,(57447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue3 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 69)
  · change (⟨135,true,(100887/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue4 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 348)
  · change (⟨136,true,(163617/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue5 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 357)
  · change (⟨137,true,(78587/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue6 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 344)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(39371/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue8 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 272)
  · change (⟨157,true,(16121/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue9 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 269)
  · change (⟨159,true,(3851/40000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue10 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 252)
  · change (⟨235,true,(157579/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue11 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 230)
  · change (⟨237,true,(147193/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue12 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 340)
  · change (⟨269,true,(145743/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue13 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 320)
  · change (⟨357,true,(58703/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue14 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 72)
  · change (⟨367,true,(25789/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue15 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 338)
  · change (⟨379,true,(54463/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue16 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 326)
  · change (⟨459,true,(353573/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue17 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 410)
  · change (⟨469,true,(22471/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue18 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 403)
  · change (⟨579,true,(5073/50000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue19 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 292)
  · change (⟨69,false,(414701/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue20 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 323)
  · change (⟨126,false,(120719/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue21 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 356)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue22 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 56)
  · change (⟨269,false,(72857/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmpValue23 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmp) (by decide +kernel) hp)) 359)

def stepsRootpppmmmpmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [46,9,2],⟨137,false,(12913/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [46,20,2],⟨37,false,(267521/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [47,23,10],⟨15,false,(173123/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,4,8],⟨23,true,(336637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [38,7,11],⟨37,true,(151703/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,7) 5)) [58,7,11],⟨357,false,(174521/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [55,30,34],⟨369,false,(464569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [55,35,40],⟨237,false,(538203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,6,9⟩)) [21,1,19,3,46],⟨169,true,(112117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [31,17,35,14,55],⟨127,true,(28963/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,6⟩)) [30,0,14,8,48],⟨136,true,(166841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [55,54,28,21,14],⟨349,false,(176743/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,3,7⟩)) [18,11,24,7,59],⟨357,true,(143031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [24,10,23,11,59],⟨567,true,(119239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,3,7⟩)) [29,11,33,7,62],⟨25,true,(108751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,7,9⟩)) [26,13,65,12,47],⟨679,true,(127049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,3,9⟩)) [30,13,34,8,63],⟨26,true,(1233/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [32,3,21,6,49],⟨129,true,(119177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 5 7)) [15,61,24,60,66,7,46],⟨257,true,(93669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [16,61,26,60,66,8,46],⟨267,true,(38391/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [35,0,27,60,74,61,49],⟨127,true,(69643/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 7)) [14,11,20,71,77,7,64],⟨15,true,(43937/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 7 9)) [40,71,35,7,32,11,64],⟨59,true,(180011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 5 9)) [15,13,25,73,74,10,47],⟨259,true,(125453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 9)) [35,1,27,73,74,12,51],⟨127,true,(140027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 9)) [5,65,35,1,6,26,53],⟨79,true,(220803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 5 6)) [29,26,37,81,30,24,57],⟨256,true,(131471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [1,35,26,6,12,74,56],⟨17,true,(232039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [67,35,39,74,26,32,56],⟨137,true,(158447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [26,84,47],⟨67,false,(17167/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [30,73,8],⟨23,true,(4791/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [75,71,11],⟨27,true,(14771/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [80,71,79],⟨29,true,(82843/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [69,7,11],⟨37,true,(329031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [40,90,82],⟨39,true,(383843/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [11,10,70],⟨67,true,(305239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [76,81,26],⟨126,true,(386591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [24,26,70],⟨156,true,(341207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [30,83,37],⟨235,true,(317471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,76,72],⟨269,true,(373613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,7,9))) [40,69,44],⟨359,true,(462343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [87],⟨12,true,(4791/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [45,15,71,78,82,27,35],⟨579,true,(54181/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,3,false⟩) [46,85,90,84,46],⟨137,false,(31869/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,1,false⟩) [47,94,10,78,47],⟨15,false,(320007/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,1,false⟩) [47,26,92,84,47],⟨17,false,(14239/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,3,true⟩) [47,26,92,84,46,8],⟨37,false,(118001/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,6,false⟩) [47,26,92,84,73,93],⟨267,true,(180783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,6,9,false⟩) [47,26,92,84,13,65],⟨679,true,(2619/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [48,30,8,73,84,81,100],⟨167,false,(197353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [48,30,8,73,91,32],⟨369,true,(87849/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,2,false⟩) [103,69,11,7,87,88],⟨25,true,(5349/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,0,9,true⟩) [103,69,11,7,91,82],⟨59,true,(48691/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,6,false⟩) [103,69,11,7,47,67,106],⟨156,false,(463017/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,9,true⟩) [103,69,11,7,3,21,27],⟨159,true,(98359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,2,3,true⟩) [103,69,11,7,48,64],⟨235,false,(574853/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,9),5,4,9,true⟩) [49,97,109,7,50,68],⟨459,false,(122289/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,1,true⟩) [86,70,11,10,1,84],⟨15,true,(200667/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,7),5,0,9,true⟩) [86,70,11,10,13,82],⟨59,true,(198233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [52,30,67,93,15,95],⟨256,true,(18667/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [53,104,26,81,21,32,107],⟨379,true,(44297/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,4,9,false⟩) [110,70,26,24,22,42,43],⟨479,true,(84753/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,2,9,false⟩) [112,37,116,30,55,80],⟨269,false,(277019/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,3,9,false⟩) [112,37,116,30,32,97],⟨369,true,(187073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,0,2,false⟩) [55,120,96,30,87,89],⟨26,true,(107013/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [55,120,96,30,52,21],⟨136,false,(383107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,0,1,true⟩) [119,105,35,104,98,1,3],⟨17,true,(65623/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [119,105,35,104,15,94,111],⟨157,true,(34103/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [113,99,118,41,36,37,120],⟨367,true,(26827/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [15,108,114],⟨12,true,(6678/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [85,90,123],⟨13,true,(74997/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [47,26,123],⟨67,false,(199361/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,121,8],⟨23,true,(200013/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,9) 5)) [80,108,115],⟨29,true,(457411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,6) 7)) [104,81,26],⟨126,true,(41381/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [69,85,124],⟨135,true,(43789/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [124,26,70],⟨156,true,(348651/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [30,104,125],⟨237,true,(381091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [134,35,117],⟨239,true,(86947/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [7,1,8,114,46],⟨56,true,(3783/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,7⟩)) [123,136,1,11,128],⟨15,true,(112067/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,9⟩)) [81,3,27,126,102],⟨129,true,(1853/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [30,132,37,14,112],⟨136,true,(183117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [124,136,133,11,101],⟨567,true,(141639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,2,3⟩)) [30,1,131,8,122],⟨26,true,(268923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,3,5⟩)) [85,11,124,90,102],⟨357,true,(167481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [35,127,27,129,138,90,49],⟨127,true,(16431/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [1,35,26,130,92,138,119],⟨17,true,(4296/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [139,35,125,138,26,135,119],⟨137,true,(176207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,5,7))) [142,7,11],⟨37,true,(353481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [11,136,140],⟨67,true,(164607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [142,145,124],⟨135,true,(4801/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [124,26,140],⟨156,true,(371051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,6,false⟩) [46,148,7,137,1,8],⟨56,true,(3033/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),7,1,3,false⟩) [46,145,146,144,46],⟨137,false,(50267/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,0,1,false⟩) [47,149,150,137,47],⟨15,false,(286107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,3,true⟩) [47,26,147,144,46,8],⟨37,false,(208333/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [48,30,8,141,144,143,151],⟨167,false,(69057/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,7),5,1,6,false⟩) [153,142,11,7,47,139,154],⟨156,false,(6367/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,0,5,true⟩) [155,140,26,124,152,150],⟨57,false,(92541/1000000)⟩⟩]

def recordsRootpppmmmpmmp : Array Endpoint := recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 100

theorem recordsRootpppmmmpmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmp) : RecordsHold A recordsRootpppmmmpmmp := by
  have hsigns := signsRootpppmmmpmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmmp_sound S hp) (ancestorsRootpppmmmpmmp_sound S hp) seedsRootpppmmmpmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmmpmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmmpmmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmmpmmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmmpmmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpmmp stepsRootpppmmmpmmp 100) :=
    S.run_area hsigns h3 (ss := (stepsRootpppmmmpmmp.drop 96).take 4) (by decide +kernel)
  exact h4

def endRootpppmmmpmmp : ScalarEnd := .interval 11 156

theorem terminalRootpppmmmpmmp_checked : endRootpppmmmpmmp.check tableRootpppmmmpmmp recordsRootpppmmmpmmp = true := by decide +kernel

theorem caseRootpppmmmpmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmp) : False :=
  S.scalar_end (signsRootpppmmmpmmp_sound S hp) (recordsRootpppmmmpmmp_sound S hp) terminalRootpppmmmpmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
