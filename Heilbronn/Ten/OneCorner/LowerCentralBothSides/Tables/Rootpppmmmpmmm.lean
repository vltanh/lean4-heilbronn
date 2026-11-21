module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmm

/-! Exact signed and affine deductions for rootpppmmmpmmm. -/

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

def pathRootpppmmmpmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) false,Bracket.fact (0,3,5) false]

def inputRootpppmmmpmmm : Box := [((528203/1000000),(10997/12500)),((96383/200000),(879439/1000000)),((494297/1000000),(879759/1000000)),((96383/200000),(10993/12500)),((176037/1000000),(586273/1000000)),((105749/1000000),(237393/500000)),((127819/250000),(171459/200000)),((10551/40000),(696761/1000000)),((14923/50000),(626419/1000000)),((170411/500000),(176893/250000)),((356243/500000),1),((105749/1000000),(58449/125000)),((10571/100000),(281963/1000000)),((417837/500000),1)]

theorem inputRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : inputRootpppmmmpmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))) (boxRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmmm : List SignStep := [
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
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true),
   .plucker ⟨4,1,2,5,7⟩ (Bracket.fact (4,2,7) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,1,2,3,6⟩ (Bracket.fact (7,1,3) false),
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (773694375201/1000000000000) .box]

def tableRootpppmmmpmmm : List SFact := conclusions (initial ++ pathRootpppmmmpmmm) traceRootpppmmmpmmm

theorem signsRootpppmmmpmmm_checked :
    replaySigns inputRootpppmmmpmmm (initial ++ pathRootpppmmmpmmm) traceRootpppmmmpmmm = some tableRootpppmmmpmmm := by decide +kernel

theorem signsRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : AllHold (SFact.Holds V) tableRootpppmmmpmmm :=
  S.stage_signs hp (inputRootpppmmmpmmm_sound S hp) signsRootpppmmmpmmm_checked

def seedsRootpppmmmpmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨17,true,(23443/125000)⟩ 0,(23443/125000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.floor (0,2,9) true,(40272383571/100000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.floor (0,3,9) true,(587614513083/1000000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(96383/200000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(306581/1000000)⟩ 1,(306581/1000000)),
   (.ancestor ⟨129,true,(57447/500000)⟩ 2,(57447/500000)),
   (.floor (1,3,4) true,(24048096383/200000000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨146,true,(48537/250000)⟩ 4,(48537/250000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(39371/125000)⟩ 5,(39371/125000)),
   (.ancestor ⟨157,true,(16121/125000)⟩ 6,(16121/125000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(157579/500000)⟩ 7,(157579/500000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(147193/500000)⟩ 8,(147193/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨249,true,(51809/125000)⟩ 9,(51809/125000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 10,(123477/1000000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(145743/500000)⟩ 11,(145743/500000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.ancestor ⟨347,true,(28199/250000)⟩ 12,(28199/250000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨367,true,(25789/250000)⟩ 13,(25789/250000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨379,true,(54463/250000)⟩ 14,(54463/250000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.ancestor ⟨459,true,(353573/1000000)⟩ 15,(353573/1000000)),
   (.ancestor ⟨467,true,(53719/500000)⟩ 16,(53719/500000)),
   (.ancestor ⟨469,true,(22471/125000)⟩ 17,(22471/125000)),
   (.ancestor ⟨479,true,(159113/1000000)⟩ 18,(159113/1000000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(94774786413/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(175951903617/200000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 19,(153/500)),
   (.cap (1,4,5) false .box,(4694935621/6250000000)),
   (.cap (2,3,4) true .box,(103617/200000)),
   (.cap (2,3,8) false .box,(8020059417/20000000000)),
   (.cap (2,3,9) true .box,(169810946919/200000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨269,false,(72857/125000)⟩ 20,(72857/125000)),
   (.cap (2,8,9) true .box,(17349886209/25000000000)),
   (.cap (3,5,9) false .box,(791263537983/1000000000000)),
   (.cap (4,5,9) false .box,(69190882623/100000000000))]

def ancestorsRootpppmmmpmmm : Array Endpoint := #[
   ⟨17,true,(23443/125000)⟩,
   ⟨126,true,(306581/1000000)⟩,
   ⟨129,true,(57447/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨146,true,(48537/250000)⟩,
   ⟨156,true,(39371/125000)⟩,
   ⟨157,true,(16121/125000)⟩,
   ⟨235,true,(157579/500000)⟩,
   ⟨237,true,(147193/500000)⟩,
   ⟨249,true,(51809/125000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨269,true,(145743/500000)⟩,
   ⟨347,true,(28199/250000)⟩,
   ⟨367,true,(25789/250000)⟩,
   ⟨379,true,(54463/250000)⟩,
   ⟨459,true,(353573/1000000)⟩,
   ⟨467,true,(53719/500000)⟩,
   ⟨469,true,(22471/125000)⟩,
   ⟨479,true,(159113/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨269,false,(72857/125000)⟩]

theorem seedsRootpppmmmpmmm_checked :
    (seedsRootpppmmmpmmm.all (fun (b,v) => b.check inputRootpppmmmpmmm tableRootpppmmmpmmm ancestorsRootpppmmmpmmm v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue0 :
    recordAt recordsRootpppmmmpmm 336 = (⟨17,true,(23443/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue1 :
    recordAt recordsRootpppmmmpmm 315 = (⟨126,true,(306581/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue2 :
    recordAt recordsRootpppmmmpmm 69 = (⟨129,true,(57447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue4 :
    recordAt recordsRootpppmmmpmm 408 = (⟨146,true,(48537/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue5 :
    recordAt recordsRootpppmmmpmm 272 = (⟨156,true,(39371/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue6 :
    recordAt recordsRootpppmmmpmm 269 = (⟨157,true,(16121/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue7 :
    recordAt recordsRootpppmmmpmm 230 = (⟨235,true,(157579/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue8 :
    recordAt recordsRootpppmmmpmm 340 = (⟨237,true,(147193/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue9 :
    recordAt recordsRootpppmmmpmm 409 = (⟨249,true,(51809/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue10 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue11 :
    recordAt recordsRootpppmmmpmm 320 = (⟨269,true,(145743/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue12 :
    recordAt recordsRootpppmmmpmm 35 = (⟨347,true,(28199/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue13 :
    recordAt recordsRootpppmmmpmm 338 = (⟨367,true,(25789/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue14 :
    recordAt recordsRootpppmmmpmm 326 = (⟨379,true,(54463/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue15 :
    recordAt recordsRootpppmmmpmm 410 = (⟨459,true,(353573/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue16 :
    recordAt recordsRootpppmmmpmm 399 = (⟨467,true,(53719/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue17 :
    recordAt recordsRootpppmmmpmm 403 = (⟨469,true,(22471/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue18 :
    recordAt recordsRootpppmmmpmm 407 = (⟨479,true,(159113/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue19 :
    recordAt recordsRootpppmmmpmm 56 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmmmValue20 :
    recordAt recordsRootpppmmmpmm 359 = (⟨269,false,(72857/125000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : RecordsHold A ancestorsRootpppmmmpmmm := by
  intro i hi
  have h : i < 21 := hi
  interval_cases i
  · change (⟨17,true,(23443/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue0 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 336)
  · change (⟨126,true,(306581/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue1 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 315)
  · change (⟨129,true,(57447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue2 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 69)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 137)
  · change (⟨146,true,(48537/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue4 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 408)
  · change (⟨156,true,(39371/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue5 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 272)
  · change (⟨157,true,(16121/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue6 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 269)
  · change (⟨235,true,(157579/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue7 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 230)
  · change (⟨237,true,(147193/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue8 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 340)
  · change (⟨249,true,(51809/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue9 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 409)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 132)
  · change (⟨269,true,(145743/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue11 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 320)
  · change (⟨347,true,(28199/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue12 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 35)
  · change (⟨367,true,(25789/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue13 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 338)
  · change (⟨379,true,(54463/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue14 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 326)
  · change (⟨459,true,(353573/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue15 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 410)
  · change (⟨467,true,(53719/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue16 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 399)
  · change (⟨469,true,(22471/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue17 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 403)
  · change (⟨479,true,(159113/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue18 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 407)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue19 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 56)
  · change (⟨269,false,(72857/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmmmValue20 ▸ (S.area_record (recordsRootpppmmmpmm_sound S (scope_sound (earlier := pathRootpppmmmpmm) (later := pathRootpppmmmpmmm) (by decide +kernel) hp)) 359)

def stepsRootpppmmmpmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [57,5,8],⟨235,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [57,29,9],⟨26,false,(117539/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,1,8,0,57],⟨15,true,(97027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [29,6,37,4,68],⟨26,true,(141183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,7,9⟩)) [30,18,38,14,68],⟨127,true,(28963/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [29,8,42,4,74],⟨36,true,(124539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [32,79,29,11,57],⟨369,true,(182343/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [32,3,20,6,61],⟨129,true,(119177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [17,10,25,4,78,79,55],⟨267,true,(30543/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [38,1,26,4,81,10,61],⟨127,true,(65813/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,2,79,83,75],⟨137,true,(167393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 6 7)) [79,38,43,6,10,37,68],⟨67,true,(94497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [21,38,48,81,25,33,70],⟨147,true,(59539/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [28,50,35,40,32,46,72],⟨247,true,(10159/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [32,25,20,82,81,43,63],⟨679,true,(104029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [0,45,4,26,1,38,63],⟨79,true,(198287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [29,57,79],⟨26,false,(139039/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,9))) [68,4,11],⟨29,true,(432559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [82,83,25],⟨126,true,(173399/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,86,24],⟨145,true,(170523/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,82,43],⟨237,true,(39791/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [87,38,50],⟨249,true,(414657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [38,82,88],⟨269,true,(319201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [4],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [54,16,5,76,7,19,27],⟨345,true,(133029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,76,89,26,38],⟨579,true,(21131/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,85,2,7,19,39],⟨347,true,(2257/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [57,28,8,5,3,81,20],⟨159,true,(12427/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,3,8,false⟩) [57,28,8,5,60,67],⟨358,false,(79517/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,2,true⟩) [57,29,79,77,97,63],⟨126,false,(274489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [57,29,79,77,1,14],⟨136,true,(87601/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,9,false⟩) [57,29,79,77,91,68],⟨269,false,(558333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,29,104,92,97,4],⟨26,true,(69387/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [63,29,104,92,16,28],⟨256,true,(26813/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,82,25,83,54,90],⟨27,false,(590469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,82,25,83,20,32,80],⟨379,true,(46461/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,82,25,83,22,95,49],⟨479,true,(84147/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,107,29,15,19,93],⟨146,true,(42483/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,107,29,87,100,46],⟨467,true,(108533/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,107,29,95,41,47],⟨469,true,(37027/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [68,80,96,29,63,20],⟨136,false,(219743/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,109,38,94,97,1,3],⟨17,true,(61021/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [105,88,38,82,16,23,101],⟨157,true,(8211/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,5),7,3,6,true⟩) [73,99,110,46,39,42,80],⟨367,true,(6563/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [84,10,115],⟨13,true,(282749/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [116,25,51],⟨156,true,(4959/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [29,107,42],⟨235,true,(64013/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,82,117],⟨237,true,(16009/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [87,38,110],⟨249,true,(211919/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [110,46,99],⟨459,true,(366949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,115,97,13,108],⟨15,true,(1967/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [14,3,20,97,55],⟨129,true,(21023/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [121,97,83,4,63],⟨27,true,(44551/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [32,97,125,4,63],⟨29,true,(136027/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,126,59],⟨127,true,(141549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,120,125,63],⟨259,true,(2691/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,119,42,92,114],⟨256,true,(70273/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [92,10,25,4,128,79,55],⟨267,true,(130061/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,128,117,97,10,92,63],⟨67,true,(139533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,115,79,128,90],⟨137,true,(99383/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [111,38,112,125,25,122,105],⟨147,true,(138671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [98,38,46,32,100,129,69],⟨357,true,(11903/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,117,128,79,115,29,108],⟨136,true,(201329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [120,110,129,100,32,46,72],⟨247,true,(2638/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [14,53,20,36,125,44,68],⟨168,true,(26901/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,109,4,26,118,38,63],⟨79,true,(79099/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [14,57,97],⟨13,true,(122861/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [15,58,97],⟨14,true,(74119/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [109,10,139],⟨39,true,(641701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [131,128,25],⟨126,true,(36461/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [135,133,116],⟨135,true,(112293/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,134,116],⟨145,true,(363047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,130,42],⟨235,true,(163273/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,131,117],⟨237,true,(328069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [137,38,110],⟨249,true,(215063/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,4,false⟩) [54,16,5,124,7,19,27],⟨345,true,(66527/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,124,139,26,38],⟨579,true,(29963/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,132,115,7,19,39],⟨347,true,(114477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [57,146,8,5,3,125,20],⟨159,true,(105307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,9,false⟩) [57,29,79,106,127,68],⟨269,false,(528573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [57,29,79,106,142,32],⟨369,true,(47211/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,136,143,63],⟨136,false,(8443/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [63,29,136,143,16,146],⟨256,true,(29033/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,131,25,128,54,90],⟨27,false,(586537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,131,25,128,20,32,154],⟨379,true,(47021/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,131,25,128,22,148,113],⟨479,true,(173867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,116,134,136,39,42],⟨367,true,(106411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,156,29,15,19,145],⟨146,true,(26987/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,156,29,137,151,46],⟨467,true,(22061/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,156,29,148,41,123],⟨469,true,(189699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,158,38,147,97,140,3],⟨17,true,(158259/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,158,38,147,16,144,152],⟨157,true,(2137/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [165,25,51],⟨156,true,(20173/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [29,156,42],⟨235,true,(66233/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,131,160],⟨237,true,(5148/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [137,38,159],⟨249,true,(435699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [159,46,150],⟨459,true,(386719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,164,97,13,157],⟨15,true,(6409/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [168,97,128,4,63],⟨27,true,(74313/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,172,59],⟨127,true,(2257/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,167,125,63],⟨259,true,(4271/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,166,42,143,155],⟨256,true,(151429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [143,10,25,4,173,79,55],⟨267,true,(66177/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [38,140,26,4,125,10,61],⟨127,true,(144883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,177,160,97,10,143,63],⟨67,true,(28599/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,164,79,177,90],⟨137,true,(201421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [161,38,162,125,25,169,153],⟨147,true,(74871/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [149,38,46,32,151,174,69],⟨357,true,(11963/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,160,177,79,164,29,157],⟨136,true,(25857/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,139,29,127,160,157],⟨369,true,(38661/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [167,159,174,151,32,46,72],⟨247,true,(174109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [97,44,4,138,140,36,63],⟨68,true,(44637/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,158,4,26,140,38,63],⟨79,true,(80941/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [44,79,185],⟨38,true,(110181/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [176,177,25],⟨126,true,(370237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [181,179,165],⟨135,true,(457819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,180,165],⟨145,true,(37951/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,175,42],⟨235,true,(337429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,176,160],⟨237,true,(66353/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [184,38,159],⟨249,true,(27561/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,171,186,26,38],⟨579,true,(60369/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,178,164,7,19,39],⟨347,true,(57301/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [157,34,13,5,7,27,195],⟨345,true,(66629/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,182,188,63],⟨136,false,(416523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [63,29,182,188,16,191],⟨256,true,(75917/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,176,25,177,54,90],⟨27,false,(9144/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,176,25,177,20,32,183],⟨379,true,(236699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,176,25,177,22,193,163],⟨479,true,(177469/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,165,180,182,39,42],⟨367,true,(21419/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,198,29,15,19,190],⟨146,true,(218501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,198,29,184,195,46],⟨467,true,(13927/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,198,29,193,41,170],⟨469,true,(38909/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,200,38,192,97,140,3],⟨17,true,(158823/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,200,38,192,16,189,152],⟨157,true,(17221/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [207,25,51],⟨156,true,(40471/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [29,198,42],⟨235,true,(168917/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,176,202],⟨237,true,(332449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [184,38,201],⟨249,true,(222289/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [201,46,194],⟨459,true,(391207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,206,97,13,199],⟨15,true,(80383/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [210,97,177,4,63],⟨27,true,(11767/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,214,59],⟨127,true,(727/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,209,125,63],⟨259,true,(137947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,208,42,188,197],⟨256,true,(30991/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [188,10,25,4,215,79,55],⟨267,true,(33271/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,215,202,97,10,188,63],⟨67,true,(72101/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,206,79,215,90],⟨137,true,(8069/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [203,38,204,125,25,211,153],⟨147,true,(38029/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [196,38,46,32,195,216,69],⟨357,true,(59933/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,202,215,79,206,29,199],⟨136,true,(208423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,186,29,127,202,199],⟨369,true,(195707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [209,201,216,195,32,46,72],⟨247,true,(177319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,200,4,26,140,38,63],⟨79,true,(162511/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [218,215,25],⟨126,true,(92871/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [222,220,207],⟨135,true,(459359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,221,207],⟨145,true,(95721/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,217,42],⟨235,true,(68191/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,218,202],⟨237,true,(333179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [225,38,201],⟨249,true,(111947/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,213,226,26,38],⟨579,true,(120889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,219,206,7,19,39],⟨347,true,(22929/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [199,34,13,5,7,27,234],⟨345,true,(133329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,223,227,63],⟨136,false,(103819/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,218,25,215,54,90],⟨27,false,(585011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,218,25,215,20,32,224],⟨379,true,(59351/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,218,25,215,22,232,205],⟨479,true,(179997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,207,221,223,39,42],⟨367,true,(107289/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,217,29,15,19,229],⟨146,true,(43807/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,217,29,225,234,46],⟨467,true,(2241/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,217,29,232,41,212],⟨469,true,(196333/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,238,38,231,97,140,3],⟨17,true,(63629/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,238,38,231,16,228,152],⟨157,true,(68979/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [245,25,51],⟨156,true,(161979/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,218,240],⟨237,true,(333373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [225,38,239],⟨249,true,(112579/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [239,46,233],⟨459,true,(196943/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,244,97,13,237],⟨15,true,(80451/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [247,97,215,4,63],⟨27,true,(377681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,251,59],⟨127,true,(145617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,230,125,63],⟨259,true,(138543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,246,42,227,236],⟨256,true,(77871/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [227,10,25,4,252,79,55],⟨267,true,(66623/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,252,240,97,10,227,63],⟨67,true,(72259/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,244,79,252,90],⟨137,true,(201857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [241,38,242,125,25,248,153],⟨147,true,(153421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [235,38,46,32,234,253,69],⟨357,true,(11997/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,240,252,79,244,29,237],⟨136,true,(52213/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,226,29,127,240,237],⟨369,true,(196201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [230,239,253,234,32,46,72],⟨247,true,(89601/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,238,4,26,140,38,63],⟨79,true,(162789/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [255,252,25],⟨126,true,(371863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [259,257,245],⟨135,true,(91957/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,258,245],⟨145,true,(384379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,254,42],⟨235,true,(170871/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,255,240],⟨237,true,(66707/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [262,38,239],⟨249,true,(452199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,250,263,26,38],⟨579,true,(30239/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,256,244,7,19,39],⟨347,true,(114657/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [237,34,13,5,7,27,271],⟨345,true,(4167/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,260,264,63],⟨136,false,(414897/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,255,25,252,54,90],⟨27,false,(23397/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,255,25,252,20,32,261],⟨379,true,(47513/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,255,25,252,22,269,243],⟨479,true,(181259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,245,258,260,39,42],⟨367,true,(53671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,254,29,15,19,266],⟨146,true,(27409/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,254,29,262,271,46],⟨467,true,(5619/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,254,29,269,41,249],⟨469,true,(39491/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,275,38,268,97,140,3],⟨17,true,(318259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,275,38,268,16,265,152],⟨157,true,(138009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [282,25,51],⟨156,true,(324009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,255,277],⟨237,true,(83397/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [262,38,276],⟨249,true,(453461/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [276,46,270],⟨459,true,(79043/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,281,97,13,274],⟨15,true,(160943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [284,97,252,4,63],⟨27,true,(378021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,288,59],⟨127,true,(72841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,267,125,63],⟨259,true,(69347/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,283,42,264,273],⟨256,true,(155981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [264,10,25,4,289,79,55],⟨267,true,(26659/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,289,277,97,10,264,63],⟨67,true,(144609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,281,79,289,90],⟨137,true,(201891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [278,38,279,125,25,285,153],⟨147,true,(154121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [272,38,46,32,271,290,69],⟨357,true,(29999/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,277,289,79,281,29,274],⟨136,true,(104489/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,263,29,127,277,274],⟨369,true,(9819/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [267,276,290,271,32,46,72],⟨247,true,(3599/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,275,4,26,140,38,63],⟨79,true,(65141/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [292,289,25],⟨126,true,(371977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [296,294,282],⟨135,true,(57487/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,295,282],⟨145,true,(38513/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,291,42],⟨235,true,(341981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,292,277],⟨237,true,(333637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [299,38,276],⟨249,true,(454209/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,287,300,26,38],⟨579,true,(120971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,293,281,7,19,39],⟨347,true,(5733/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [274,34,13,5,7,27,308],⟨345,true,(133349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,297,301,63],⟨136,false,(414783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,292,25,289,54,90],⟨27,false,(584899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,292,25,289,20,32,298],⟨379,true,(237621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,292,25,289,22,306,280],⟨479,true,(18191/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,282,295,297,39,42],⟨367,true,(53679/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,291,29,15,19,303],⟨146,true,(219391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,291,29,299,308,46],⟨467,true,(28127/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,291,29,306,41,286],⟨469,true,(197983/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,312,38,305,97,140,3],⟨17,true,(318299/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,312,38,305,16,302,152],⟨157,true,(138023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [319,25,51],⟨156,true,(324023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,292,314],⟨237,true,(333653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [299,38,313],⟨249,true,(22743/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [313,46,307],⟨459,true,(395881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,318,97,13,311],⟨15,true,(160957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [321,97,289,4,63],⟨27,true,(94531/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,325,59],⟨127,true,(72851/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,304,125,63],⟨259,true,(138739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,320,42,301,310],⟨256,true,(39013/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [301,10,25,4,326,79,55],⟨267,true,(13331/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,326,314,97,10,301,63],⟨67,true,(144637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,318,79,326,90],⟨137,true,(100951/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [315,38,316,125,25,322,153],⟨147,true,(154429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [309,38,46,32,308,327,69],⟨357,true,(30001/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,314,326,79,318,29,311],⟨136,true,(209017/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,300,29,127,314,311],⟨369,true,(49107/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [304,313,327,308,32,46,72],⟨247,true,(180293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,312,4,26,140,38,63],⟨79,true,(325749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [329,326,25],⟨126,true,(93003/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [333,331,319],⟨135,true,(459929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,332,319],⟨145,true,(96363/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,328,42],⟨235,true,(85513/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,329,314],⟨237,true,(83417/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [336,38,313],⟨249,true,(455203/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,324,337,26,38],⟨579,true,(7561/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,3,4,false⟩) [56,25,330,318,7,19,39],⟨347,true,(114661/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,4,false⟩) [311,34,13,5,7,27,345],⟨345,true,(2667/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,334,338,63],⟨136,false,(103687/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,329,25,326,54,90],⟨27,false,(584891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,329,25,326,20,32,335],⟨379,true,(237637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,329,25,326,22,343,317],⟨479,true,(91111/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,319,332,334,39,42],⟨367,true,(107363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,328,29,15,19,340],⟨146,true,(109721/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,328,29,336,345,46],⟨467,true,(22513/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,328,29,343,41,323],⟨469,true,(99123/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,349,38,342,97,140,3],⟨17,true,(31831/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,349,38,342,16,339,152],⟨157,true,(138027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [356,25,51],⟨156,true,(324027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,329,351],⟨237,true,(333673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [336,38,350],⟨249,true,(91103/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [350,46,344],⟨459,true,(198099/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,355,97,13,348],⟨15,true,(160961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [358,97,326,4,63],⟨27,true,(75631/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,362,59],⟨127,true,(36427/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,341,125,63],⟨259,true,(138753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,357,42,338,347],⟨256,true,(78037/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [338,10,25,4,363,79,55],⟨267,true,(26663/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,355,79,363,90],⟨137,true,(40381/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [352,38,353,125,25,359,153],⟨147,true,(38643/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [346,38,46,32,345,364,69],⟨357,true,(120007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,351,363,79,355,29,348],⟨136,true,(52257/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,337,29,127,351,348],⟨369,true,(196443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [341,350,364,345,32,46,72],⟨247,true,(90223/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,349,4,26,140,38,63],⟨79,true,(162881/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [366,363,25],⟨126,true,(372023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [369,367,356],⟨135,true,(459939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [46,368,356],⟨145,true,(385599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,365,42],⟨235,true,(171037/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,366,351],⟨237,true,(166839/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [372,38,350],⟨249,true,(113917/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,361,373,26,38],⟨579,true,(60489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,370,374,63],⟨136,false,(414737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,366,25,363,54,90],⟨27,false,(584889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,366,25,363,20,32,371],⟨379,true,(118821/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,366,25,363,22,379,354],⟨479,true,(45593/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,356,368,370,39,42],⟨367,true,(26841/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,4,true⟩) [74,42,365,29,15,19,376],⟨146,true,(43893/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,7,false⟩) [74,42,365,29,372,345,46],⟨467,true,(11259/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,365,29,379,41,360],⟨469,true,(19837/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,383,38,378,97,140,3],⟨17,true,(159157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,383,38,378,16,375,152],⟨157,true,(34507/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [390,25,51],⟨156,true,(81007/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [29,366,385],⟨237,true,(333679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [372,38,384],⟨249,true,(227909/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [384,46,380],⟨459,true,(7927/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [5,389,97,13,382],⟨15,true,(80481/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,7⟩)) [392,97,363,4,63],⟨27,true,(75633/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,396,59],⟨127,true,(14571/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,377,125,63],⟨259,true,(138757/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,391,42,374,381],⟨256,true,(156081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [374,10,25,4,397,79,55],⟨267,true,(33329/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,389,79,397,90],⟨137,true,(100953/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [386,38,387,125,25,393,153],⟨147,true,(154637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,385,397,79,389,29,382],⟨136,true,(209031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,373,29,127,385,382],⟨369,true,(196447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [377,384,398,345,32,46,72],⟨247,true,(180517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [32,25,20,400,125,385,63],⟨679,true,(112103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,383,4,26,140,38,63],⟨79,true,(162883/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [400,397,25],⟨126,true,(186013/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [369,401,390],⟨135,true,(459941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,399,42],⟨235,true,(342081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,400,385],⟨237,true,(4171/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [405,38,384],⟨249,true,(455889/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [54,16,5,395,407,26,38],⟨579,true,(120979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,403,408,63],⟨136,false,(207367/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [103,400,25,397,54,90],⟨27,false,(73111/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,400,25,397,20,32,404],⟨379,true,(237643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,400,25,397,22,412,388],⟨479,true,(91221/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,3,6,true⟩) [65,46,390,402,403,39,42],⟨367,true,(21473/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,399,29,412,41,394],⟨469,true,(198429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [68,416,38,411,97,140,3],⟨17,true,(63663/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [68,416,38,411,16,409,152],⟨157,true,(138029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [421,25,51],⟨156,true,(324029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [418,44,52],⟨378,true,(58673/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [417,46,413],⟨459,true,(396421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,6,9) 7)) [413,51,406],⟨569,true,(163041/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,410,125,63],⟨259,true,(69379/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,422,42,408,414],⟨256,true,(156083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [408,10,25,4,397,79,55],⟨267,true,(133317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [7,408,39,97,79,15,63],⟨46,true,(237281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [4,25,29,420,79,397,90],⟨137,true,(201907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [97,418,397,79,420,29,415],⟨136,true,(209033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 2 7 9)) [38,79,407,29,127,418,415],⟨369,true,(196449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [410,417,426,345,32,46,72],⟨247,true,(180549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [428,397,25],⟨126,true,(372027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,427,42],⟨235,true,(342083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [29,428,418],⟨237,true,(166841/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [433,38,417],⟨249,true,(455991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [38,428,406],⟨269,true,(16921/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,431,434,63],⟨136,false,(414733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,3,4,true⟩) [63,29,431,434,64,66],⟨346,false,(276581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [63,436,430,397,97,4],⟨27,true,(378169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [103,428,25,397,20,32,432],⟨379,true,(59411/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,397,22,437,419],⟨479,true,(7299/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,427,29,437,41,424],⟨469,true,(24807/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,9) 7)) [442,10,407],⟨39,true,(65641/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [443,46,413],⟨459,true,(198227/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [127,8,5,445,57],⟨59,true,(10041/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [38,97,125,441,59],⟨127,true,(145711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [32,16,435,125,63],⟨259,true,(138759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [29,422,42,434,439],⟨256,true,(39021/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 6 7)) [79,448,418,97,10,434,63],⟨67,true,(144649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 7)) [346,38,46,32,345,449,69],⟨357,true,(15001/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [435,443,449,345,32,46,72],⟨247,true,(45141/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [97,442,4,26,140,38,63],⟨79,true,(325767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [25,420,451],⟨16,true,(138991/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [428,448,25],⟨126,true,(93007/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,7))) [452,430,421],⟨135,true,(57493/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [29,450,42],⟨235,true,(85521/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [453,38,443],⟨249,true,(456039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,1,2,true⟩) [56,25,451,420,97,103],⟨127,false,(290423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,2,true⟩) [57,458,8,5,57],⟨25,false,(338611/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [63,29,431,456,97,4],⟨26,true,(183419/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [63,29,431,456,63],⟨136,false,(103683/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [63,436,430,448,97,4],⟨27,true,(37817/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,448,22,459,444],⟨479,true,(182491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,450,29,459,41,446],⟨469,true,(198469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [465,46,413],⟨459,true,(39647/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [458,465,449,345,32,46,72],⟨247,true,(180571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [468,38,465],⟨249,true,(228031/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,448,22,469,466],⟨479,true,(91249/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,450,29,469,41,467],⟨469,true,(7939/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [470,46,413],⟨459,true,(396477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [458,470,449,345,32,46,72],⟨247,true,(90287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [473,38,470],⟨249,true,(57009/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,448,22,474,471],⟨479,true,(182501/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,450,29,474,41,472],⟨469,true,(99239/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [475,46,413],⟨459,true,(1239/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [458,475,449,345,32,46,72],⟨247,true,(7223/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [478,38,475],⟨249,true,(114019/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,448,22,479,476],⟨479,true,(182503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,9,false⟩) [74,42,450,29,479,41,477],⟨469,true,(198479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 4 9)) [141,38,22,464,3,478,460],⟨49,true,(273861/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 5 9)) [458,480,449,345,32,46,72],⟨247,true,(5643/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [483,38,480],⟨249,true,(456079/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,4,9,false⟩) [103,428,25,448,22,484,481],⟨479,true,(22813/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [483,38,485],⟨249,true,(5701/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,9) 7)) [485,46,413],⟨459,true,(396483/1000000)⟩⟩]

def recordsRootpppmmmpmmm : Array Endpoint := recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 414

private theorem areaRootpppmmmpmmmSlice0 :
    runArea tableRootpppmmmpmmm (seedRecords seedsRootpppmmmpmmm) ((stepsRootpppmmmpmmm.drop 0).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 12) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice1 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 12) ((stepsRootpppmmmpmmm.drop 12).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 24) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice2 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 24) ((stepsRootpppmmmpmmm.drop 24).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 36) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice3 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 36) ((stepsRootpppmmmpmmm.drop 36).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 48) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice4 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 48) ((stepsRootpppmmmpmmm.drop 48).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 60) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice5 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 60) ((stepsRootpppmmmpmmm.drop 60).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 72) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice6 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 72) ((stepsRootpppmmmpmmm.drop 72).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 84) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice7 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 84) ((stepsRootpppmmmpmmm.drop 84).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 96) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice8 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 96) ((stepsRootpppmmmpmmm.drop 96).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 108) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice9 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 108) ((stepsRootpppmmmpmmm.drop 108).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 120) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice10 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 120) ((stepsRootpppmmmpmmm.drop 120).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 132) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice11 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 132) ((stepsRootpppmmmpmmm.drop 132).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 144) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice12 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 144) ((stepsRootpppmmmpmmm.drop 144).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 156) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice13 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 156) ((stepsRootpppmmmpmmm.drop 156).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 168) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice14 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 168) ((stepsRootpppmmmpmmm.drop 168).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 180) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice15 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 180) ((stepsRootpppmmmpmmm.drop 180).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 192) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice16 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 192) ((stepsRootpppmmmpmmm.drop 192).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 204) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice17 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 204) ((stepsRootpppmmmpmmm.drop 204).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 216) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice18 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 216) ((stepsRootpppmmmpmmm.drop 216).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 228) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice19 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 228) ((stepsRootpppmmmpmmm.drop 228).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 240) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice20 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 240) ((stepsRootpppmmmpmmm.drop 240).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 252) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice21 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 252) ((stepsRootpppmmmpmmm.drop 252).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 264) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice22 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 264) ((stepsRootpppmmmpmmm.drop 264).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 276) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice23 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 276) ((stepsRootpppmmmpmmm.drop 276).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 288) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice24 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 288) ((stepsRootpppmmmpmmm.drop 288).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 300) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice25 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 300) ((stepsRootpppmmmpmmm.drop 300).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 312) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice26 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 312) ((stepsRootpppmmmpmmm.drop 312).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 324) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice27 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 324) ((stepsRootpppmmmpmmm.drop 324).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 336) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice28 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 336) ((stepsRootpppmmmpmmm.drop 336).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 348) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice29 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 348) ((stepsRootpppmmmpmmm.drop 348).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 360) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice30 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 360) ((stepsRootpppmmmpmmm.drop 360).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 372) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice31 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 372) ((stepsRootpppmmmpmmm.drop 372).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 384) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice32 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 384) ((stepsRootpppmmmpmmm.drop 384).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 396) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice33 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 396) ((stepsRootpppmmmpmmm.drop 396).take 12) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 408) := by decide +kernel

private theorem areaRootpppmmmpmmmSlice34 :
    runArea tableRootpppmmmpmmm (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 408) ((stepsRootpppmmmpmmm.drop 408).take 6) =
      some (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 414) := by decide +kernel

theorem recordsRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : RecordsHold A recordsRootpppmmmpmmm := by
  have hsigns := signsRootpppmmmpmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmmm_sound S hp) (ancestorsRootpppmmmpmmm_sound S hp) seedsRootpppmmmpmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 12) :=
    S.run_area hsigns hbase areaRootpppmmmpmmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 24) :=
    S.run_area hsigns h0 areaRootpppmmmpmmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 36) :=
    S.run_area hsigns h1 areaRootpppmmmpmmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 48) :=
    S.run_area hsigns h2 areaRootpppmmmpmmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 60) :=
    S.run_area hsigns h3 areaRootpppmmmpmmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 72) :=
    S.run_area hsigns h4 areaRootpppmmmpmmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 84) :=
    S.run_area hsigns h5 areaRootpppmmmpmmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 96) :=
    S.run_area hsigns h6 areaRootpppmmmpmmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 108) :=
    S.run_area hsigns h7 areaRootpppmmmpmmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 120) :=
    S.run_area hsigns h8 areaRootpppmmmpmmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 132) :=
    S.run_area hsigns h9 areaRootpppmmmpmmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 144) :=
    S.run_area hsigns h10 areaRootpppmmmpmmmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 156) :=
    S.run_area hsigns h11 areaRootpppmmmpmmmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 168) :=
    S.run_area hsigns h12 areaRootpppmmmpmmmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 180) :=
    S.run_area hsigns h13 areaRootpppmmmpmmmSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 192) :=
    S.run_area hsigns h14 areaRootpppmmmpmmmSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 204) :=
    S.run_area hsigns h15 areaRootpppmmmpmmmSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 216) :=
    S.run_area hsigns h16 areaRootpppmmmpmmmSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 228) :=
    S.run_area hsigns h17 areaRootpppmmmpmmmSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 240) :=
    S.run_area hsigns h18 areaRootpppmmmpmmmSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 252) :=
    S.run_area hsigns h19 areaRootpppmmmpmmmSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 264) :=
    S.run_area hsigns h20 areaRootpppmmmpmmmSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 276) :=
    S.run_area hsigns h21 areaRootpppmmmpmmmSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 288) :=
    S.run_area hsigns h22 areaRootpppmmmpmmmSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 300) :=
    S.run_area hsigns h23 areaRootpppmmmpmmmSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 312) :=
    S.run_area hsigns h24 areaRootpppmmmpmmmSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 324) :=
    S.run_area hsigns h25 areaRootpppmmmpmmmSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 336) :=
    S.run_area hsigns h26 areaRootpppmmmpmmmSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 348) :=
    S.run_area hsigns h27 areaRootpppmmmpmmmSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 360) :=
    S.run_area hsigns h28 areaRootpppmmmpmmmSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 372) :=
    S.run_area hsigns h29 areaRootpppmmmpmmmSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 384) :=
    S.run_area hsigns h30 areaRootpppmmmpmmmSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 396) :=
    S.run_area hsigns h31 areaRootpppmmmpmmmSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 408) :=
    S.run_area hsigns h32 areaRootpppmmmpmmmSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpppmmmpmmm stepsRootpppmmmpmmm 414) :=
    S.run_area hsigns h33 areaRootpppmmmpmmmSlice34
  exact h34

def factorsRootpppmmmpmmm : List PhysicalFactor := [
   ⟨.quadArea (4,9,0,5) false (.original (.scalar 62)) [7] 482 487 12 447,[((-933813/62500000),[]),((-77373/100000),[3,5]),((216591/1000000),[3,13]),((77373/100000),[4]),((-216591/1000000),[4,13]),((216591/1000000),[5,12]),((-216591/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,3,true⟩,56,25,420,451,140,431,0⟩,[((857247123/2500000000),[0]),((63663/200000),[0,6]),((-1885534623/2500000000),[0,8]),((-63663/200000),[2,6]),((1885534623/2500000000),[2,8]),((63663/200000),[7]),((-1885534623/2500000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,56,25,420,451,455,0,0⟩,[((1653034623/2500000000),[0,6]),((-1885534623/2500000000),[0,8]),((-1885534623/2500000000),[6,9]),((1885534623/2500000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),5,0,2,true⟩,57,458,8,5,0,0,57⟩,[((190027365784020879790401/1000000000000000000000000),[]),((93/1000),[1,2]),((-773694375201/1000000000000),[1,5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,57,458,8,5,0,4,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,63,29,431,456,97,0,4⟩,[((-93/1000),[0,1]),((-93007/250000),[1,2]),((175951903617/200000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,63,436,430,448,97,0,4⟩,[((-166841/500000),[0,1]),((-145711/1000000),[1,2]),((175951903617/200000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,68,442,38,436,97,140,3⟩,[((-3435954463467/200000000000000),[]),((-93/1000),[0]),((-59411/250000),[0,1]),((169810946919/200000000000),[0,8]),((-166841/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,2,false⟩,68,442,38,436,0,4,127⟩,[((-93/1000),[1,2]),((169810946919/200000000000),[1,9]),((-166841/500000),[1,13])]⟩,
   ⟨.endpoint (1,3,6) false 463,[((103683/250000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,2,5) true 461,[((338611/1000000),[]),((-1),[1,5])]⟩,
   ⟨.elementary 4,[((-93/1000),[]),((-1),[0,0,3]),(1,[0,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 436,[((-166841/500000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 31,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 32,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,5) true 458,[((-85521/250000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 29,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 486,[((-5701/12500),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) true 38,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 428,[((-133317/1000000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 438,[((-16921/50000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 39,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,7,8) true 423,[((-58673/200000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 42,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 418,[((-21473/200000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,5,7) false 46,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,3,4) true 19,[((175951903617/200000000000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) false 430,[((-201907/1000000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,9) true 20,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,5) false 457,[((-57493/125000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 26,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 421,[((-138029/1000000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,6,7) false 25,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 4,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 464,[((-37817/100000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,6) true 462,[((-183419/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,7) true 10,[((-93/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,8) false 187,[((-110181/250000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 8,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) false 79,[((-124539/1000000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,4,6) false 429,[((-237281/1000000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,2) false 97,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 420,[((-63663/200000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 395,[((-80481/500000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 455,[((-138991/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,9) true 454,[((-325767/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) true 13,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,6,7) true 51,[((-93/1000),[]),(1,[4,7]),((-1),[4,9]),((-1),[5,6]),(1,[5,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,9) true 425,[((-163041/500000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,1,7,6) true false (.original (.scalar 440)),[((-746419/1000000),[2,6]),((746419/1000000),[2,8]),((-1023/1000),[3,7]),((1023/1000),[3,9]),((1023/1000),[6]),((-276581/1000000),[6,9]),((746419/1000000),[7]),((276581/1000000),[7,8]),((-1023/1000),[8]),((-746419/1000000),[9])]⟩,
   ⟨.relation (.quad (2,8,6,9) [7] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),60,4⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 1),(2,4,9),(2,3,9),(3,4,9),true,true,true,(53103/62500),69,32⟩,[((15633969/50000000),[]),((-2432/15625),[1]),((77373/100000),[1,2]),((-309041/500000),[1,13]),((-53103/62500),[2,3]),((37959/500000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-37959/500000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,5,2,8) [6] true (.standard 0),(3,5,8),(2,3,5),(2,3,8),true,true,false,(2697/5000),102,458⟩,[((-6800373357/31250000000),[]),((3023/31250),[1,2]),((-79517/125000),[1,5]),((2697/5000),[1,11]),((-21941/50000),[2,4]),((85521/250000),[2,10]),((-49329/250000),[4,11]),((21941/50000),[5]),((49329/250000),[5,10]),((-85521/250000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,8,6) [7] true (.standard 0),(2,6,9),(2,8,9),(6,8,9),true,true,false,(2697/5000),438,71⟩,[((-293577424542489/1250000000000000),[]),((3864886209/25000000000),[1,7]),((16921/50000),[1,11]),((-12325386209/25000000000),[1,13]),((-2697/5000),[6,11]),((17349886209/25000000000),[6,13]),((2697/5000),[7,10]),((-17349886209/25000000000),[7,12]),((-10049/50000),[10,13]),((10049/50000),[11,12])]⟩]

def polynomialsRootpppmmmpmmm : List Polynomial := factorsRootpppmmmpmmm.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : ∀ p ∈ polynomialsRootpppmmmpmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpmmm_sound S hp) (signsRootpppmmmpmmm_sound S hp) (recordsRootpppmmmpmmm_sound S hp)
  decide +kernel

def midRootpppmmmpmmm : Box := [((528203/1000000),(10997/12500)),((96383/200000),(879439/1000000)),((494297/1000000),(879759/1000000)),((96383/200000),(10993/12500)),((176037/1000000),(586273/1000000)),((105749/1000000),(237393/500000)),((127819/250000),(171459/200000)),((10551/40000),(696761/1000000)),((14923/50000),(626419/1000000)),((170411/500000),(176893/250000)),((356243/500000),1),((105749/1000000),(58449/125000)),((10571/100000),(281963/1000000)),((417837/500000),1)]

def boxRootpppmmmpmmm : Box := [((824409/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((824409/1000000),(879759/1000000)),((635349/1000000),(10993/12500)),((225913/1000000),(510993/1000000)),((105749/1000000),(356551/1000000)),((692409/1000000),(171459/200000)),((217881/500000),(314837/500000)),((4209/10000),(589021/1000000)),((232073/500000),(324251/500000)),((235779/250000),1),((105749/1000000),(373187/1000000)),((10571/100000),(107913/500000)),((29727/31250),1)]

def cutsRootpppmmmpmmm : List Cut := [
   ⟨37,1,true,(197213/250000)⟩,
   ⟨37,2,true,(789139/1000000)⟩,
   ⟨45,0,true,(789139/1000000)⟩,
   ⟨41,11,false,(87807/200000)⟩,
   ⟨15,10,true,(919943/1000000)⟩,
   ⟨16,12,false,(240007/1000000)⟩,
   ⟨19,3,true,(499327/1000000)⟩,
   ⟨31,13,true,(909341/1000000)⟩,
   ⟨33,3,true,(273379/500000)⟩,
   ⟨33,13,true,(920233/1000000)⟩,
   ⟨10,5,false,(214623/500000)⟩,
   ⟨48,4,true,(182961/1000000)⟩,
   ⟨39,7,true,(417127/1000000)⟩,
   ⟨49,6,true,(631949/1000000)⟩,
   ⟨38,9,true,(107503/250000)⟩,
   ⟨25,8,false,(620981/1000000)⟩,
   ⟨46,8,true,(18091/50000)⟩,
   ⟨14,8,false,(149279/250000)⟩,
   ⟨22,6,true,(1998/3125)⟩,
   ⟨20,8,true,(364641/1000000)⟩,
   ⟨26,7,false,(687247/1000000)⟩,
   ⟨51,4,true,(46483/250000)⟩,
   ⟨36,9,false,(172349/250000)⟩,
   ⟨42,4,true,(225913/1000000)⟩,
   ⟨42,5,false,(422779/1000000)⟩,
   ⟨50,8,true,(371223/1000000)⟩,
   ⟨32,5,false,(52477/125000)⟩,
   ⟨17,4,false,(137033/250000)⟩,
   ⟨43,7,false,(314837/500000)⟩,
   ⟨30,9,false,(677853/1000000)⟩,
   ⟨59,2,true,(81883/100000)⟩,
   ⟨59,10,true,(937381/1000000)⟩,
   ⟨60,12,false,(47451/200000)⟩,
   ⟨61,4,false,(265021/500000)⟩,
   ⟨58,7,true,(216817/500000)⟩,
   ⟨62,6,true,(648187/1000000)⟩,
   ⟨12,0,true,(81883/100000)⟩,
   ⟨1,9,false,(665731/1000000)⟩,
   ⟨2,9,false,(165747/250000)⟩,
   ⟨3,5,false,(417101/1000000)⟩,
   ⟨4,5,false,(382889/1000000)⟩,
   ⟨6,9,true,(446191/1000000)⟩,
   ⟨7,8,true,(394871/1000000)⟩,
   ⟨8,9,true,(28209/62500)⟩,
   ⟨31,13,true,(117379/125000)⟩,
   ⟨33,3,true,(3869/6250)⟩,
   ⟨33,13,true,(236589/250000)⟩,
   ⟨25,11,false,(197481/500000)⟩,
   ⟨14,8,false,(591007/1000000)⟩,
   ⟨22,6,true,(138383/200000)⟩,
   ⟨20,8,true,(81707/200000)⟩,
   ⟨36,9,false,(81513/125000)⟩,
   ⟨42,5,false,(37331/100000)⟩,
   ⟨59,2,true,(822567/1000000)⟩,
   ⟨59,10,true,(941223/1000000)⟩,
   ⟨60,12,false,(43827/200000)⟩,
   ⟨61,4,false,(515233/1000000)⟩,
   ⟨12,0,true,(822567/1000000)⟩,
   ⟨4,5,false,(369861/1000000)⟩,
   ⟨5,7,true,(108699/250000)⟩,
   ⟨8,9,true,(23101/50000)⟩,
   ⟨33,3,true,(629851/1000000)⟩,
   ⟨33,13,true,(949643/1000000)⟩,
   ⟨25,11,false,(191881/500000)⟩,
   ⟨14,8,false,(117903/200000)⟩,
   ⟨22,6,true,(2769/4000)⟩,
   ⟨20,8,true,(417681/1000000)⟩,
   ⟨36,9,false,(162359/250000)⟩,
   ⟨42,5,false,(360281/1000000)⟩,
   ⟨59,2,true,(823517/1000000)⟩,
   ⟨59,10,true,(942199/1000000)⟩,
   ⟨60,12,false,(216909/1000000)⟩,
   ⟨61,4,false,(256163/500000)⟩,
   ⟨12,0,true,(823517/1000000)⟩,
   ⟨5,7,true,(435299/1000000)⟩,
   ⟨8,9,true,(57927/125000)⟩,
   ⟨33,3,true,(19771/31250)⟩,
   ⟨33,13,true,(950479/1000000)⟩,
   ⟨25,11,false,(93993/250000)⟩,
   ⟨14,8,false,(589149/1000000)⟩,
   ⟨22,6,true,(138467/200000)⟩,
   ⟨20,8,true,(16797/40000)⟩,
   ⟨36,9,false,(648781/1000000)⟩,
   ⟨42,5,false,(89431/250000)⟩,
   ⟨59,2,true,(412089/500000)⟩,
   ⟨59,10,true,(471439/500000)⟩,
   ⟨60,12,false,(108173/500000)⟩,
   ⟨61,4,false,(127843/250000)⟩,
   ⟨12,0,true,(412089/500000)⟩,
   ⟨5,7,true,(6807/15625)⟩,
   ⟨8,9,true,(463817/1000000)⟩,
   ⟨33,3,true,(317327/500000)⟩,
   ⟨33,13,true,(951061/1000000)⟩,
   ⟨25,11,false,(374023/1000000)⟩,
   ⟨14,8,false,(29453/50000)⟩,
   ⟨22,6,true,(346197/500000)⟩,
   ⟨20,8,true,(420621/1000000)⟩,
   ⟨36,9,false,(324289/500000)⟩,
   ⟨42,5,false,(71377/200000)⟩,
   ⟨59,2,true,(824343/1000000)⟩,
   ⟨59,10,true,(943047/1000000)⟩,
   ⟨60,12,false,(107977/500000)⟩,
   ⟨61,4,false,(511099/1000000)⟩,
   ⟨12,0,true,(824343/1000000)⟩,
   ⟨5,7,true,(87147/200000)⟩,
   ⟨8,9,true,(7251/15625)⟩,
   ⟨33,3,true,(12703/20000)⟩,
   ⟨33,13,true,(475603/500000)⟩,
   ⟨25,11,false,(46677/125000)⟩,
   ⟨14,8,false,(73629/125000)⟩,
   ⟨22,6,true,(692409/1000000)⟩,
   ⟨20,8,true,(420823/1000000)⟩,
   ⟨36,9,false,(648519/1000000)⟩,
   ⟨42,5,false,(89161/250000)⟩,
   ⟨59,2,true,(412197/500000)⟩,
   ⟨59,10,true,(9431/10000)⟩,
   ⟨60,12,false,(13491/62500)⟩,
   ⟨61,4,false,(511017/1000000)⟩,
   ⟨12,0,true,(412197/500000)⟩,
   ⟨5,7,true,(217881/500000)⟩,
   ⟨8,9,true,(232063/500000)⟩,
   ⟨33,3,true,(79413/125000)⟩,
   ⟨33,13,true,(951251/1000000)⟩,
   ⟨25,11,false,(373239/1000000)⟩,
   ⟨20,8,true,(420883/1000000)⟩,
   ⟨36,9,false,(324251/500000)⟩,
   ⟨42,5,false,(89143/250000)⟩,
   ⟨59,2,true,(824409/1000000)⟩,
   ⟨59,10,true,(235779/250000)⟩,
   ⟨60,12,false,(107913/500000)⟩,
   ⟨61,4,false,(510993/1000000)⟩,
   ⟨12,0,true,(824409/1000000)⟩,
   ⟨8,9,true,(232073/500000)⟩,
   ⟨33,3,true,(635349/1000000)⟩,
   ⟨33,13,true,(29727/31250)⟩,
   ⟨25,11,false,(373187/1000000)⟩,
   ⟨14,8,false,(589021/1000000)⟩,
   ⟨20,8,true,(4209/10000)⟩,
   ⟨42,5,false,(356551/1000000)⟩]

theorem midRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : midRootpppmmmpmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : boxRootpppmmmpmmm.Holds x := by
  have hb := midRootpppmmmpmmm_sound S hp
  have hf := factorsRootpppmmmpmmm_sound S hp
  have b0 : Box.Holds [((789139/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((81883/100000),(879759/1000000)),((273379/500000),(10993/12500)),((225913/1000000),(137033/250000)),((105749/1000000),(52477/125000)),((1998/3125),(171459/200000)),((417127/1000000),(314837/500000)),((371223/1000000),(149279/250000)),((107503/250000),(677853/1000000)),((937381/1000000),1),((105749/1000000),(87807/200000)),((10571/100000),(240007/1000000)),((920233/1000000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((822567/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((822567/1000000),(879759/1000000)),((629851/1000000),(10993/12500)),((225913/1000000),(515233/1000000)),((105749/1000000),(369861/1000000)),((138383/200000),(171459/200000)),((108699/250000),(314837/500000)),((81707/200000),(591007/1000000)),((23101/50000),(81513/125000)),((941223/1000000),1),((105749/1000000),(191881/500000)),((10571/100000),(43827/200000)),((949643/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmpmmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((412089/500000),(10997/12500)),((197213/250000),(879439/1000000)),((412089/500000),(879759/1000000)),((317327/500000),(10993/12500)),((225913/1000000),(127843/250000)),((105749/1000000),(89431/250000)),((346197/500000),(171459/200000)),((6807/15625),(314837/500000)),((16797/40000),(29453/50000)),((463817/1000000),(648781/1000000)),((471439/500000),1),((105749/1000000),(374023/1000000)),((10571/100000),(108173/500000)),((951061/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppmmmpmmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((412197/500000),(10997/12500)),((197213/250000),(879439/1000000)),((824409/1000000),(879759/1000000)),((79413/125000),(10993/12500)),((225913/1000000),(511017/1000000)),((105749/1000000),(89143/250000)),((692409/1000000),(171459/200000)),((217881/500000),(314837/500000)),((420883/1000000),(73629/125000)),((232063/500000),(324251/500000)),((9431/10000),1),((105749/1000000),(373239/1000000)),((10571/100000),(13491/62500)),((951251/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppmmmpmmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((824409/1000000),(10997/12500)),((197213/250000),(879439/1000000)),((824409/1000000),(879759/1000000)),((635349/1000000),(10993/12500)),((225913/1000000),(510993/1000000)),((105749/1000000),(356551/1000000)),((692409/1000000),(171459/200000)),((217881/500000),(314837/500000)),((4209/10000),(589021/1000000)),((232073/500000),(324251/500000)),((235779/250000),1),((105749/1000000),(373187/1000000)),((10571/100000),(107913/500000)),((29727/31250),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpppmmmpmmm.drop 128).take 11) (by decide +kernel)
  exact b4

def combinationRootpppmmmpmmm : Combination := ⟨[.coordinate 12 true,.coordinate 0 false,.coordinate 0 true,.coordinate 1 true,.coordinate 6 false,.coordinate 9 false,.physical 56,.coordinate 4 true,.coordinate 7 false,.coordinate 8 true,.physical 54,.coordinate 2 false,.coordinate 8 false,.coordinate 2 true,.coordinate 3 true,.coordinate 13 false,.coordinate 5 true,.coordinate 3 false,.coordinate 13 true,.physical 55,.coordinate 12 false,.coordinate 1 false,.coordinate 6 true,.coordinate 4 false,.coordinate 7 true,.coordinate 9 true,.coordinate 5 false,.physical 45,.physical 47,.physical 23,.physical 29,.physical 31,.physical 33,.physical 24,.physical 18,.physical 34,.physical 20,.physical 26,.physical 36,.physical 28,.physical 17,.physical 35,.physical 53,.physical 21,.physical 9,.physical 27,.physical 44,.physical 52,.physical 40,.physical 11,.physical 0,.physical 13,.physical 57],
   [(6,[0,1]),
    (44,[2,3,4]),
    (6,[2,3,5]),
    (3,[2,3,6]),
    (38,[2,7,8]),
    (6,[2,6,7]),
    (46,[2,8,9]),
    (5,[1,2,10]),
    (17,[2,10,11]),
    (2,[2,6,12]),
    (3,[2,5,6]),
    (20,[3,6,13]),
    (13,[3,14,15]),
    (14,[3,5,7]),
    (6,[1,3,16]),
    (14,[3,16,17]),
    (9,[3,15,16]),
    (29,[3,6,9]),
    (11,[0,1,3]),
    (5,[0,3,15]),
    (23,[3,6,18]),
    (6,[3,10,11]),
    (13,[3,4,6]),
    (12,[3,5,19]),
    (8,[3,6,20]),
    (74,[7,8,13]),
    (21,[4,9,13]),
    (23,[8,9,13]),
    (2,[9,13,15]),
    (7,[0,11,13]),
    (39,[13,15,21]),
    (7,[10,11,13]),
    (4,[7,8,14]),
    (21,[14,15,22]),
    (44,[8,9,14]),
    (54,[5,8,14]),
    (14,[7,7,8]),
    (15,[7,8,9]),
    (1,[6,7,18]),
    (12,[7,15,21]),
    (24,[7,8,8]),
    (4,[5,7,15]),
    (1,[11,16,23]),
    (8,[4,16,17]),
    (7,[4,16,23]),
    (2,[4,8,16]),
    (8,[4,12,16]),
    (11,[4,10,16]),
    (25,[10,15,16]),
    (50,[11,22,24]),
    (31,[9,15,22]),
    (1,[6,22,25]),
    (3,[10,22,25]),
    (21,[0,1,22]),
    (8,[0,11,22]),
    (9,[0,15,22]),
    (18,[6,18,22]),
    (29,[1,11,22]),
    (47,[1,22,23]),
    (24,[11,11,22]),
    (6,[11,22,23]),
    (20,[10,11,22]),
    (24,[5,15,22]),
    (31,[15,19,22]),
    (4,[21,24,24]),
    (44,[17,24,24]),
    (26,[23,24,24]),
    (9,[21,24,25]),
    (54,[17,24,25]),
    (18,[0,21,24]),
    (1,[10,18,24]),
    (37,[1,21,24]),
    (38,[1,23,24]),
    (31,[11,21,24]),
    (2,[17,21,24]),
    (12,[21,23,24]),
    (4,[11,17,24]),
    (100,[11,23,24]),
    (4,[17,23,24]),
    (7,[23,23,24]),
    (8,[12,23,24]),
    (86,[10,24,26]),
    (19,[10,19,24]),
    (23,[9,15,17]),
    (47,[6,9,23]),
    (29,[9,15,26]),
    (6,[6,9,26]),
    (40,[8,9,15]),
    (16,[9,10,15]),
    (33,[0,25,26]),
    (64,[0,8,25]),
    (5,[0,20,25]),
    (20,[10,18,25]),
    (17,[11,23,25]),
    (3,[19,19,25]),
    (3,[0,0,11]),
    (9,[0,0,26]),
    (3,[0,1,23]),
    (25,[0,1,26]),
    (45,[0,1,8]),
    (39,[0,1,12]),
    (4,[0,1,20]),
    (6,[0,11,26]),
    (29,[0,8,11]),
    (9,[0,15,23]),
    (5,[0,12,15]),
    (14,[10,11,18]),
    (12,[10,18,23]),
    (1,[6,10,18]),
    (32,[1,11,21]),
    (12,[1,11,12]),
    (3,[1,5,11]),
    (3,[1,17,23]),
    (6,[1,10,26]),
    (11,[1,4,15]),
    (10,[1,10,12]),
    (12,[11,21,23]),
    (19,[8,15,21]),
    (20,[5,15,21]),
    (9,[11,17,23]),
    (59,[10,11,26]),
    (5,[4,5,11]),
    (10,[4,11,15]),
    (4,[10,11,12]),
    (25,[5,10,11]),
    (5,[5,6,17]),
    (4,[4,6,26]),
    (5,[6,12,19]),
    (1,[5,6,10]),
    (35,[6,10,20]),
    (2,[6,27]),
    (9,[11,28]),
    (11,[26,28]),
    (2,[20,28]),
    (16,[29]),
    (13,[3,29]),
    (7,[13,29]),
    (3,[0,29]),
    (9,[23,29]),
    (6,[26,29]),
    (29,[8,29]),
    (1,[0,30]),
    (38,[10,31]),
    (15,[32]),
    (9,[13,32]),
    (21,[22,32]),
    (16,[25,32]),
    (3,[23,32]),
    (15,[26,32]),
    (39,[12,32]),
    (3,[20,32]),
    (28,[33]),
    (30,[2,33]),
    (21,[3,33]),
    (44,[24,33]),
    (30,[18,33]),
    (86,[26,33]),
    (27,[34]),
    (55,[2,34]),
    (6,[3,34]),
    (27,[13,34]),
    (28,[14,34]),
    (12,[7,34]),
    (34,[9,34]),
    (1,[18,34]),
    (60,[26,34]),
    (4,[8,34]),
    (28,[5,34]),
    (17,[20,34]),
    (16,[3,35]),
    (45,[8,35]),
    (40,[36]),
    (24,[2,36]),
    (2,[13,36]),
    (31,[22,36]),
    (33,[26,36]),
    (19,[8,36]),
    (5,[20,36]),
    (45,[37]),
    (7,[7,37]),
    (2,[24,37]),
    (54,[9,37]),
    (9,[20,37]),
    (52,[38]),
    (48,[3,38]),
    (30,[14,38]),
    (24,[18,38]),
    (47,[23,38]),
    (6,[26,38]),
    (29,[39]),
    (34,[13,39]),
    (47,[22,39]),
    (4,[18,39]),
    (8,[21,39]),
    (6,[19,39]),
    (1,[16,40]),
    (6,[6,41]),
    (9,[0,42]),
    (14,[10,43]),
    (9,[10,44]),
    (6,[16,45]),
    (7,[6,46]),
    (24,[11,47]),
    (17,[16,48]),
    (10,[1,48]),
    (3,[11,48]),
    (4,[10,48]),
    (5,[49]),
    (4,[6,50]),
    (21,[11,51]),
    (4,[6,52])]⟩

theorem terminalRootpppmmmpmmm_checked : combinationRootpppmmmpmmm.check polynomialsRootpppmmmpmmm boxRootpppmmmpmmm = true := by decide +kernel

theorem caseRootpppmmmpmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmpmmm) : False :=
  Combination.false_of_check (boxRootpppmmmpmmm_sound S hp) (factorsRootpppmmmpmmm_sound S hp) terminalRootpppmmmpmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
