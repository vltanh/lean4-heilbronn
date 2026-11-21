module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppmp

/-! Exact signed and affine deductions for rootpmmpmppmpm. -/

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

def pathRootpmmpmppmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false]

def inputRootpmmpmppmpm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(509763/1000000)),((105749/1000000),(355469/1000000)),((124199/250000),(19661/25000)),((44149/200000),(304901/500000)),((241161/1000000),(29113/50000)),((105863/250000),(383001/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : inputRootpmmpmppmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmppmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))) (boxRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmppmpm : List SignStep := [
   .box (0,3,7) true (4439823767/50000000000),
   .box (0,4,5) false (1083758217/12500000000),
   .box (0,4,6) false (246801693/6250000000),
   .box (0,5,9) true (-6770095053/250000000000),
   .box (0,6,9) true (-34460779839/250000000000),
   .box (0,7,8) false (-2365847063/125000000000),
   .box (1,3,5) false (-220138033487/1000000000000),
   .box (1,4,5) false (-55277980957/200000000000),
   .box (1,5,6) true (75475791809/1000000000000),
   .box (1,5,8) true (16690121261/1000000000000),
   .box (2,3,5) true (-117430444513/1000000000000),
   .box (2,4,5) true (-31034415443/200000000000),
   .box (2,4,7) true (-4910784647/100000000000),
   .box (2,5,6) false (54413595947/1000000000000),
   .box (2,5,7) false (82954700367/1000000000000),
   .box (2,5,9) false (137497701/2500000000),
   .box (3,5,9) false (-241605011737/1000000000000),
   .box (3,6,9) false (5236408701/100000000000),
   .box (4,5,8) true (-59198321863/500000000000),
   .box (4,6,8) true (68278362569/1000000000000),
   .box (4,7,8) true (-16297486359/250000000000),
   .box (5,6,9) true (62793269849/1000000000000),
   .box (5,7,8) false (44863273833/1000000000000),
   .box (5,8,9) true (-56276464309/1000000000000),
   .extreme 8 3 true ⟨(0,5,7),[],3,Bracket.fact (5,7,3) false⟩,
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 8 3 true ⟨(0,6,7),[],3,Bracket.fact (6,7,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (336826016439/500000000000) .box,
   .plucker ⟨6,0,2,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmppmpm : List SFact := conclusions (initial ++ pathRootpmmpmppmpm) traceRootpmmpmppmpm

theorem signsRootpmmpmppmpm_checked :
    replaySigns inputRootpmmpmppmpm (initial ++ pathRootpmmpmppmpm) traceRootpmmpmppmpm = some tableRootpmmpmppmpm := by decide +kernel

theorem signsRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : AllHold (SFact.Holds V) tableRootpmmpmppmpm :=
  S.stage_signs hp (inputRootpmmpmppmpm_sound S hp) signsRootpmmpmppmpm_checked

def seedsRootpmmpmppmpm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(347/500)),
   (.floor (0,1,6) false,(43097053/125000000)),
   (.floor (0,1,7) false,(83682867/500000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,4) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(166833/1000000)⟩ 0,(166833/1000000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨59,true,(136891/1000000)⟩ 1,(136891/1000000)),
   (.ancestor ⟨67,true,(50403/250000)⟩ 2,(50403/250000)),
   (.ancestor ⟨79,true,(15967/125000)⟩ 3,(15967/125000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(60399/500000)⟩ 4,(60399/500000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 5,(60101/500000)),
   (.ancestor ⟨146,true,(14859/50000)⟩ 6,(14859/50000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(343979/1000000)⟩ 7,(343979/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.ancestor ⟨249,true,(309417/1000000)⟩ 9,(309417/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.ancestor ⟨259,true,(324841/1000000)⟩ 10,(324841/1000000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨489,true,(13057/100000)⟩ 11,(13057/100000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.ancestor ⟨69,false,(190257/250000)⟩ 12,(190257/250000)),
   (.cap (1,2,3) true .box,(439879653/500000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (1,4,8) false .box,(10291643243/12500000000)),
   (.cap (1,6,9) true .box,(45620030881/100000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 13,(153/500)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 14,(117539/200000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,9) false .box,(608690856227/1000000000000)),
   (.cap (5,6,9) true .box,(140460128259/250000000000))]

def ancestorsRootpmmpmppmpm : Array Endpoint := #[
   ⟨26,true,(166833/1000000)⟩,
   ⟨59,true,(136891/1000000)⟩,
   ⟨67,true,(50403/250000)⟩,
   ⟨79,true,(15967/125000)⟩,
   ⟨126,true,(60399/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨146,true,(14859/50000)⟩,
   ⟨148,true,(343979/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨249,true,(309417/1000000)⟩,
   ⟨259,true,(324841/1000000)⟩,
   ⟨489,true,(13057/100000)⟩,
   ⟨69,false,(190257/250000)⟩,
   ⟨234,false,(153/500)⟩,
   ⟨235,false,(117539/200000)⟩]

theorem seedsRootpmmpmppmpm_checked :
    (seedsRootpmmpmppmpm.all (fun (b,v) => b.check inputRootpmmpmppmpm tableRootpmmpmppmpm ancestorsRootpmmpmppmpm v)) = true := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue0 :
    recordAt recordsRootpmmpmppmp 7 = (⟨26,true,(166833/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue1 :
    recordAt recordsRootpmmpmppmp 63 = (⟨59,true,(136891/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue2 :
    recordAt recordsRootpmmpmppmp 68 = (⟨67,true,(50403/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue3 :
    recordAt recordsRootpmmpmppmp 93 = (⟨79,true,(15967/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue4 :
    recordAt recordsRootpmmpmppmp 104 = (⟨126,true,(60399/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue5 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue6 :
    recordAt recordsRootpmmpmppmp 179 = (⟨146,true,(14859/50000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue7 :
    recordAt recordsRootpmmpmppmp 171 = (⟨148,true,(343979/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue9 :
    recordAt recordsRootpmmpmppmp 172 = (⟨249,true,(309417/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue10 :
    recordAt recordsRootpmmpmppmp 173 = (⟨259,true,(324841/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue11 :
    recordAt recordsRootpmmpmppmp 162 = (⟨489,true,(13057/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue12 :
    recordAt recordsRootpmmpmppmp 82 = (⟨69,false,(190257/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue13 :
    recordAt recordsRootpmmpmppmp 57 = (⟨234,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmpmppmpmValue14 :
    recordAt recordsRootpmmpmppmp 58 = (⟨235,false,(117539/200000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : RecordsHold A ancestorsRootpmmpmppmpm := by
  intro i hi
  have h : i < 15 := hi
  interval_cases i
  · change (⟨26,true,(166833/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue0 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 7)
  · change (⟨59,true,(136891/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue1 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 63)
  · change (⟨67,true,(50403/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue2 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 68)
  · change (⟨79,true,(15967/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue3 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 93)
  · change (⟨126,true,(60399/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue4 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 104)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 137)
  · change (⟨146,true,(14859/50000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue6 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 179)
  · change (⟨148,true,(343979/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue7 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 171)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 136)
  · change (⟨249,true,(309417/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue9 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 172)
  · change (⟨259,true,(324841/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue10 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 173)
  · change (⟨489,true,(13057/100000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue11 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 162)
  · change (⟨69,false,(190257/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue12 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 82)
  · change (⟨234,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue13 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 57)
  · change (⟨235,false,(117539/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmpmppmpmValue14 ▸ (S.area_record (recordsRootpmmpmppmp_sound S (scope_sound (earlier := pathRootpmmpmppmp) (later := pathRootpmmpmppmpm) (by decide +kernel) hp)) 58)

def stepsRootpmmpmppmpm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,7,30,4,48],⟨236,true,(4813/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,9⟩)) [28,9,32,4,48],⟨239,true,(339311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [65,6,34,4,50],⟨235,true,(146113/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 6 9)) [7,27,37,2,9,24,53],⟨127,true,(125649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [0,30,12,16,1,28,48],⟨136,true,(48511/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [4,42,28,15,10,38,48],⟨379,true,(7177/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [4,44,11,38,6,69,60],⟨79,true,(14271/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,8))) [29,4,49],⟨38,true,(367/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [38,50,70],⟨27,false,(643729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [70,14,45],⟨69,true,(218661/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,67,27],⟨129,true,(311649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [4],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [47,66,11,6,75,0],⟨15,true,(166841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,64,68,18,75,4],⟨26,true,(85613/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,64,68,18,23,32,41],⟨469,true,(140733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [56,38,27,67,22,31,43],⟨478,true,(15799/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,77,9],⟨27,true,(384369/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,34],⟨257,true,(70131/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [61,78,37,30,16,74],⟨126,true,(967/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,81,75,76,3],⟨17,true,(98053/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [79,21,26],⟨148,true,(34399/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,78],⟨249,true,(326733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,81,44],⟨259,true,(163131/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,6,9⟩)) [77,3,75,73,50],⟨16,true,(72643/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [82,83,24,75,46],⟨127,true,(25509/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [64,75,82,4,54],⟨26,true,(171287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [35,75,88,89,72],⟨126,true,(671/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,89,30,4,48],⟨236,true,(96871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,85,40,59],⟨489,true,(135833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 6 9)) [89,27,37,83,9,24,53],⟨127,true,(25941/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 6)) [0,30,12,16,87,28,48],⟨136,true,(49143/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [20,38,24,85,21,37,56],⟨467,true,(28483/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,84,0,31,54],⟨48,true,(219771/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [4,42,28,70,10,38,48],⟨379,true,(23377/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [4,44,11,38,6,97,60],⟨79,true,(28607/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [16,48,75],⟨14,true,(508561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [74,50,75],⟨19,true,(12621/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,93,27],⟨129,true,(63141/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [95,21,24],⟨146,true,(74983/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,98,80,96,31,92],⟨478,true,(160803/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,91,94,90,75,4],⟨26,true,(4557/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,91,94,90,23,85,41],⟨469,true,(18153/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,104,9],⟨27,true,(97729/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,86],⟨257,true,(17569/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,107,75,76,100],⟨17,true,(6849/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [103,21,26],⟨148,true,(346803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,105],⟨249,true,(41403/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,107,44],⟨259,true,(40819/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [90,108,24,75,46],⟨127,true,(33949/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,101,104,50],⟨126,true,(5553/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,104,30,4,48],⟨236,true,(49189/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,110,40,59],⟨489,true,(68599/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [102,38,24,110,21,37,56],⟨467,true,(115083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,114,48],⟨136,true,(203669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,109,0,31,54],⟨48,true,(441761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 4)) [4,42,28,98,10,38,48],⟨379,true,(116929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 3 5)) [4,44,11,38,6,119,60],⟨79,true,(71521/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [101,50,75],⟨19,true,(65133/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,112,27],⟨129,true,(80449/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [116,21,24],⟨146,true,(301083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,106,118,31,115],⟨478,true,(161761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,114,117,113,75,4],⟨26,true,(93559/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,114,117,113,23,110,41],⟨469,true,(2963/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,125,9],⟨27,true,(393781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,111],⟨257,true,(140611/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,128,75,76,121],⟨17,true,(44397/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [124,21,26],⟨148,true,(347761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,126],⟨249,true,(6683/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,128,44],⟨259,true,(326611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [113,129,24,75,46],⟨127,true,(68913/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,122,125,50],⟨126,true,(70929/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,125,30,4,48],⟨236,true,(99041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,131,40,59],⟨489,true,(138087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [123,38,24,131,21,37,56],⟨467,true,(115731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,135,48],⟨136,true,(204053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,130,0,31,54],⟨48,true,(110629/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [122,50,75],⟨19,true,(136357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,133,27],⟨129,true,(161913/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [137,21,24],⟨146,true,(301731/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,127,139,31,136],⟨478,true,(81147/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,135,138,134,75,4],⟨26,true,(190033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,135,138,134,23,131,41],⟨469,true,(37233/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,144,9],⟨27,true,(98877/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,132],⟨257,true,(140623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,147,75,76,140],⟨17,true,(45243/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [143,21,26],⟨148,true,(174147/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,145],⟨249,true,(83733/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,147,44],⟨259,true,(326623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [134,148,24,75,46],⟨127,true,(69833/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,141,144,50],⟨126,true,(143363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,144,30,4,48],⟨236,true,(99441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,150,40,59],⟨489,true,(5533/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [142,38,24,150,21,37,56],⟨467,true,(57979/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,154,48],⟨136,true,(51071/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,149,0,31,54],⟨48,true,(442937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [141,50,75],⟨19,true,(138387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,152,27],⟨129,true,(162833/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [156,21,24],⟨146,true,(150979/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,146,158,31,155],⟨478,true,(162481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,154,157,153,75,4],⟨26,true,(11971/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,154,157,153,23,150,41],⟨469,true,(149177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,163,9],⟨27,true,(198199/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,151],⟨257,true,(9/64)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,166,75,76,159],⟨17,true,(28453/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [162,21,26],⟨148,true,(348481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,164],⟨249,true,(335177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,166,44],⟨259,true,(2613/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [153,167,24,75,46],⟨127,true,(2809/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,160,163,50],⟨126,true,(144317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,163,30,4,48],⟨236,true,(99647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,169,40,59],⟨489,true,(138399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [161,38,24,169,21,37,56],⟨467,true,(116033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,173,48],⟨136,true,(204403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,168,0,31,54],⟨48,true,(110771/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [160,50,75],⟨19,true,(140227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,171,27],⟨129,true,(6529/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [175,21,24],⟨146,true,(302033/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,165,177,31,174],⟨478,true,(40637/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,173,176,172,75,4],⟨26,true,(192451/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,173,176,172,23,169,41],⟨469,true,(149267/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,182,9],⟨27,true,(19847/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [58,45,27,24,17,33,170],⟨257,true,(70313/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,178],⟨17,true,(114451/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [181,21,26],⟨148,true,(87137/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,183],⟨249,true,(335267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,185,44],⟨259,true,(163313/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [172,186,24,75,46],⟨127,true,(141031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,179,182,50],⟨126,true,(36207/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,182,30,4,48],⟨236,true,(24943/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,188,40,59],⟨489,true,(69213/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [180,38,24,188,21,37,56],⟨467,true,(116059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,192,48],⟨136,true,(8179/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,187,0,31,54],⟨48,true,(443137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [179,50,75],⟨19,true,(141011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,190,27],⟨129,true,(327031/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [194,21,24],⟨146,true,(302059/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,184,196,31,193],⟨478,true,(162577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,192,195,191,75,4],⟨26,true,(192953/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,192,195,191,23,188,41],⟨469,true,(37327/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,201,9],⟨27,true,(397237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,197],⟨17,true,(114723/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [200,21,26],⟨148,true,(348577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,202],⟨249,true,(83827/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [191,204,24,75,46],⟨127,true,(70657/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,198,201,50],⟨126,true,(72571/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,201,30,4,48],⟨236,true,(99841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,206,40,59],⟨489,true,(138439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [199,38,24,206,21,37,56],⟨467,true,(11607/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,209,48],⟨136,true,(40903/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,205,0,31,54],⟨48,true,(11079/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [198,50,75],⟨19,true,(17699/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,207,27],⟨129,true,(163657/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [211,21,24],⟨146,true,(30207/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,203,213,31,210],⟨478,true,(5081/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,209,212,208,75,4],⟨26,true,(38651/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,209,212,208,23,206,41],⟨469,true,(9333/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,218,9],⟨27,true,(49677/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,214],⟨17,true,(4597/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [217,21,26],⟨148,true,(21787/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,219],⟨249,true,(10479/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [208,221,24,75,46],⟨127,true,(141503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,215,218,50],⟨126,true,(36329/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,218,30,4,48],⟨236,true,(49941/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,223,40,59],⟨489,true,(27689/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [216,38,24,223,21,37,56],⟨467,true,(4643/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,226,48],⟨136,true,(204539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,222,0,31,54],⟨48,true,(110793/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [215,50,75],⟨19,true,(227/1600)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,224,27],⟨129,true,(327503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [228,21,24],⟨146,true,(12083/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,220,230,31,227],⟨478,true,(162599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,226,229,225,75,4],⟨26,true,(12089/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,226,229,225,23,223,41],⟨469,true,(149339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,235,9],⟨27,true,(99379/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,231],⟨17,true,(115023/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [234,21,26],⟨148,true,(348599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,236],⟨249,true,(335339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [225,238,24,75,46],⟨127,true,(141601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,232,235,50],⟨126,true,(145421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,235,30,4,48],⟨236,true,(19981/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,240,40,59],⟨489,true,(8653/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [233,38,24,240,21,37,56],⟨467,true,(116077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,243,48],⟨136,true,(25569/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,239,0,31,54],⟨48,true,(443177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [232,50,75],⟨19,true,(8879/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,241,27],⟨129,true,(327601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [245,21,24],⟨146,true,(302077/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,237,247,31,244],⟨478,true,(162603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,243,246,242,75,4],⟨26,true,(7741/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,243,246,242,23,240,41],⟨469,true,(74673/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,252,9],⟨27,true,(49697/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,248],⟨17,true,(115089/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [251,21,26],⟨148,true,(348603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,253],⟨249,true,(167673/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [242,255,24,75,46],⟨127,true,(4427/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,249,252,50],⟨126,true,(3637/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,252,30,4,48],⟨236,true,(99919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,9⟩)) [28,9,257,4,48],⟨239,true,(359773/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [261,6,189,4,50],⟨235,true,(295799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,257,40,59],⟨489,true,(2769/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [250,38,24,257,21,37,56],⟨467,true,(116079/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,260,48],⟨136,true,(2557/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,256,0,31,54],⟨48,true,(443181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [249,50,75],⟨19,true,(71081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,258,27],⟨129,true,(20479/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [264,21,24],⟨146,true,(302079/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,254,266,31,263],⟨478,true,(81303/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,260,265,259,75,4],⟨26,true,(193583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,260,265,259,23,257,41],⟨469,true,(149349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,271,9],⟨27,true,(39761/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,267],⟨17,true,(115123/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [270,21,26],⟨148,true,(174303/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,272],⟨249,true,(335349/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [259,274,24,75,46],⟨127,true,(70849/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,268,271,50],⟨126,true,(29103/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,271,30,4,48],⟨236,true,(99927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,276,40,59],⟨489,true,(138451/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,279,48],⟨136,true,(40913/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,275,0,31,54],⟨48,true,(443183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [268,50,75],⟨19,true,(5689/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,277,27],⟨129,true,(163849/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,273,282,31,280],⟨478,true,(162607/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,279,281,278,75,4],⟨26,true,(193617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,279,281,278,23,276,41],⟨469,true,(149351/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,286,9],⟨27,true,(39763/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,283],⟨17,true,(23029/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [285,21,26],⟨148,true,(348607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,287],⟨249,true,(335351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [278,289,24,75,46],⟨127,true,(141719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,284,286,50],⟨126,true,(29107/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,286,30,4,48],⟨236,true,(24983/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [31,41,291,40,59],⟨489,true,(34613/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [269,38,24,291,21,37,56],⟨467,true,(1451/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,294,48],⟨136,true,(25571/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,290,0,31,54],⟨48,true,(27699/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [284,50,75],⟨19,true,(142259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,292,27],⟨129,true,(327719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [296,21,24],⟨146,true,(944/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [30,35,296],⟨247,true,(944/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,288,298,31,295],⟨478,true,(10163/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,294,297,293,75,4],⟨26,true,(193637/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,294,297,293,23,291,41],⟨469,true,(149353/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,2,true⟩) [55,30,301,293,55],⟨126,false,(12109/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,304,9],⟨27,true,(198821/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,299],⟨17,true,(230313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [303,21,26],⟨148,true,(5447/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,305],⟨249,true,(335353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [293,308,24,75,46],⟨127,true,(14173/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,300,304,50],⟨126,true,(145547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,304,30,4,48],⟨236,true,(19987/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [310,99,23,5,55],⟨49,true,(267317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,313,48],⟨136,true,(20457/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 0 1 2 3)) [75,40,4,309,0,31,54],⟨48,true,(88637/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [300,50,75],⟨19,true,(3557/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,311,27],⟨129,true,(32773/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [50,38,120,307,316,31,295],⟨478,true,(162609/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,313,315,312,75,4],⟨26,true,(12103/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [54,313,315,312,23,310,41],⟨469,true,(74677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,317],⟨17,true,(28791/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [319,21,26],⟨148,true,(348609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,321],⟨249,true,(167677/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [312,322,24,75,46],⟨127,true,(70869/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,318,320,50],⟨126,true,(72777/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,320,30,4,48],⟨236,true,(3123/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [318,50,75],⟨19,true,(142291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,325,27],⟨129,true,(163869/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,327,315,326,75,4],⟨26,true,(38731/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,328],⟨17,true,(46067/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [326,331,24,75,46],⟨127,true,(141741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [37,75,329,330,50],⟨126,true,(72779/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,6⟩)) [28,330,30,4,48],⟨236,true,(99937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [10,333,39,75,12,16,54],⟨46,true,(184169/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 4)) [75,39,16,12,99,334,48],⟨136,true,(204571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [75,45,9,24,328,35,56],⟨67,true,(121597/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [329,50,75],⟨19,true,(142299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [30,55,333],⟨146,false,(320441/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,332,27],⟨129,true,(327741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [54,334,336,333,75,4],⟨26,true,(193659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,9,false⟩) [55,30,301,333,338,50,52],⟨69,false,(150779/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [58,45,27,24,75,341,9],⟨27,true,(79531/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,44,38,185,75,76,338],⟨17,true,(230341/1000000)⟩⟩]

def recordsRootpmmpmppmpm : Array Endpoint := recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 281

private theorem areaRootpmmpmppmpmSlice0 :
    runArea tableRootpmmpmppmpm (seedRecords seedsRootpmmpmppmpm) ((stepsRootpmmpmppmpm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 20) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice1 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 20) ((stepsRootpmmpmppmpm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 40) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice2 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 40) ((stepsRootpmmpmppmpm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 60) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice3 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 60) ((stepsRootpmmpmppmpm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 80) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice4 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 80) ((stepsRootpmmpmppmpm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 100) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice5 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 100) ((stepsRootpmmpmppmpm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 120) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice6 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 120) ((stepsRootpmmpmppmpm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 140) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice7 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 140) ((stepsRootpmmpmppmpm.drop 140).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 160) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice8 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 160) ((stepsRootpmmpmppmpm.drop 160).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 180) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice9 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 180) ((stepsRootpmmpmppmpm.drop 180).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 200) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice10 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 200) ((stepsRootpmmpmppmpm.drop 200).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 220) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice11 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 220) ((stepsRootpmmpmppmpm.drop 220).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 240) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice12 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 240) ((stepsRootpmmpmppmpm.drop 240).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 260) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice13 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 260) ((stepsRootpmmpmppmpm.drop 260).take 20) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 280) := by decide +kernel

private theorem areaRootpmmpmppmpmSlice14 :
    runArea tableRootpmmpmppmpm (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 280) ((stepsRootpmmpmppmpm.drop 280).take 1) =
      some (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 281) := by decide +kernel

theorem recordsRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : RecordsHold A recordsRootpmmpmppmpm := by
  have hsigns := signsRootpmmpmppmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmppmpm_sound S hp) (ancestorsRootpmmpmppmpm_sound S hp) seedsRootpmmpmppmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 20) :=
    S.run_area hsigns hbase areaRootpmmpmppmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 40) :=
    S.run_area hsigns h0 areaRootpmmpmppmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 60) :=
    S.run_area hsigns h1 areaRootpmmpmppmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 80) :=
    S.run_area hsigns h2 areaRootpmmpmppmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 100) :=
    S.run_area hsigns h3 areaRootpmmpmppmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 120) :=
    S.run_area hsigns h4 areaRootpmmpmppmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 140) :=
    S.run_area hsigns h5 areaRootpmmpmppmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 160) :=
    S.run_area hsigns h6 areaRootpmmpmppmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 180) :=
    S.run_area hsigns h7 areaRootpmmpmppmpmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 200) :=
    S.run_area hsigns h8 areaRootpmmpmppmpmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 220) :=
    S.run_area hsigns h9 areaRootpmmpmppmpmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 240) :=
    S.run_area hsigns h10 areaRootpmmpmppmpmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 260) :=
    S.run_area hsigns h11 areaRootpmmpmppmpmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 280) :=
    S.run_area hsigns h12 areaRootpmmpmppmpmSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmpmppmpm stepsRootpmmpmppmpm 281) :=
    S.run_area hsigns h13 areaRootpmmpmppmpmSlice14
  exact h14

def factorsRootpmmpmppmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,47,262,11,6,0,4,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,4),6,2,4,false⟩,48,30,335,341,5,0,0⟩,[((786439/1000000),[1]),((-879439/1000000),[1,7]),((879439/1000000),[3,7]),((-879439/1000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,4,false⟩,50,189,13,6,5,0,324⟩,[((459813/1000000),[1]),((-879439/1000000),[1,5]),((93/1000),[1,13]),((879439/1000000),[3,5]),((-93/1000),[3,13]),((-879439/1000000),[4]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),5,2,9,false⟩,50,189,13,6,9,0,0⟩,[((-879439/1000000),[1,5]),((552813/1000000),[1,13]),((-879439/1000000),[4,13]),((879439/1000000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,0,2,true⟩,50,38,120,343,0,0,50⟩,[((108057549369/500000000000),[]),((-879439/1000000),[1,9]),((79531/200000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,2,9,false⟩,50,38,120,343,9,0,0⟩,[((-879439/1000000),[1,9]),((786439/1000000),[1,13]),((-879439/1000000),[8,13]),((879439/1000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,4,9,false⟩,50,38,120,343,314,324,0⟩,[((-71521/500000),[1]),((71521/500000),[1,13]),((-879439/1000000),[3,9]),((643397/1000000),[3,13]),((879439/1000000),[8]),((-879439/1000000),[8,13]),((879439/1000000),[9,12]),((-643397/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,6,9),7,2,4,false⟩,342,45,120,337,5,30,324⟩,[((-25543287/1000000000),[]),((274659/1000000),[1]),((71521/500000),[1,7]),((-150779/200000),[1,9]),((121597/500000),[1,13]),((-71521/500000),[3,7]),((150779/200000),[3,9]),((-121597/500000),[3,13]),((71521/500000),[6]),((-150779/200000),[8]),((121597/500000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,54,334,336,333,75,0,4⟩,[((-99937/1000000),[0,1]),((-72779/500000),[1,2]),((439879653/500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,55,30,301,333,75,0,5⟩,[((-93/1000),[0,1]),((-72779/500000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,2,4,false⟩,55,302,21,332,16,0,0⟩,[((944/3125),[0,1]),((-944/3125),[0,3]),((7216998497/12500000000),[1]),((-10992998497/12500000000),[1,9]),((10992998497/12500000000),[3,9]),((-10992998497/12500000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,6,false⟩,339,296,21,24,0,0,301⟩,[((-93/1000),[0,3]),((-273941/500000),[0,6]),((320441/500000),[0,8]),((93/1000),[3,7]),((-93/1000),[6]),((320441/500000),[6,9]),((-320441/500000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),7,1,8,false⟩,57,319,21,26,0,0,323⟩,[((-93/1000),[0,3]),((10291643243/12500000000),[0,8]),((-9129143243/12500000000),[0,10]),((93/1000),[3,11]),((-10291643243/12500000000),[8,11]),((10291643243/12500000000),[9,10]),((-93/1000),[10])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,58,45,27,24,75,341,9⟩,[((-3431643460383579/100000000000000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((45620030881/100000000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.endpoint (2,3,4) true 59,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 29,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 302,[((-944/3125),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,6) true 30,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) false 38,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 189,[((-163313/500000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (2,6,7) true 35,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 36,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 37,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 41,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (1,2,9) true 340,[((-327741/1000000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,3,9) true 19,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 26,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,6,9) true 25,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,3) true 4,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 343,[((-79531/200000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,8) false 71,[((-367/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 11,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,2) false 75,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 344,[((-230341/1000000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 338,[((-142299/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (5,7,9) true 44,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,7,9) false 45,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,6,9,5) [7] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,13]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),51,4⟩,[((-26858147/50000000),[]),((-37819/500000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),56,333⟩,[((-21295097627699/250000000000000),[]),((-18953481/500000000),[0,1]),((-53825519/500000000),[0,6]),((72779/500000),[0,12]),((292599481/500000000),[1,7]),((-136823/250000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),340,306⟩,[((-3968615769/25000000000),[]),((-119251/1000000),[0,1]),((-365109/1000000),[0,6]),((12109/25000),[0,12]),((327741/1000000),[1,7]),((-20849/100000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),25,56⟩,[((-81635255199/500000000000),[]),((-279/1000),[0,1]),((-22899481/500000000),[0,6]),((162399481/500000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((292599481/500000000),[6,13]),((-292599481/500000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,5,2,6) [7] true (.standard 0),(5,6,9),(2,5,9),(2,6,9),true,false,true,(2697/5000),63,189⟩,[((-22938964926362067/125000000000000000),[]),((-140460128259/250000000000),[1,5]),((2697/5000),[1,7]),((5610128259/250000000000),[1,13]),((-106387/500000),[4,7]),((-87266628259/250000000000),[4,13]),((106387/500000),[5,6]),((87266628259/250000000000),[5,12]),((163313/500000),[6,13]),((-163313/500000),[7,12])]⟩]

def polynomialsRootpmmpmppmpm : List Polynomial := factorsRootpmmpmppmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : ∀ p ∈ polynomialsRootpmmpmppmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmppmpm_sound S hp) (signsRootpmmpmppmpm_sound S hp) (recordsRootpmmpmppmpm_sound S hp)
  decide +kernel

def midRootpmmpmppmpm : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(509763/1000000)),((105749/1000000),(355469/1000000)),((124199/250000),(19661/25000)),((44149/200000),(304901/500000)),((241161/1000000),(29113/50000)),((105863/250000),(383001/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmppmpm : Box := [((837697/1000000),(841431/1000000)),((823843/1000000),(423429/500000)),((837697/1000000),(844237/1000000)),((104171/125000),(423429/500000)),((118119/500000),(55343/125000)),((109817/1000000),(291079/1000000)),((724863/1000000),(94663/125000)),((131889/500000),(169201/500000)),((7051/20000),(434151/1000000)),((615581/1000000),(182127/250000)),((990181/1000000),1),((144477/1000000),(7973/25000)),((130183/500000),(4279/15625)),((498707/500000),1)]

def cutsRootpmmpmppmpm : List Cut := [
   ⟨31,1,true,(197213/250000)⟩,
   ⟨31,2,true,(789139/1000000)⟩,
   ⟨37,0,true,(789139/1000000)⟩,
   ⟨35,11,false,(512759/1000000)⟩,
   ⟨39,12,true,(161747/1000000)⟩,
   ⟨17,10,true,(919943/1000000)⟩,
   ⟨17,11,false,(43931/100000)⟩,
   ⟨14,3,true,(644449/1000000)⟩,
   ⟨26,12,true,(7213/40000)⟩,
   ⟨27,13,true,(909341/1000000)⟩,
   ⟨28,0,false,(34679/40000)⟩,
   ⟨28,12,false,(54799/125000)⟩,
   ⟨28,13,true,(234531/250000)⟩,
   ⟨30,7,false,(53099/100000)⟩,
   ⟨30,12,true,(39821/200000)⟩,
   ⟨32,9,true,(56521/125000)⟩,
   ⟨38,8,true,(265683/1000000)⟩,
   ⟨24,6,true,(554181/1000000)⟩,
   ⟨40,8,true,(310117/1000000)⟩,
   ⟨29,9,true,(457693/1000000)⟩,
   ⟨18,8,false,(7217/12500)⟩,
   ⟨21,4,false,(506173/1000000)⟩,
   ⟨43,2,false,(34679/40000)⟩,
   ⟨42,1,false,(34679/40000)⟩,
   ⟨45,2,true,(824981/1000000)⟩,
   ⟨45,10,true,(47807/50000)⟩,
   ⟨46,6,true,(564667/1000000)⟩,
   ⟨47,6,true,(118529/200000)⟩,
   ⟨48,6,true,(596049/1000000)⟩,
   ⟨15,0,true,(824981/1000000)⟩,
   ⟨16,3,false,(34679/40000)⟩,
   ⟨1,6,false,(387647/500000)⟩,
   ⟨2,4,false,(62457/125000)⟩,
   ⟨4,9,false,(95461/125000)⟩,
   ⟨6,9,false,(1829/2500)⟩,
   ⟨7,8,false,(286137/500000)⟩,
   ⟨8,7,true,(230209/1000000)⟩,
   ⟨9,7,true,(252753/1000000)⟩,
   ⟨10,8,false,(569177/1000000)⟩,
   ⟨12,9,true,(471359/1000000)⟩,
   ⟨13,9,true,(31107/62500)⟩,
   ⟨33,11,true,(107269/1000000)⟩,
   ⟨31,1,true,(200121/250000)⟩,
   ⟨17,11,false,(400847/1000000)⟩,
   ⟨14,3,true,(657303/1000000)⟩,
   ⟨26,12,true,(106671/500000)⟩,
   ⟨25,12,false,(191317/500000)⟩,
   ⟨27,13,true,(945183/1000000)⟩,
   ⟨28,0,false,(857719/1000000)⟩,
   ⟨28,3,true,(93089/125000)⟩,
   ⟨28,12,false,(67121/200000)⟩,
   ⟨28,13,true,(487659/500000)⟩,
   ⟨34,5,true,(107269/1000000)⟩,
   ⟨30,7,false,(79593/200000)⟩,
   ⟨30,12,true,(6261/25000)⟩,
   ⟨24,6,true,(671399/1000000)⟩,
   ⟨20,8,false,(254753/500000)⟩,
   ⟨36,4,true,(230997/1000000)⟩,
   ⟨36,5,false,(34019/100000)⟩,
   ⟨40,8,true,(13747/40000)⟩,
   ⟨19,6,false,(30959/40000)⟩,
   ⟨29,9,true,(269897/500000)⟩,
   ⟨21,4,false,(9667/20000)⟩,
   ⟨43,2,false,(857719/1000000)⟩,
   ⟨42,1,false,(857719/1000000)⟩,
   ⟨45,2,true,(2599/3125)⟩,
   ⟨45,10,true,(972479/1000000)⟩,
   ⟨48,6,true,(340109/500000)⟩,
   ⟨15,0,true,(2599/3125)⟩,
   ⟨16,3,false,(857719/1000000)⟩,
   ⟨0,5,false,(332049/1000000)⟩,
   ⟨1,6,false,(95877/125000)⟩,
   ⟨3,4,false,(241577/500000)⟩,
   ⟨5,8,false,(242591/500000)⟩,
   ⟨9,7,true,(253461/1000000)⟩,
   ⟨12,9,true,(8624/15625)⟩,
   ⟨33,11,true,(108427/1000000)⟩,
   ⟨31,1,true,(404561/500000)⟩,
   ⟨17,11,false,(370497/1000000)⟩,
   ⟨25,2,false,(852641/1000000)⟩,
   ⟨25,3,true,(7691/10000)⟩,
   ⟨25,12,false,(20379/62500)⟩,
   ⟨28,0,false,(423429/500000)⟩,
   ⟨28,3,true,(802959/1000000)⟩,
   ⟨28,12,false,(763/2500)⟩,
   ⟨28,13,true,(989253/1000000)⟩,
   ⟨34,5,true,(108427/1000000)⟩,
   ⟨23,6,false,(381569/500000)⟩,
   ⟨23,11,true,(132169/1000000)⟩,
   ⟨30,7,false,(169201/500000)⟩,
   ⟨30,12,true,(130183/500000)⟩,
   ⟨24,6,true,(357707/500000)⟩,
   ⟨20,8,false,(114941/250000)⟩,
   ⟨36,4,true,(118119/500000)⟩,
   ⟨36,5,false,(318957/1000000)⟩,
   ⟨40,8,true,(7051/20000)⟩,
   ⟨29,9,true,(2983/5000)⟩,
   ⟨21,4,false,(235593/500000)⟩,
   ⟨22,7,true,(131889/500000)⟩,
   ⟨22,8,false,(28327/62500)⟩,
   ⟨41,8,false,(443853/1000000)⟩,
   ⟨41,9,false,(182127/250000)⟩,
   ⟨43,2,false,(423429/500000)⟩,
   ⟨42,1,false,(423429/500000)⟩,
   ⟨45,1,true,(823843/1000000)⟩,
   ⟨45,2,true,(837697/1000000)⟩,
   ⟨45,10,true,(990181/1000000)⟩,
   ⟨45,11,true,(144477/1000000)⟩,
   ⟨48,6,true,(724863/1000000)⟩,
   ⟨44,4,false,(449017/1000000)⟩,
   ⟨49,4,false,(55343/125000)⟩,
   ⟨15,0,true,(837697/1000000)⟩,
   ⟨16,3,false,(423429/500000)⟩,
   ⟨0,5,false,(291079/1000000)⟩,
   ⟨1,6,false,(94663/125000)⟩,
   ⟨5,8,false,(434151/1000000)⟩,
   ⟨11,9,true,(3811/6250)⟩,
   ⟨12,9,true,(615581/1000000)⟩,
   ⟨17,11,false,(7973/25000)⟩,
   ⟨25,2,false,(844237/1000000)⟩,
   ⟨25,3,true,(51347/62500)⟩,
   ⟨25,12,false,(283997/1000000)⟩,
   ⟨28,0,false,(841431/1000000)⟩,
   ⟨28,3,true,(104171/125000)⟩,
   ⟨28,12,false,(4279/15625)⟩,
   ⟨28,13,true,(498707/500000)⟩,
   ⟨34,5,true,(109817/1000000)⟩]

theorem midRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : midRootpmmpmppmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmppmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmppmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmppmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : boxRootpmmpmppmpm.Holds x := by
  have hb := midRootpmmpmppmpm_sound S hp
  have hf := factorsRootpmmpmppmpm_sound S hp
  have b0 : Box.Holds [((824981/1000000),(34679/40000)),((197213/250000),(34679/40000)),((824981/1000000),(34679/40000)),((644449/1000000),(34679/40000)),((225913/1000000),(506173/1000000)),((105749/1000000),(355469/1000000)),((596049/1000000),(387647/500000)),((44149/200000),(53099/100000)),((310117/1000000),(7217/12500)),((457693/1000000),(383001/500000)),((47807/50000),1),((105749/1000000),(43931/100000)),((39821/200000),(54799/125000)),((234531/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmppmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((824981/1000000),(857719/1000000)),((200121/250000),(34679/40000)),((824981/1000000),(857719/1000000)),((93089/125000),(34679/40000)),((230997/1000000),(9667/20000)),((107269/1000000),(34019/100000)),((671399/1000000),(30959/40000)),((252753/1000000),(79593/200000)),((13747/40000),(254753/500000)),((269897/500000),(1829/2500)),((47807/50000),1),((107269/1000000),(400847/1000000)),((6261/25000),(67121/200000)),((487659/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmpmppmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((2599/3125),(423429/500000)),((404561/500000),(857719/1000000)),((2599/3125),(852641/1000000)),((802959/1000000),(857719/1000000)),((118119/500000),(241577/500000)),((108427/1000000),(318957/1000000)),((357707/500000),(381569/500000)),((253461/1000000),(169201/500000)),((7051/20000),(114941/250000)),((8624/15625),(1829/2500)),((972479/1000000),1),((132169/1000000),(370497/1000000)),((130183/500000),(763/2500)),((989253/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmpmppmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((837697/1000000),(841431/1000000)),((823843/1000000),(423429/500000)),((837697/1000000),(844237/1000000)),((104171/125000),(423429/500000)),((118119/500000),(55343/125000)),((109817/1000000),(291079/1000000)),((724863/1000000),(94663/125000)),((131889/500000),(169201/500000)),((7051/20000),(434151/1000000)),((615581/1000000),(182127/250000)),((990181/1000000),1),((144477/1000000),(7973/25000)),((130183/500000),(4279/15625)),((498707/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmpmppmpm.drop 96).take 31) (by decide +kernel)
  exact b3

theorem terminalRootpmmpmppmpm_checked : emptyBox polynomialsRootpmmpmppmpm[23]! boxRootpmmpmppmpm = true := by decide +kernel

theorem caseRootpmmpmppmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmpmppmpm) : False :=
  by
  apply emptyBox_sound terminalRootpmmpmppmpm_checked (boxRootpmmpmppmpm_sound S hp)
  apply factorsRootpmmpmppmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmpmppmpm) (n := 23) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
