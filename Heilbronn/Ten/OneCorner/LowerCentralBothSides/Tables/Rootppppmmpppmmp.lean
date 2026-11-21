module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpppmm

/-! Exact signed and affine deductions for rootppppmmpppmmp. -/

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

def pathRootppppmmpppmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (6,8,9) true]

def inputRootppppmmpppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : inputRootppppmmpppmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))) (boxRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppmmp : List SignStep := [
   .box (0,4,6) false (114811043/1562500000),
   .box (0,5,9) true (79681293129/1000000000000),
   .box (0,6,9) true (-1577951261/7812500000),
   .box (0,7,9) true (-31569762781/500000000000),
   .box (1,4,5) false (2419091627/250000000000),
   .box (2,3,5) true (-1460267487/250000000000),
   .box (3,5,9) false (-2439748959/50000000000),
   .box (3,6,9) false (12768757197/200000000000),
   .box (4,5,8) true (721382017/500000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (1,6,3) true⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (6,7,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,5,7,9⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpppmmp : List SFact := conclusions (initial ++ pathRootppppmmpppmmp) traceRootppppmmpppmmp

theorem signsRootppppmmpppmmp_checked :
    replaySigns inputRootppppmmpppmmp (initial ++ pathRootppppmmpppmmp) traceRootppppmmpppmmp = some tableRootppppmmpppmmp := by decide +kernel

theorem signsRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : AllHold (SFact.Holds V) tableRootppppmmpppmmp :=
  S.stage_signs hp (inputRootppppmmpppmmp_sound S hp) signsRootppppmmpppmmp_checked

def seedsRootppppmmpppmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨67,true,(16743/125000)⟩ 2,(16743/125000)),
   (.ancestor ⟨79,true,(31069/100000)⟩ 3,(31069/100000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(4977578093/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨127,true,(103043/500000)⟩ 4,(103043/500000)),
   (.ancestor ⟨129,true,(57867/500000)⟩ 5,(57867/500000)),
   (.floor (1,3,4) true,(120240395437/1000000000000)),
   (.ancestor ⟨135,true,(3423/20000)⟩ 6,(3423/20000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 7,(60101/500000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 8,(121673/1000000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(12619/125000)⟩ 9,(12619/125000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 10,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(26681/200000)⟩ 11,(26681/200000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 12,(297483/1000000)),
   (.ancestor ⟨379,true,(111483/1000000)⟩ 13,(111483/1000000)),
   (.ancestor ⟨389,true,(333241/1000000)⟩ 14,(333241/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.ancestor ⟨469,true,(310961/1000000)⟩ 15,(310961/1000000)),
   (.ancestor ⟨479,true,(124961/1000000)⟩ 16,(124961/1000000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨17,false,(147387/250000)⟩ 17,(147387/250000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(3196047113/12500000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,7,8) false .box,(749835304423/1000000000000)),
   (.ancestor ⟨79,false,(612459/1000000)⟩ 18,(612459/1000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨127,false,(6347/12500)⟩ 19,(6347/12500)),
   (.cap (1,2,8) true .box,(5739390571/7812500000)),
   (.cap (1,2,9) true .box,(56842779157/100000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 20,(153/500)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(245555229783/500000000000)),
   (.cap (2,3,4) true .box,(601793729529/1000000000000)),
   (.cap (2,3,7) true .box,(280679429127/500000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,8) false .box,(37112935641/62500000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨269,false,(466201/1000000)⟩ 21,(466201/1000000)),
   (.cap (2,7,8) false .box,(6180733603/12500000000)),
   (.cap (2,8,9) true .box,(23382015869/31250000000)),
   (.ancestor ⟨349,false,(7137/20000)⟩ 22,(7137/20000)),
   (.cap (3,5,8) true .box,(17157557071/25000000000))]

def ancestorsRootppppmmpppmmp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨67,true,(16743/125000)⟩,
   ⟨79,true,(31069/100000)⟩,
   ⟨127,true,(103043/500000)⟩,
   ⟨129,true,(57867/500000)⟩,
   ⟨135,true,(3423/20000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨167,true,(12619/125000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨269,true,(26681/200000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨379,true,(111483/1000000)⟩,
   ⟨389,true,(333241/1000000)⟩,
   ⟨469,true,(310961/1000000)⟩,
   ⟨479,true,(124961/1000000)⟩,
   ⟨17,false,(147387/250000)⟩,
   ⟨79,false,(612459/1000000)⟩,
   ⟨127,false,(6347/12500)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨269,false,(466201/1000000)⟩,
   ⟨349,false,(7137/20000)⟩]

theorem seedsRootppppmmpppmmp_checked :
    (seedsRootppppmmpppmmp.all (fun (b,v) => b.check inputRootppppmmpppmmp tableRootppppmmpppmmp ancestorsRootppppmmpppmmp v)) = true := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue2 :
    recordAt recordsRootppppmmpppmm 12 = (⟨67,true,(16743/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue3 :
    recordAt recordsRootppppmmpppmm 151 = (⟨79,true,(31069/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue4 :
    recordAt recordsRootppppmmpppmm 159 = (⟨127,true,(103043/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue5 :
    recordAt recordsRootppppmmpppmm 135 = (⟨129,true,(57867/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue6 :
    recordAt recordsRootppppmmpppmm 78 = (⟨135,true,(3423/20000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue7 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue8 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue9 :
    recordAt recordsRootppppmmpppmm 139 = (⟨167,true,(12619/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue10 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue11 :
    recordAt recordsRootppppmmpppmm 161 = (⟨269,true,(26681/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue12 :
    recordAt recordsRootppppmmpppmm 38 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue13 :
    recordAt recordsRootppppmmpppmm 40 = (⟨379,true,(111483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue14 :
    recordAt recordsRootppppmmpppmm 153 = (⟨389,true,(333241/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue15 :
    recordAt recordsRootppppmmpppmm 154 = (⟨469,true,(310961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue16 :
    recordAt recordsRootppppmmpppmm 143 = (⟨479,true,(124961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue17 :
    recordAt recordsRootppppmmpppmm 50 = (⟨17,false,(147387/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue18 :
    recordAt recordsRootppppmmpppmm 70 = (⟨79,false,(612459/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue19 :
    recordAt recordsRootppppmmpppmm 55 = (⟨127,false,(6347/12500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue20 :
    recordAt recordsRootppppmmpppmm 56 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue21 :
    recordAt recordsRootppppmmpppmm 61 = (⟨269,false,(466201/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmpValue22 :
    recordAt recordsRootppppmmpppmm 62 = (⟨349,false,(7137/20000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : RecordsHold A ancestorsRootppppmmpppmmp := by
  intro i hi
  have h : i < 23 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 135)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 141)
  · change (⟨67,true,(16743/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue2 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 12)
  · change (⟨79,true,(31069/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue3 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 151)
  · change (⟨127,true,(103043/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue4 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 159)
  · change (⟨129,true,(57867/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue5 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 135)
  · change (⟨135,true,(3423/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue6 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 78)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 133)
  · change (⟨167,true,(12619/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue9 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 139)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 134)
  · change (⟨269,true,(26681/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue11 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 161)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue12 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 38)
  · change (⟨379,true,(111483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue13 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 40)
  · change (⟨389,true,(333241/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue14 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 153)
  · change (⟨469,true,(310961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue15 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 154)
  · change (⟨479,true,(124961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue16 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 143)
  · change (⟨17,false,(147387/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue17 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 50)
  · change (⟨79,false,(612459/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue18 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 70)
  · change (⟨127,false,(6347/12500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue19 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 55)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue20 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 56)
  · change (⟨269,false,(466201/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue21 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 61)
  · change (⟨349,false,(7137/20000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmpValue22 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmp) (by decide +kernel) hp)) 62)

def stepsRootppppmmpppmmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [78,36,52],⟨268,false,(308459/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [37,38,54],⟨289,true,(63881/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [32,18,36,15,73],⟨126,true,(37279/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [39,23,55,15,83,22,70],⟨279,true,(41273/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [56,17,6,2,14,29,85],⟨579,true,(15979/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [73,43,36,32,34,85],⟨269,true,(5693/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [74,45,87,32,65,23],⟨136,false,(625047/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [74,45,87,32,74],⟨369,false,(621359/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,45,87,32,76,80],⟨469,false,(310239/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,3,false⟩) [74,46,85,33,65,23],⟨137,false,(384559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,3,4,false⟩) [78,52,37,36,31,40,41],⟨346,true,(98183/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [89,53,46,43,15,84,19],⟨127,true,(208273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [90,53,51,48,41,44,47],⟨378,true,(8063/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,86],⟨79,true,(39229/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [37,87,54],⟨289,true,(13133/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [94,46,55],⟨389,true,(333491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [32,93,36,15,73],⟨126,true,(149479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [39,23,55,15,96,22,70],⟨279,true,(166163/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [56,17,6,2,95,29,99],⟨579,true,(64169/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [64,100,12,11,57,91,23],⟨135,false,(26109/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [88,43,28,22,26,42,50],⟨479,true,(12543/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [73,43,36,32,34,99],⟨269,true,(71251/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [74,45,103,32,65,23],⟨136,false,(312433/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [74,45,103,32,74],⟨369,false,(310591/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,45,103,32,76,80],⟨469,false,(620391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,3,false⟩) [74,46,99,33,65,23],⟨137,false,(383459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [105,53,46,43,15,98,19],⟨127,true,(41673/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [106,53,102,48,5,7,9],⟨27,true,(92021/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [106,53,102,48,41,44,97],⟨378,true,(2581/20000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,100],⟨79,true,(157169/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [37,103,54],⟨289,true,(164251/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [110,46,55],⟨389,true,(333533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [102,48,53],⟨469,true,(31143/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [15,27,17,23,101],⟨129,true,(116007/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [32,108,36,15,73],⟨126,true,(74747/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [39,23,55,15,112,22,70],⟨279,true,(33237/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [15,53,23,36,115,43,74],⟨167,true,(100981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [15,55,23,39,115,110,74],⟨178,true,(131961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,22,118],⟨136,true,(286981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [56,17,6,2,111,29,117],⟨579,true,(64201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [64,121,12,11,57,107,23],⟨135,false,(326279/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,8,false⟩) [64,121,12,11,59,119,30],⟨158,false,(574083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,2,8,false⟩) [64,121,12,11,8,39,112],⟨258,true,(157003/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,9,false⟩) [65,32,120,116,4,61,62],⟨69,false,(408701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,5,8,true⟩) [65,33,22,108,123,124,81],⟨578,false,(17549/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [104,43,118,22,26,42,114],⟨479,true,(125509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,2,9,true⟩) [73,43,36,32,34,117],⟨269,true,(71253/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [74,45,128,32,65,23],⟨136,false,(312431/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,9,true⟩) [74,45,128,32,74],⟨369,false,(310589/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,4,9,true⟩) [74,45,128,32,76,80],⟨469,false,(620389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,3,false⟩) [74,46,117,33,65,23],⟨137,false,(383437/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [74,46,117,33,17,21,27],⟨157,true,(338/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,9,false⟩) [74,46,117,33,68,71],⟨179,false,(368307/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [130,53,46,43,15,116,115],⟨127,true,(208551/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [131,53,127,48,41,44,113],⟨378,true,(129057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [133,2,11],⟨17,true,(3677/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,121],⟨79,true,(157201/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,8,9) 6)) [37,128,54],⟨289,true,(164253/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 7)) [136,46,55],⟨389,true,(16677/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [127,48,53],⟨469,true,(311509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [15,27,17,23,122],⟨129,true,(29009/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [32,135,36,15,73],⟨126,true,(5981/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [15,53,23,36,142,43,74],⟨167,true,(12623/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 8 1 2 3 9)) [15,55,23,39,142,136,74],⟨178,true,(65983/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,22,144],⟨136,true,(35873/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [56,17,6,2,138,29,117],⟨579,true,(12841/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [64,147,12,11,57,132,23],⟨135,false,(326277/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [65,32,146,143,56,57],⟨16,false,(752161/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [65,33,22,135,142,74],⟨279,false,(457643/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [129,43,144,22,26,42,141],⟨479,true,(125521/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [130,53,46,43,15,143,142],⟨127,true,(3259/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,8,true⟩) [131,53,151,48,41,44,140],⟨378,true,(64529/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,147],⟨79,true,(31441/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [153,22,145],⟨138,true,(44253/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [151,48,53],⟨469,true,(311521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [15,27,17,23,148],⟨129,true,(116037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [32,152,36,15,73],⟨126,true,(149529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [39,3,145,8,63],⟨128,true,(83349/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [15,53,23,36,157,43,74],⟨167,true,(20197/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,22,160],⟨136,true,(57397/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [48,25,160],⟨146,true,(57397/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [56,17,6,2,154,29,117],⟨579,true,(128411/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [65,32,161,158,65],⟨126,false,(19991/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [129,43,160,22,26,42,156],⟨479,true,(125523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,4,true⟩) [76,165,117,35,76],⟨247,false,(241011/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [130,53,46,43,15,158,157],⟨127,true,(208577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,163],⟨79,true,(314411/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [35,117,165],⟨249,true,(96177/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,4,8,9⟩)) [35,55,39,165,150],⟨478,true,(95423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [170,25,145],⟨148,true,(320389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,7,8,9))) [170,165,55],⟨489,true,(156973/500000)⟩⟩,
   ⟨.support (.pentagon (2,8,3,4,7) true) [39,166],⟨248,true,(147539/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,9,true⟩) [73,43,36,32,9,10,168],⟨69,true,(46053/125000)⟩⟩]

def recordsRootppppmmpppmmp : Array Endpoint := recordsThrough seedsRootppppmmpppmmp stepsRootppppmmpppmmp 93

theorem recordsRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : RecordsHold A recordsRootppppmmpppmmp := by
  have hsigns := signsRootppppmmpppmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppmmp_sound S hp) (ancestorsRootppppmmpppmmp_sound S hp) seedsRootppppmmpppmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppmmp stepsRootppppmmpppmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpppmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpppmmp stepsRootppppmmpppmmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpppmmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpppmmp stepsRootppppmmpppmmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpppmmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpppmmp stepsRootppppmmpppmmp 93) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpppmmp.drop 72).take 21) (by decide +kernel)
  exact h3

def factorsRootppppmmpppmmp : List PhysicalFactor := [
   ⟨.quadArea (0,6,7,9) true (.original (.scalar 125)) [5] 13 174 168 53,[((-29240223/1000000000),[]),((408701/500000),[6,9]),((-28839/62500),[6,13]),((-408701/500000),[7,8]),((28839/62500),[7,12]),((28839/62500),[8,13]),((-28839/62500),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,2,4,false⟩,58,133,2,11,5,35,16⟩,[((-6867771/250000000),[]),((93/1000),[0,1]),((-93/1000),[0,3]),((73847/250000),[1]),((-147387/250000),[1,5]),((93/1000),[1,9]),((147387/250000),[3,5]),((-93/1000),[3,9]),((-147387/250000),[4]),((93/1000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,1,3,true⟩,65,33,22,167,0,15,0⟩,[((196689895383/250000000000),[0]),((93/1000),[0,1]),((-219939895383/250000000000),[0,8]),((-93/1000),[1,2]),((219939895383/250000000000),[2,8]),((-219939895383/250000000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,73,43,36,32,0,1,137⟩,[((-39389060726433/500000000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((280679429127/500000000000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.endpoint (2,6,8) false 82,[((308459/1000000),[]),(1,[1,7]),((-1),[1,11]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 77,[((466201/1000000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (1,3,7) false 132,[((383437/1000000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 33,[((-279/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,9) true 34,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 32,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 169,[((-96177/250000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,8) false 39,[((-279/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,6,7) true 36,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 37,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,7) true 40,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,9) true 42,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (4,6,7) false 48,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,8) true 49,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,5) false 17,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 22,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 155,[((-44253/125000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 161,[((-57397/200000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,8) false 171,[((-320389/1000000),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,5) false 24,[((-121673/1000000),[]),(1,[0,3]),((-1),[0,4]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (1,7,9) true 29,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,8,9) true 30,[((-121583/1000000),[]),((-1),[0,10]),(1,[0,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.endpoint (1,5,7) true 133,[((-338/3125),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,5,9) true 27,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 7,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,7) false 137,[((-3677/12500),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,7,9) true 168,[((-314411/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) false 11,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 12,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (7,8,9) false 55,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,8) false 52,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 53,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) true 54,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (8,7,9,1,2) true false (.original (.scalar 78)),[((-6180733603/12500000000),[0,1]),((1023/1000),[0,8]),((-6606766397/12500000000),[0,10]),((1023/1000),[1,9]),((-6606766397/12500000000),[1,11])]⟩,
   ⟨.pentagon (6,7,9,1,2) true true (.original (.scalar 164)),[((-1023/1000),[0,6]),((1023/1000),[0,8]),((-20929/40000),[1,7]),((20929/40000),[1,9]),((19991/40000),[6,9]),((-19991/40000),[7,8])]⟩,
   ⟨.pentagon (8,7,9,1,5) true false (.original (.scalar 126)),[((-17549/31250),[0,4]),((1023/1000),[0,8]),((-57679/125000),[0,10]),((1023/1000),[4,9]),((-57679/125000),[4,11]),((-1023/1000),[5,8]),((57679/125000),[5,10])]⟩,
   ⟨.pentagon (6,3,4,9,1) true false (.original (.scalar 129)),[((-1023/1000),[0]),((199069/500000),[0,6]),((312431/500000),[0,12]),((-1023/1000),[2,12]),((-199069/500000),[6,13]),((199069/500000),[7,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (0,3,4,9,1) true false (.original (.scalar 57)),[((-1023/1000),[0]),((10997/12500),[0,12]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (9,1,0,8,7) true false (.original (.scalar 134)),[((1023/1000),[0,8]),((-1023/1000),[0,10]),((-368307/1000000),[8,11]),((-654693/1000000),[8,13]),((368307/1000000),[9,10]),((654693/1000000),[9,12]),((654693/1000000),[10,13]),((-654693/1000000),[11,12])]⟩,
   ⟨.pentagon (6,3,4,1,0) true true (.original (.scalar 149)),[((1023/1000),[0]),((-1023/1000),[0,6]),((752161/1000000),[2,6]),((-752161/1000000),[7])]⟩,
   ⟨.pentagon (9,1,0,6,3) true false (.original (.scalar 71)),[((1023/1000),[0]),((-1023/1000),[0,6]),((245555229783/500000000000),[2,6]),((265944770217/500000000000),[2,12]),((265944770217/500000000000),[6,13]),((-245555229783/500000000000),[7]),((-265944770217/500000000000),[7,12]),((-265944770217/500000000000),[13])]⟩,
   ⟨.relation (.quad (0,2,8,1) [5] false) true,[((-449/1000),[]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,4,9) [5,7] false) true,[((-93/125),[]),(1,[1]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (0,6,7,9) [5] false) true,[((-449/1000),[]),(1,[6,9]),((-1),[7,8]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.quad (2,8,4,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,7,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (4,9,6,8) [7] false) true,[((-449/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10]),((-1),[12])]⟩,
   ⟨.quadSupport (2,7,1,0) false (.original (.scalar 66)) [5] (.opposite [5] [5] 12),[((279/250),[0,1]),((-7603/12500),[1,9])]⟩,
   ⟨.quadSupport (9,1,0,7) false (.original (.scalar 60)) [5] (.opposite [5] [5] 12),[((10753952887/12500000000),[0,8]),((-10753952887/12500000000),[0,12]),((3196047113/12500000000),[8,13]),((-3196047113/12500000000),[9,12])]⟩,
   ⟨.quadSupport (2,8,4,1) false (.original (.scalar 75)) [6,7] (.opposite [7] [7] 12),[((-37112935641/62500000000),[0,1]),((279/250),[0,3]),((-32637064359/62500000000),[0,10]),((279/250),[1]),((-32637064359/62500000000),[1,11])]⟩,
   ⟨.quadSupport (4,1,6,3) true (.original (.scalar 69)) [7] (.opposite [] [7] (149/20)),[((13857/20000),[0]),((-7737/20000),[0,3]),((-153/500),[0,6]),((13857/20000),[2,6]),((7737/20000),[3,7]),((-7737/20000),[6]),((-13857/20000),[7])]⟩,
   ⟨.quadSupport (2,8,4,9) false (.original (.scalar 75)) [6,7] (.opposite [7] [7] 12),[((279/250),[1]),((-32637064359/62500000000),[1,11]),((-37112935641/62500000000),[1,13]),((279/250),[3,13]),((-32637064359/62500000000),[10,13]),((32637064359/62500000000),[11,12]),((-279/250),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,7,1) [6] true (.standard 0),(1,2,8),(2,7,8),(1,2,7),true,false,true,(2697/5000),67,39⟩,[((-1601289969309/7812500000000),[]),((-279/1000),[0,1]),((2697/5000),[0,8]),((-651/2500),[0,10]),((-1525328071/7812500000),[1,9]),((3705015571/7812500000),[1,11]),((-5739390571/7812500000),[8,11]),((5739390571/7812500000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),33,72⟩,[((111099549461409/1000000000000000),[]),((651/2500),[1]),((341393729529/1000000000000),[1,2]),((-601793729529/1000000000000),[1,9]),((-279/1000),[2,3]),((-62393729529/1000000000000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((62393729529/1000000000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,7,2,8) [6] true (.opposite [] [6] (149/20)),(3,7,8),(2,3,7),(2,3,8),true,true,false,(13857/20000),153,73⟩,[((-18111962882136183/250000000000000000),[]),((-35237/62500),[1,2]),((-64529/500000),[1,9]),((13857/20000),[1,11]),((1216570873/500000000000),[2,8]),((280679429127/500000000000),[2,10]),((-65745570873/500000000000),[8,11]),((-1216570873/500000000000),[9]),((65745570873/500000000000),[9,10]),((-280679429127/500000000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,8,7,9) [6] true (.standard 0),(2,8,9),(2,7,8),(2,7,9),true,false,true,(2697/5000),79,39⟩,[((-6523582427451/31250000000000),[]),((-6525765869/31250000000),[1,9]),((15244515869/31250000000),[1,11]),((-279/1000),[1,13]),((-23382015869/31250000000),[8,11]),((2697/5000),[8,13]),((23382015869/31250000000),[9,10]),((-2697/5000),[9,12]),((-651/2500),[10,13]),((651/2500),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,8,7) [6] true (.opposite [] [6] (149/20)),(2,7,9),(2,8,9),(7,8,9),true,true,false,(13857/20000),150,139⟩,[((-75169235679/500000000000),[]),((-45543/125000),[1,9]),((457643/1000000),[1,11]),((-93299/1000000),[1,13]),((-13857/20000),[8,11]),((164253/500000),[8,13]),((13857/20000),[9,10]),((-164253/500000),[9,12]),((-235207/1000000),[10,13]),((235207/1000000),[11,12])]⟩]

def polynomialsRootppppmmpppmmp : List Polynomial := factorsRootppppmmpppmmp.map PhysicalFactor.polynomial

theorem factorsRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : ∀ p ∈ polynomialsRootppppmmpppmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpppmmp_sound S hp) (signsRootppppmmpppmmp_sound S hp) (recordsRootppppmmpppmmp_sound S hp)
  decide +kernel

def midRootppppmmpppmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpppmmp : Box := [((528203/1000000),(879277/1000000)),((104617/250000),(876103/1000000)),((462149/1000000),(879277/1000000)),((414637/1000000),(876103/1000000)),((114573/1000000),(264669/500000)),((101999/500000),(599997/1000000)),((454189/1000000),(171459/200000)),((37733/200000),(148073/250000)),((359711/1000000),(174113/250000)),((42833/100000),(786277/1000000)),((734053/1000000),1),((106149/1000000),(525253/1000000)),((105763/1000000),(58113/200000)),((417837/500000),1)]

def cutsRootppppmmpppmmp : List Cut := [
   ⟨12,3,true,(413921/1000000)⟩,
   ⟨22,11,false,(65717/125000)⟩,
   ⟨13,10,true,(363391/500000)⟩,
   ⟨37,8,true,(352897/1000000)⟩,
   ⟨23,7,false,(23711/40000)⟩,
   ⟨68,9,true,(365177/1000000)⟩,
   ⟨70,1,false,(876333/1000000)⟩,
   ⟨71,9,true,(397191/1000000)⟩,
   ⟨72,9,true,(427279/1000000)⟩,
   ⟨8,3,false,(876333/1000000)⟩,
   ⟨1,4,false,(66921/125000)⟩,
   ⟨3,6,true,(18119/40000)⟩,
   ⟨31,11,true,(26531/250000)⟩,
   ⟨12,3,true,(103633/250000)⟩,
   ⟨25,0,false,(879319/1000000)⟩,
   ⟨13,10,true,(72927/100000)⟩,
   ⟨21,9,false,(786627/1000000)⟩,
   ⟨38,5,true,(202449/1000000)⟩,
   ⟨39,4,true,(143/1250)⟩,
   ⟨37,8,true,(179789/500000)⟩,
   ⟨23,7,false,(74089/125000)⟩,
   ⟨46,2,false,(879319/1000000)⟩,
   ⟨56,2,true,(115531/250000)⟩,
   ⟨69,8,false,(696753/1000000)⟩,
   ⟨70,1,false,(876121/1000000)⟩,
   ⟨72,9,true,(85637/200000)⟩,
   ⟨8,3,false,(876121/1000000)⟩,
   ⟨1,4,false,(106029/200000)⟩,
   ⟨2,9,false,(393183/500000)⟩,
   ⟨3,6,true,(227081/500000)⟩,
   ⟨31,11,true,(106149/1000000)⟩,
   ⟨35,12,true,(105763/1000000)⟩,
   ⟨10,12,false,(58113/200000)⟩,
   ⟨12,3,true,(414637/1000000)⟩,
   ⟨22,11,false,(105059/200000)⟩,
   ⟨25,0,false,(879277/1000000)⟩,
   ⟨13,10,true,(29357/40000)⟩,
   ⟨21,9,false,(786307/1000000)⟩,
   ⟨38,5,true,(10189/50000)⟩,
   ⟨39,4,true,(14319/125000)⟩,
   ⟨37,8,true,(359697/1000000)⟩,
   ⟨23,7,false,(592329/1000000)⟩,
   ⟨46,2,false,(879277/1000000)⟩,
   ⟨56,2,true,(462149/1000000)⟩,
   ⟨69,8,false,(174119/250000)⟩,
   ⟨70,1,false,(876103/1000000)⟩,
   ⟨72,9,true,(2677/6250)⟩,
   ⟨8,3,false,(876103/1000000)⟩,
   ⟨1,4,false,(132361/250000)⟩,
   ⟨3,6,true,(454189/1000000)⟩,
   ⟨22,11,false,(525253/1000000)⟩,
   ⟨13,10,true,(45877/62500)⟩,
   ⟨21,9,false,(786277/1000000)⟩,
   ⟨38,5,true,(25497/125000)⟩,
   ⟨39,4,true,(114573/1000000)⟩,
   ⟨37,8,true,(359711/1000000)⟩,
   ⟨23,7,false,(148073/250000)⟩,
   ⟨69,8,false,(174113/250000)⟩,
   ⟨72,9,true,(42833/100000)⟩,
   ⟨1,4,false,(132337/250000)⟩,
   ⟨13,10,true,(734053/1000000)⟩,
   ⟨38,5,true,(101999/500000)⟩,
   ⟨1,4,false,(264669/500000)⟩]

theorem midRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : midRootppppmmpppmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpppmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpppmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpppmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : boxRootppppmmpppmmp.Holds x := by
  have hb := midRootppppmmpppmmp_sound S hp
  have hf := factorsRootppppmmpppmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(879319/1000000)),((104617/250000),(876121/1000000)),((115531/250000),(879319/1000000)),((103633/250000),(876121/1000000)),((143/1250),(106029/200000)),((202449/1000000),(599997/1000000)),((227081/500000),(171459/200000)),((37733/200000),(74089/125000)),((179789/500000),(696753/1000000)),((85637/200000),(393183/500000)),((72927/100000),1),((106149/1000000),(65717/125000)),((105763/1000000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpppmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((528203/1000000),(879277/1000000)),((104617/250000),(876103/1000000)),((462149/1000000),(879277/1000000)),((414637/1000000),(876103/1000000)),((114573/1000000),(264669/500000)),((101999/500000),(599997/1000000)),((454189/1000000),(171459/200000)),((37733/200000),(148073/250000)),((359711/1000000),(174113/250000)),((42833/100000),(786277/1000000)),((734053/1000000),1),((106149/1000000),(525253/1000000)),((105763/1000000),(58113/200000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmpppmmp.drop 32).take 31) (by decide +kernel)
  exact b1

def combinationRootppppmmpppmmp : Combination := ⟨[.coordinate 8 true,.coordinate 13 false,.coordinate 5 false,.coordinate 7 false,.coordinate 10 false,.coordinate 12 false,.physical 46,.coordinate 0 true,.coordinate 4 true,.coordinate 1 true,.coordinate 10 true,.coordinate 11 true,.coordinate 12 true,.coordinate 11 false,.coordinate 0 false,.coordinate 2 false,.coordinate 6 false,.coordinate 8 false,.coordinate 9 false,.coordinate 2 true,.coordinate 3 true,.coordinate 4 false,.coordinate 5 true,.coordinate 6 true,.coordinate 3 false,.coordinate 7 true,.coordinate 1 false,.coordinate 9 true,.physical 44,.coordinate 13 true,.physical 45,.physical 31,.physical 35,.physical 24,.physical 28,.physical 17,.physical 25,.physical 32,.physical 30,.physical 36,.physical 20,.physical 33,.physical 15,.physical 4,.physical 11,.physical 13,.physical 16,.physical 27,.physical 34,.physical 9,.physical 5,.physical 42,.physical 40,.physical 21,.physical 6,.physical 14,.physical 38,.physical 43,.physical 26,.physical 19,.physical 41,.physical 29,.physical 18,.physical 63,.physical 55,.physical 64,.physical 57,.physical 58,.physical 0,.physical 65,.physical 66,.physical 59,.physical 60,.physical 67,.physical 61,.physical 62,.physical 7,.physical 8,.physical 51,.physical 53,.physical 54,.physical 52,.physical 48,.physical 47,.physical 50,.physical 49],
   [(76,[0,1]),
    (3,[1,2]),
    (4,[3,4]),
    (11,[5,6]),
    (58,[1,7,8]),
    (24,[1,4,7]),
    (2,[5,6,7]),
    (137,[6,9,10]),
    (230,[1,9,11]),
    (110,[9,12,13]),
    (35,[9,14,15]),
    (41,[1,9,16]),
    (394,[6,9,17]),
    (38,[6,9,18]),
    (19,[12,14,19]),
    (74,[4,12,19]),
    (144,[0,1,20]),
    (226,[12,18,20]),
    (1,[1,20,21]),
    (163,[1,16,20]),
    (4,[8,11,14]),
    (174,[8,12,14]),
    (745,[12,17,22]),
    (4,[12,13,22]),
    (15,[15,16,22]),
    (3,[16,18,22]),
    (1,[1,11,23]),
    (48,[1,14,23]),
    (118,[1,23,24]),
    (37,[1,4,23]),
    (5,[1,5,23]),
    (4,[25,25,26]),
    (27,[24,25,25]),
    (3,[0,2,25]),
    (4,[0,1,25]),
    (71,[11,24,25]),
    (3,[2,25,26]),
    (9,[15,24,25]),
    (16,[2,24,25]),
    (48,[5,6,25]),
    (26,[0,0,6]),
    (38,[0,4,27]),
    (1000,[0,6,10]),
    (269,[0,1,11]),
    (279,[0,6,11]),
    (273,[0,12,14]),
    (98,[0,1,12]),
    (37,[0,4,14]),
    (4,[0,1,14]),
    (105,[0,14,28]),
    (186,[0,18,26]),
    (5,[0,1,15]),
    (40,[0,15,28]),
    (22,[0,18,24]),
    (142,[0,6,24]),
    (97,[0,1,4]),
    (309,[0,5,6]),
    (15,[0,1,1]),
    (11,[10,27,28]),
    (480,[12,14,27]),
    (97,[4,12,27]),
    (83,[12,27,28]),
    (552,[27,28,29]),
    (12,[4,14,27]),
    (491,[14,27,28]),
    (2,[3,4,27]),
    (27,[3,27,28]),
    (447,[13,27,28]),
    (4,[1,2,10]),
    (436,[6,10,16]),
    (21,[3,10,28]),
    (175,[5,6,10]),
    (31,[11,11,26]),
    (456,[5,11,11]),
    (356,[11,12,14]),
    (247,[11,14,26]),
    (175,[11,15,26]),
    (133,[11,18,24]),
    (16,[11,16,28]),
    (28,[1,4,11]),
    (5,[1,5,11]),
    (5,[3,12,12]),
    (98,[12,12,13]),
    (189,[12,14,24]),
    (585,[2,12,14]),
    (109,[12,14,16]),
    (64,[12,14,30]),
    (208,[12,15,16]),
    (69,[12,15,28]),
    (4,[3,12,18]),
    (10,[3,12,13]),
    (2,[3,12,28]),
    (307,[12,13,18]),
    (21,[5,12,18]),
    (98,[1,4,12]),
    (62,[12,13,13]),
    (299,[14,28,29]),
    (46,[15,28,29]),
    (49,[3,4,29]),
    (366,[4,13,29]),
    (6,[1,28,29]),
    (12,[2,14,26]),
    (16,[14,15,16]),
    (9,[14,15,28]),
    (1,[14,21,24]),
    (42,[2,14,24]),
    (51,[14,16,24]),
    (64,[14,17,30]),
    (205,[13,14,28]),
    (49,[1,5,14]),
    (2,[1,15,26]),
    (3,[2,18,26]),
    (174,[1,13,26]),
    (14,[2,15,24]),
    (271,[15,16,24]),
    (26,[3,15,16]),
    (62,[13,15,16]),
    (56,[13,15,28]),
    (1,[2,18,24]),
    (5,[1,5,24]),
    (6,[3,16,18]),
    (35,[6,16,17]),
    (2,[13,16,18]),
    (2,[6,16,18]),
    (59,[1,13,16]),
    (37,[3,4,5]),
    (453,[3,13,28]),
    (170,[4,17,18]),
    (425,[4,13,18]),
    (38,[1,4,18]),
    (10,[4,18,28]),
    (15,[1,5,18]),
    (48,[5,6,18]),
    (36,[5,18,28]),
    (9,[6,18,28]),
    (5,[1,1,4]),
    (1,[4,6,30]),
    (112,[6,31]),
    (263,[8,32]),
    (205,[1,33]),
    (52,[28,34]),
    (20,[35]),
    (17,[7,35]),
    (273,[0,35]),
    (267,[16,35]),
    (225,[36]),
    (552,[27,36]),
    (175,[10,36]),
    (5,[29,36]),
    (90,[21,36]),
    (38,[2,36]),
    (51,[16,36]),
    (205,[13,36]),
    (15,[6,37]),
    (277,[38]),
    (88,[20,38]),
    (547,[27,38]),
    (4,[13,38]),
    (43,[1,39]),
    (15,[18,40]),
    (34,[6,41]),
    (208,[0,42]),
    (6,[18,42]),
    (79,[1,43]),
    (362,[44]),
    (15,[22,44]),
    (56,[0,44]),
    (173,[10,44]),
    (48,[29,44]),
    (16,[14,44]),
    (2,[24,44]),
    (26,[3,44]),
    (62,[13,44]),
    (59,[5,44]),
    (208,[0,45]),
    (31,[11,45]),
    (565,[14,45]),
    (266,[16,45]),
    (15,[2,46]),
    (1,[16,46]),
    (2,[30,46]),
    (12,[11,47]),
    (216,[24,47]),
    (547,[2,47]),
    (58,[16,47]),
    (66,[30,47]),
    (38,[6,48]),
    (36,[4,49]),
    (24,[4,50]),
    (3,[9,51]),
    (48,[6,51]),
    (105,[52]),
    (553,[7,52]),
    (98,[9,52]),
    (52,[20,52]),
    (58,[23,52]),
    (86,[27,52]),
    (394,[11,52]),
    (98,[12,52]),
    (10,[3,52]),
    (1,[53]),
    (39,[20,53]),
    (15,[22,53]),
    (93,[23,53]),
    (2,[25,53]),
    (26,[0,53]),
    (964,[10,53]),
    (279,[11,53]),
    (43,[29,53]),
    (321,[26,53]),
    (582,[5,53]),
    (36,[30,53]),
    (52,[28,54]),
    (519,[55]),
    (1,[9,55]),
    (60,[19,55]),
    (36,[20,55]),
    (12,[22,55]),
    (414,[10,55]),
    (126,[29,55]),
    (21,[3,55]),
    (1,[17,55]),
    (514,[13,55]),
    (98,[5,55]),
    (745,[12,56]),
    (480,[29,56]),
    (532,[14,56]),
    (14,[18,57]),
    (16,[28,57]),
    (38,[1,58]),
    (35,[12,59]),
    (452,[60]),
    (266,[9,60]),
    (138,[29,60]),
    (98,[5,60]),
    (58,[1,61]),
    (50,[7,62]),
    (39,[9,62]),
    (9,[19,62]),
    (16,[22,62]),
    (27,[3,62]),
    (1,[17,62]),
    (524,[13,62]),
    (10,[1,63]),
    (1,[6,64]),
    (50,[1,65]),
    (46,[6,66]),
    (2,[1,67]),
    (209,[4,68]),
    (41,[28,68]),
    (101,[1,69]),
    (96,[4,70]),
    (82,[12,71]),
    (56,[13,71]),
    (135,[12,72]),
    (21,[17,72]),
    (10,[1,73]),
    (86,[18,74]),
    (5,[12,75]),
    (12,[18,76]),
    (59,[5,76]),
    (28,[15,77]),
    (4,[2,77]),
    (50,[3,77]),
    (8,[28,78]),
    (138,[4,79]),
    (189,[4,80]),
    (84,[28,81]),
    (71,[4,82]),
    (2,[28,82]),
    (506,[1,83]),
    (5,[28,84]),
    (9,[1,85])]⟩

theorem terminalRootppppmmpppmmp_checked : combinationRootppppmmpppmmp.check polynomialsRootppppmmpppmmp boxRootppppmmpppmmp = true := by decide +kernel

theorem caseRootppppmmpppmmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmp) : False :=
  Combination.false_of_check (boxRootppppmmpppmmp_sound S hp) (factorsRootppppmmpppmmp_sound S hp) terminalRootppppmmpppmmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
