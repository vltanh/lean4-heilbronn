module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpppmm

/-! Exact signed and affine deductions for rootppppmmpppmmm. -/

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

def pathRootppppmmpppmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (6,8,9) false]

def inputRootppppmmpppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : inputRootppppmmpppmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpppmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))) (boxRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpppmmm : List SignStep := [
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
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (3,5,7) false⟩ true (17157557071/25000000000) .box,
   .plucker ⟨3,0,1,5,7⟩ (Bracket.fact (3,0,7) false),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false)]

def tableRootppppmmpppmmm : List SFact := conclusions (initial ++ pathRootppppmmpppmmm) traceRootppppmmpppmmm

theorem signsRootppppmmpppmmm_checked :
    replaySigns inputRootppppmmpppmmm (initial ++ pathRootppppmmpppmmm) traceRootppppmmpppmmm = some tableRootppppmmpppmmm := by decide +kernel

theorem signsRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : AllHold (SFact.Holds V) tableRootppppmmpppmmm :=
  S.stage_signs hp (inputRootppppmmpppmmm_sound S hp) signsRootppppmmpppmmm_checked

def seedsRootppppmmpppmmm : List (Seed × ℚ) := [
   (.cost (0,1,3) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.cost (0,3,9) true [5,7],(347/500)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 2,(7339/40000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨79,true,(31069/100000)⟩ 3,(31069/100000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.floor (1,3,4) true,(120240395437/1000000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [6,7],(347/500)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(107847/1000000)⟩ 5,(107847/1000000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 6,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(12619/125000)⟩ 7,(12619/125000)),
   (.ancestor ⟨169,true,(100997/1000000)⟩ 8,(100997/1000000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 9,(60101/500000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨278,true,(21009/200000)⟩ 10,(21009/200000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 11,(18341/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨369,true,(297483/1000000)⟩ 12,(297483/1000000)),
   (.cost (3,8,9) false [6,7],(347/500)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨469,true,(310961/1000000)⟩ 13,(310961/1000000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨16,false,(150433/200000)⟩ 14,(150433/200000)),
   (.ancestor ⟨17,false,(147387/250000)⟩ 15,(147387/250000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.ancestor ⟨79,false,(612459/1000000)⟩ 16,(612459/1000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 17,(153/500)),
   (.ancestor ⟨135,false,(654261/1000000)⟩ 18,(654261/1000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,3,9) true .box,(245555229783/500000000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (3,5,8) true .box,(17157557071/25000000000)),
   (.cap (3,7,8) true .box,(50374660627/100000000000)),
   (.cap (3,8,9) false .box,(363380186887/500000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmmpppmmm : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨79,true,(31069/100000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(107847/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨167,true,(12619/125000)⟩,
   ⟨169,true,(100997/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨278,true,(21009/200000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨369,true,(297483/1000000)⟩,
   ⟨469,true,(310961/1000000)⟩,
   ⟨16,false,(150433/200000)⟩,
   ⟨17,false,(147387/250000)⟩,
   ⟨79,false,(612459/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨135,false,(654261/1000000)⟩]

theorem seedsRootppppmmpppmmm_checked :
    (seedsRootppppmmpppmmm.all (fun (b,v) => b.check inputRootppppmmpppmmm tableRootppppmmpppmmm ancestorsRootppppmmpppmmm v)) = true := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue2 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue3 :
    recordAt recordsRootppppmmpppmm 151 = (⟨79,true,(31069/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue5 :
    recordAt recordsRootppppmmpppmm 87 = (⟨157,true,(107847/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue6 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue7 :
    recordAt recordsRootppppmmpppmm 139 = (⟨167,true,(12619/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue8 :
    recordAt recordsRootppppmmpppmm 144 = (⟨169,true,(100997/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue9 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue10 :
    recordAt recordsRootppppmmpppmm 109 = (⟨278,true,(21009/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue11 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue12 :
    recordAt recordsRootppppmmpppmm 38 = (⟨369,true,(297483/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue13 :
    recordAt recordsRootppppmmpppmm 154 = (⟨469,true,(310961/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue14 :
    recordAt recordsRootppppmmpppmm 102 = (⟨16,false,(150433/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue15 :
    recordAt recordsRootppppmmpppmm 50 = (⟨17,false,(147387/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue16 :
    recordAt recordsRootppppmmpppmm 70 = (⟨79,false,(612459/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue17 :
    recordAt recordsRootppppmmpppmm 56 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpppmmmValue18 :
    recordAt recordsRootppppmmpppmm 142 = (⟨135,false,(654261/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : RecordsHold A ancestorsRootppppmmpppmmm := by
  intro i hi
  have h : i < 19 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 135)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 123)
  · change (⟨79,true,(31069/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue3 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 151)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(107847/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue5 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 87)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 131)
  · change (⟨167,true,(12619/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue7 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 139)
  · change (⟨169,true,(100997/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue8 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 144)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 136)
  · change (⟨278,true,(21009/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue10 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 109)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 127)
  · change (⟨369,true,(297483/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue12 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 38)
  · change (⟨469,true,(310961/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue13 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 154)
  · change (⟨16,false,(150433/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue14 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 102)
  · change (⟨17,false,(147387/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue15 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 50)
  · change (⟨79,false,(612459/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue16 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 70)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue17 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 56)
  · change (⟨135,false,(654261/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpppmmmValue18 ▸ (S.area_record (recordsRootppppmmpppmm_sound S (scope_sound (earlier := pathRootppppmmpppmm) (later := pathRootppppmmpppmmm) (by decide +kernel) hp)) 142)

def stepsRootppppmmpppmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,23],⟨135,true,(293847/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,8,9) 6)) [73,45,51],⟨369,false,(540761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [10,1,0,13,55],⟨35,true,(124147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,8,9⟩)) [20,3,21,2,53],⟨189,true,(25713/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [43,0,19,77,65],⟨37,true,(23259/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,7,8⟩)) [31,20,32,19,62],⟨378,true,(1437/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,8,9⟩)) [73,64,41,21,20],⟨349,false,(152169/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,7,8,9⟩)) [80,21,47,19,66],⟨379,true,(29773/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,8,9⟩)) [32,46,30,47,69],⟨368,true,(107633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,7,8,9⟩)) [31,47,32,82,69],⟨378,true,(119473/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,3⟩)) [32,2,20,7,59],⟨128,true,(131931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,3,6,9⟩)) [83,78,20,51,73],⟨168,true,(13481/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,3,6,7,8⟩)) [82,51,47,50,76],⟨789,true,(27967/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 3 6 8 9)) [83,8,51,4,46,7,73],⟨26,true,(64643/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 2 3 8 9)) [32,14,47,6,39,77,69],⟨58,true,(53349/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [38,21,87,16,39,19,66],⟨279,true,(159323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 7 8 9)) [87,30,47,36,82,37,72],⟨269,true,(87963/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 7 8)) [19,51,84,27,20,50,76],⟨178,true,(7199/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [30,88,9],⟨23,true,(157643/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [83,66,86],⟨136,false,(55853/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [84,66,92],⟨137,false,(35509/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,8,9))) [47,66,67],⟨189,false,(571121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [82,44,50],⟨369,true,(76273/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [73,83,51],⟨369,false,(32883/62500)⟩⟩,
   ⟨.support (.quad (8,3,9,1) [6,7] true (.standard 2)) [20,73],⟨189,true,(2058/15625)⟩⟩,
   ⟨.support (.quad (8,9,4,3) [6,7] false (.standard 1)) [47,74],⟨348,true,(5633/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,3,false⟩) [55,23,13,1,0,79],⟨35,true,(63911/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,7,9,false⟩) [56,24,89,1,15,28,87],⟨579,true,(64391/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [61,102,14,13,53,95,21],⟨135,false,(2593/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,0,3,false⟩) [103,43,23,19,0,101],⟨37,true,(117901/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [94,44,26,19,22,42,49],⟨479,true,(32323/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,2,3,true⟩) [66,84,92,19,62,32],⟨237,false,(139579/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,3,9,false⟩) [66,84,92,19,21,47],⟨379,true,(60247/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [106,44,36,30,6,101,13],⟨56,true,(247/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,97,91,30,17,75,25],⟨156,true,(26849/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,8,true⟩) [69,97,91,30,32,47],⟨368,true,(108459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,3,8,true⟩) [69,107,90,31,32,47],⟨378,true,(119549/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,8,false⟩) [98,50,107,44,20,86,99],⟨178,true,(53919/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,8,9,true⟩) [98,50,107,44,47,51],⟨789,true,(35993/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,97,110,93,7,8],⟨26,true,(163509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,3,false⟩) [73,51,97,110,66,21],⟨136,false,(135379/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,3,9,true⟩) [73,51,97,110,73],⟨369,false,(262651/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,4,9,true⟩) [73,51,97,110,81,74],⟨469,false,(4427/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,1,5,false⟩) [73,113,107,111,75,24,25],⟨157,true,(69013/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,3,8,false⟩) [73,113,107,111,73],⟨378,false,(92459/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [117,50,105,48,5,114,8],⟨27,true,(241877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,3,false⟩) [117,50,105,48,18,115,21],⟨137,false,(159547/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,114,9],⟨23,true,(349509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,102],⟨79,true,(157391/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,118],⟨135,true,(162013/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [107,44,50],⟨369,true,(153247/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [105,48,50],⟨469,true,(78823/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [104,1,0,13,55],⟨35,true,(5123/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,5,7,9⟩)) [120,14,8,13,61],⟨25,true,(1873/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [16,25,17,21,103],⟨129,true,(14601/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [43,0,19,127,103],⟨37,true,(117937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,8,9⟩)) [73,64,100,21,20],⟨349,false,(75233/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,7,8,9⟩)) [111,21,47,19,66],⟨379,true,(120517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,8,9⟩)) [32,125,30,47,69],⟨368,true,(108611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,7,8,9⟩)) [31,47,32,132,69],⟨378,true,(239101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,3,6,9⟩)) [133,99,20,51,73],⟨168,true,(108491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,3,6,7,8⟩)) [132,51,47,50,116],⟨789,true,(72101/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 7 8)) [19,37,112,30,20,36,119],⟨126,true,(50427/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 7 8 9)) [136,30,47,36,132,37,119],⟨269,true,(38573/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,50,21,36,129,44,69],⟨167,true,(25267/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [44,19,139],⟨136,true,(71767/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [132,44,50],⟨369,true,(306517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,8,9))) [73,133,51],⟨369,false,(10503/20000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [122],⟨12,true,(349509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [54,109,108,1,123,28,50],⟨579,true,(132583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,3,false⟩) [55,118,13,1,0,130],⟨35,true,(128081/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [61,144,14,13,53,121,21],⟨135,false,(20087/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,30,140,137,52,53],⟨16,false,(752151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,0,3,false⟩) [146,43,118,19,0,145],⟨37,true,(118941/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [115,44,139,19,22,42,126],⟨479,true,(16397/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,2,3,true⟩) [66,134,112,19,62,32],⟨237,false,(517737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,3,9,false⟩) [66,134,112,19,21,47],⟨379,true,(60259/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [150,44,36,30,128,145,13],⟨56,true,(49709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,141,138,30,17,124,25],⟨156,true,(14501/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,3,8,true⟩) [69,141,138,30,32,47],⟨368,true,(54307/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [142,50,151,44,124,153,25],⟨157,true,(18231/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,8,false⟩) [142,50,151,44,20,135,99],⟨178,true,(54073/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,8,9,true⟩) [142,50,151,44,47,51],⟨789,true,(36061/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,141,154,122,7,8],⟨26,true,(41987/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,3,false⟩) [73,51,141,154,66,21],⟨136,false,(21653/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,4,false⟩) [73,51,141,154,64,68,22],⟨146,false,(63463/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,1,8,false⟩) [73,51,141,154,20,99],⟨168,true,(27123/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,3,9,true⟩) [73,51,141,154,73],⟨369,false,(525147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,4,9,true⟩) [73,51,141,154,131,74],⟨469,false,(138197/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,3,8,false⟩) [73,157,151,134,73],⟨378,false,(461999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,2,false⟩) [163,50,149,48,5,158,8],⟨27,true,(48981/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,8,false⟩) [163,50,149,48,35,37,39],⟨278,true,(21323/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,3,9,true⟩) [163,50,149,48,42,162],⟨379,false,(166401/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,158,9],⟨23,true,(88487/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,144],⟨79,true,(318583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,155],⟨135,true,(41481/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [66,134,156],⟨137,false,(159309/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,6,9) 7)) [151,44,50],⟨369,true,(153259/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [149,48,50],⟨469,true,(39647/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [148,1,0,13,55],⟨35,true,(128239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,3,21,143,53],⟨129,true,(30279/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,7⟩)) [43,0,19,174,146],⟨37,true,(29741/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,3,6,7,8⟩)) [151,51,47,50,162],⟨789,true,(28849/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 7 8)) [19,37,156,30,20,36,164],⟨126,true,(201961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 3 7 8 9)) [177,30,47,36,151,37,164],⟨269,true,(96499/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,50,21,36,175,44,69],⟨167,true,(3173/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [44,19,180],⟨136,true,(17971/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,7,8,9))) [151,73,177],⟨378,false,(230999/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [168],⟨12,true,(88487/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [147,153,152,1,169,28,50],⟨579,true,(13649/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,2,false⟩) [55,155,13,1,183,165],⟨25,true,(94467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,3,false⟩) [55,155,13,1,0,176],⟨35,true,(128243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,1,3,false⟩) [61,184,14,13,53,171,21],⟨135,false,(80339/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,3,6,true⟩) [61,184,14,13,9,44,172],⟨356,true,(62711/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,9),5,3,9,true⟩) [61,184,14,13,60,167],⟨359,false,(356427/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,30,181,178,52,53],⟨16,false,(150419/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),7,0,3,false⟩) [187,43,155,19,0,186],⟨37,true,(59489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [159,44,180,19,22,42,173],⟨479,true,(131513/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,0,2,false⟩) [66,134,156,19,183,168,7],⟨27,true,(24653/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,2,3,true⟩) [66,134,156,19,62,32],⟨237,false,(517037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [194,44,36,30,185,186,13],⟨56,true,(99603/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,170,25],⟨156,true,(18351/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,170,196,25],⟨157,true,(73823/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,8,false⟩) [162,50,151,44,20,161,99],⟨178,true,(216293/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,172,154,168,7,8],⟨26,true,(42129/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),7,2,4,true⟩) [73,177,151,134,29,35,70],⟨247,false,(89599/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,199,9],⟨23,true,(88629/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,184],⟨79,true,(32249/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,197],⟨135,true,(166823/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,8) 7)) [66,134,198],⟨137,false,(318617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [192,48,50],⟨469,true,(317513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [193,1,183,13,55],⟨25,true,(23681/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,7⟩)) [191,1,0,13,55],⟨35,true,(25649/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,3,21,183,53],⟨129,true,(121723/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [36,21,50,16,179,19,159],⟨279,true,(173037/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 1 3 7 8)) [19,37,198,30,20,36,182],⟨126,true,(100981/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,50,21,36,208,44,69],⟨167,true,(50801/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 9)) [201,51,11,37,8,154,69],⟨68,true,(161351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [44,19,211],⟨136,true,(143801/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [201],⟨12,true,(88629/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [52,17,206,1,212,161,37],⟨568,true,(12889/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [190,196,195,1,202,28,50],⟨579,true,(34449/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,2,false⟩) [55,197,13,1,214,193],⟨25,true,(94813/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,30,213,210,52,53],⟨16,false,(752087/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [159,44,211,19,22,42,205],⟨479,true,(131571/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,0,2,false⟩) [66,134,198,19,214,201,7],⟨27,true,(15429/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,2,3,true⟩) [66,134,198,19,62,32],⟨237,false,(129259/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [221,44,36,30,217,207,13],⟨56,true,(19933/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,203,25],⟨156,true,(147213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,9,true⟩) [71,215,154,188,21,25,99],⟨169,true,(104161/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,203,223,25],⟨157,true,(74029/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,172,154,201,7,8],⟨26,true,(168589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,226,9],⟨23,true,(354589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,216],⟨79,true,(80949/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,225],⟨135,true,(167029/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [219,48,50],⟨469,true,(317571/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,3,21,214,53],⟨129,true,(609/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,50,21,36,231,44,69],⟨167,true,(10161/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [44,19,232],⟨136,true,(28761/100000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [227],⟨12,true,(354589/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [218,223,222,1,228,28,50],⟨579,true,(5527/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,2,false⟩) [55,225,13,1,234,220],⟨25,true,(94877/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,1,false⟩) [62,30,233,210,52,53],⟨16,false,(376043/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [159,44,232,19,22,42,230],⟨479,true,(131581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),7,0,2,false⟩) [66,134,198,19,234,227,7],⟨27,true,(246907/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [221,44,36,30,236,207,13],⟨56,true,(99677/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,229,25],⟨156,true,(73653/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,229,241,25],⟨157,true,(18519/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,172,154,227,7,8],⟨26,true,(84299/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,243,9],⟨23,true,(177299/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,235],⟨79,true,(12967/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,242],⟨135,true,(41769/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [238,48,50],⟨469,true,(317581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,3,21,234,53],⟨129,true,(12181/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 2 3 8 9)) [32,238,47,34,39,40,69],⟨478,true,(6597/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [16,50,21,36,248,44,69],⟨167,true,(101611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 2 3 9)) [244,51,11,37,8,154,69],⟨68,true,(2017/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 1 3 4 7)) [18,50,40,224,19,247,162],⟨147,true,(95981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [154,9,251],⟨38,true,(181487/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [44,19,250],⟨136,true,(287611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [244],⟨12,true,(177299/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [237,241,240,1,245,28,50],⟨579,true,(69139/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,2,false⟩) [55,242,13,1,255,239],⟨25,true,(47443/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [62,30,254,210,62],⟨126,false,(499149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,4,9,false⟩) [159,44,250,19,22,42,247],⟨479,true,(131583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [221,44,36,30,257,207,13],⟨56,true,(49839/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,246,25],⟨156,true,(147327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,246,261,25],⟨157,true,(74087/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,8),6,0,2,false⟩) [73,51,172,154,244,7,8],⟨26,true,(168599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [30,263,9],⟨23,true,(354599/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,256],⟨79,true,(162139/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,262],⟨135,true,(167087/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [34,209,259],⟨249,true,(19881/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,6,9) 7)) [259,48,50],⟨469,true,(317583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [249,259,177],⟨489,true,(19069/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [16,3,21,255,53],⟨129,true,(30453/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [264],⟨12,true,(354599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [237,261,260,1,265,28,50],⟨579,true,(27661/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,266,25],⟨156,true,(36833/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,2,false⟩) [162,50,151,44,16,210,270],⟨127,true,(3774/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,266,273,25],⟨157,true,(148179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [275,1,13],⟨17,true,(334179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,272],⟨79,true,(64861/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [34,274,252],⟨124,true,(430517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,275],⟨135,true,(334179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [278],⟨234,false,(569483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [237,273,260,1,277,28,50],⟨579,true,(17289/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,3,8,true⟩) [55,275,13,1,253,20,134],⟨358,true,(68399/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [221,44,36,30,271,0,276],⟨16,true,(402573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [69,172,179,30,17,279,25],⟨156,true,(73667/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,6),7,1,5,false⟩) [162,50,151,44,279,284,25],⟨157,true,(7409/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [285,1,13],⟨17,true,(16709/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [55,285,13],⟨15,false,(21773/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,281],⟨79,true,(40539/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [43,19,285],⟨135,true,(16709/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,5,8,9⟩)) [47,289,282,21,66],⟨359,true,(176373/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 3 8 9)) [47,283,99,9,21,251,66],⟨69,true,(401843/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,3,1),5,0,2,true⟩) [53,289,207,1,52,57],⟨25,false,(95961/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,7,9,false⟩) [237,284,260,1,288,28,50],⟨579,true,(69157/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,7,1),5,0,9,false⟩) [55,285,13,1,3,61],⟨59,false,(86809/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,1,true⟩) [221,44,36,30,271,0,286],⟨16,true,(201287/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [13,14,293],⟨79,true,(162157/500000)⟩⟩]

def recordsRootppppmmpppmmm : Array Endpoint := recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 222

private theorem areaRootppppmmpppmmmSlice0 :
    runArea tableRootppppmmpppmmm (seedRecords seedsRootppppmmpppmmm) ((stepsRootppppmmpppmmm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 20) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice1 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 20) ((stepsRootppppmmpppmmm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 40) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice2 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 40) ((stepsRootppppmmpppmmm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 60) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice3 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 60) ((stepsRootppppmmpppmmm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 80) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice4 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 80) ((stepsRootppppmmpppmmm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 100) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice5 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 100) ((stepsRootppppmmpppmmm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 120) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice6 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 120) ((stepsRootppppmmpppmmm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 140) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice7 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 140) ((stepsRootppppmmpppmmm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 160) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice8 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 160) ((stepsRootppppmmpppmmm.drop 160).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 180) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice9 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 180) ((stepsRootppppmmpppmmm.drop 180).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 200) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice10 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 200) ((stepsRootppppmmpppmmm.drop 200).take 20) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 220) := by decide +kernel

private theorem areaRootppppmmpppmmmSlice11 :
    runArea tableRootppppmmpppmmm (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 220) ((stepsRootppppmmpppmmm.drop 220).take 2) =
      some (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 222) := by decide +kernel

theorem recordsRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : RecordsHold A recordsRootppppmmpppmmm := by
  have hsigns := signsRootppppmmpppmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpppmmm_sound S hp) (ancestorsRootppppmmpppmmm_sound S hp) seedsRootppppmmpppmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 20) :=
    S.run_area hsigns hbase areaRootppppmmpppmmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 40) :=
    S.run_area hsigns h0 areaRootppppmmpppmmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 60) :=
    S.run_area hsigns h1 areaRootppppmmpppmmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 80) :=
    S.run_area hsigns h2 areaRootppppmmpppmmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 100) :=
    S.run_area hsigns h3 areaRootppppmmpppmmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 120) :=
    S.run_area hsigns h4 areaRootppppmmpppmmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 140) :=
    S.run_area hsigns h5 areaRootppppmmpppmmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 160) :=
    S.run_area hsigns h6 areaRootppppmmpppmmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 180) :=
    S.run_area hsigns h7 areaRootppppmmpppmmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 200) :=
    S.run_area hsigns h8 areaRootppppmmpppmmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 220) :=
    S.run_area hsigns h9 areaRootppppmmpppmmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmmpppmmm stepsRootppppmmpppmmm 222) :=
    S.run_area hsigns h10 areaRootppppmmpppmmmSlice11
  exact h11

def factorsRootppppmmpppmmm : List PhysicalFactor := [
   ⟨.quadArea (1,0,3,9) false (.original (.scalar 53)) [5,7] 0 3 21 11,[((-32271/500000),[]),((-407101/500000),[0]),((10997/12500),[0,12]),((-407101/500000),[2,12]),((407101/500000),[13])]⟩,
   ⟨.quadArea (1,2,3,9) false (.original (.scalar 62)) [6,7] 16 270 21 33,[((-20855047/250000000),[]),((-203953/250000),[0]),((-15986895383/250000000000),[0,1]),((219939895383/250000000000),[0,12]),((15986895383/250000000000),[1,13]),((-203953/250000),[2,12]),((203953/250000),[13])]⟩,
   ⟨.quadArea (1,8,3,9) false (.original (.scalar 66)) [6,7] 20 99 21 47,[((-20855047/250000000),[]),((-51607/62500),[0]),((25850856243/500000000000),[0,10]),((387005143757/500000000000),[0,12]),((-51607/62500),[2,12]),((-25850856243/500000000000),[10,13]),((25850856243/500000000000),[11,12]),((51607/62500),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),5,2,8,false⟩,53,289,1,207,7,32,85⟩,[((-6032631/200000000),[]),((25649/200000),[0,1]),((-25649/200000),[0,10]),((93/1000),[1,2]),((-10997/12500),[1,5]),((64867/200000),[1,11]),((-93/1000),[2,10]),((-10997/12500),[4,11]),((10997/12500),[5,10]),((93/1000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),5,3,8,true⟩,53,289,1,207,253,0,20⟩,[((-25649/200000),[0]),((25649/200000),[0,10]),((-10997/12500),[2,4]),((83467/200000),[2,10]),((10997/12500),[4,11]),((10997/12500),[5]),((-10997/12500),[5,10]),((-83467/200000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,4,9,false⟩,53,19,286,191,12,42,22⟩,[((-182602493/500000000),[]),((59489/500000),[0,3]),((-59489/500000),[0,12]),((16709/50000),[2,3]),((-16709/50000),[2,12]),((-10997/12500),[3,9]),((166801/500000),[3,13]),((10997/12500),[8]),((-10997/12500),[8,13]),((10997/12500),[9,12]),((-166801/500000),[12]),((16709/50000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,0,1,false⟩,55,285,1,13,0,55,0⟩,[((4704740427/31250000000),[]),((-147387/250000),[0,4]),((93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,2,3,false⟩,55,285,1,13,264,31,16⟩,[((-8905959/125000000),[]),((-93/1000),[0]),((93/1000),[0,1]),((31921/125000),[1,2]),((-147387/250000),[1,5]),((93/1000),[1,9]),((-147387/250000),[2,4]),((93/1000),[2,8]),((147387/250000),[5]),((-93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,7,1),5,2,8,false⟩,55,285,1,13,7,166,85⟩,[((-2968653/125000000),[]),((93/1000),[0,1]),((-93/1000),[0,10]),((-147387/250000),[1,5]),((93/1000),[1,9]),((31921/125000),[1,11]),((-147387/250000),[4,11]),((147387/250000),[5,10]),((93/1000),[8,11]),((-93/1000),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,2,3,false⟩,57,30,9,263,264,0,0⟩,[((680694375201/1000000000000),[1,2]),((-773694375201/1000000000000),[1,7]),((-773694375201/1000000000000),[2,6]),((773694375201/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,8,3),6,3,8,true⟩,59,154,9,251,253,0,0⟩,[((-77401/100000),[2,6]),((166349/250000),[2,10]),((77401/100000),[6,11]),((77401/100000),[7]),((-77401/100000),[7,10]),((-166349/250000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,3,9),5,0,9,true⟩,60,290,14,207,0,11,0⟩,[((93/1000),[2,12]),((95118851321/100000000000),[4,13]),((-95118851321/100000000000),[5,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,62,30,254,210,271,0,264⟩,[((-93/1000),[0,1]),((-100981/500000),[1,2]),((219939895383/250000000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,62,30,254,210,16,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((196689895383/250000000000),[1,2]),((-219939895383/250000000000),[1,7]),((-219939895383/250000000000),[2,6]),((219939895383/250000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,62,31,19,274,271,0,264⟩,[((-279/1000),[0,1]),((-3774/15625),[1,2]),((219939895383/250000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,8,3),6,0,1,false⟩,66,154,254,161,0,56,53⟩,[((1480709141395729/6250000000000000),[]),((27123/250000),[0]),((-387005143757/500000000000),[0,6]),((287611/1000000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(1,8,3),6,0,2,false⟩,66,154,254,161,271,7,264⟩,[((-12522137869401/500000000000000),[]),((-54307/500000),[0,1]),((-27123/250000),[1,2]),((387005143757/500000000000),[1,7]),((-287611/1000000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(1,8,3),6,3,8,true⟩,66,154,254,161,20,0,0⟩,[((-54307/500000),[0]),((54307/500000),[0,10]),((-387005143757/500000000000),[2,6]),((332698143757/500000000000),[2,10]),((387005143757/500000000000),[6,11]),((387005143757/500000000000),[7]),((-387005143757/500000000000),[7,10]),((-332698143757/500000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,8,3),7,0,2,false⟩,66,134,19,198,271,7,264⟩,[((-10491157369401/500000000000000),[]),((-239101/1000000),[0,1]),((-216293/1000000),[1,2]),((387005143757/500000000000),[1,9]),((-93/1000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,221,44,36,30,271,0,286⟩,[((-994335881/12500000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((129259/250000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,9,8),6,0,2,false⟩,73,51,154,172,264,8,7⟩,[((-10166219380491/500000000000000),[]),((-93/1000),[1,2]),((363380186887/500000000000),[1,7]),((-153259/500000),[1,11]),((-54307/500000),[1,13])]⟩,
   ⟨.endpoint (3,7,9) false 167,[((166401/500000),[]),((-1),[2,8]),(1,[2,12]),(1,[8,13]),(1,[9]),((-1),[9,12]),((-1),[13])]⟩,
   ⟨.endpoint (3,6,9) false 162,[((525147/1000000),[]),((-1),[2,6]),(1,[2,12]),(1,[6,13]),(1,[7]),((-1),[7,12]),((-1),[13])]⟩,
   ⟨.endpoint (1,3,7) false 204,[((318617/1000000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,1,5) false 287,[((21773/62500),[]),((-1),[0,4])]⟩,
   ⟨.endpoint (0,5,9) true 294,[((86809/250000),[]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,7) true 31,[((-279/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 32,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 30,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 267,[((-19881/50000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,6,7) true 36,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 179,[((-96499/500000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 42,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 134,[((-239101/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 47,[((-347/500),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 154,[((-54307/500000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,8,9) false 269,[((-19069/50000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 268,[((-317583/1000000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,3,9) true 21,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,5) false 289,[((-16709/50000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 198,[((-216293/1000000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,6) true 263,[((-168599/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 253,[((-181487/500000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 207,[((-25649/200000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,1,3) false 0,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,7) false 286,[((-16709/50000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,6) false 295,[((-201287/500000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 13,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 14,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (7,8,9) false 177,[((-28849/200000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,7,9,1) [5] false) true,[((-449/1000),[]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (2,3,4,7) [6] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,3]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.quad (3,4,9,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,13]),((-1),[6,13]),((-1),[7]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,7,9,1) [5] true (.standard 0),(0,1,7),(0,7,9),(0,1,9),false,true,false,(2697/5000),55,296⟩,[((-23899833759/125000000000),[]),((-107543/500000),[0,8]),((2697/5000),[0,12]),((147387/250000),[8,13]),((-147387/250000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (5,3,9,1) [7] true (.standard 0),(1,3,5),(3,5,9),(1,5,9),false,false,true,(2697/5000),289,189⟩,[((-5955538743/25000000000),[]),((86727/500000),[0]),((-356427/500000),[0,4]),((2697/5000),[0,12]),((253817/500000),[2,4]),((-16709/50000),[2,12]),((10261/50000),[4,13]),((-253817/500000),[5]),((-10261/50000),[5,12]),((16709/50000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (6,4,9,1) [7] true (.standard 0),(1,4,6),(4,6,9),(1,6,9),false,false,true,(2697/5000),160,268⟩,[((-20154769929/100000000000),[]),((-221817/1000000),[0,3]),((-317583/1000000),[0,6]),((2697/5000),[0,12]),((-412813/1000000),[3,7]),((63463/100000),[3,13]),((412813/1000000),[6]),((-9523/100000),[6,13]),((9523/100000),[7,12]),((-63463/100000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,4,7) [6] true (.standard 0),(2,3,7),(2,3,4),(2,4,7),true,true,true,(2697/5000),31,280⟩,[((120114243/1000000000),[]),((651/2500),[1]),((309083/1000000),[1,2]),((-569483/1000000),[1,9]),((-279/1000),[2,3]),((-30083/1000000),[2,8]),((2697/5000),[3,9]),((-2697/5000),[8]),((30083/1000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,6,3,4) [7] true (.standard 0),(4,6,9),(3,6,9),(3,4,9),false,false,true,(2697/5000),268,162⟩,[((372622240299/1000000000000),[]),((-2697/5000),[2,3]),((317583/1000000),[2,6]),((221817/1000000),[2,12]),((14253/1000000),[3,7]),((525147/1000000),[3,13]),((-14253/1000000),[6]),((-30333/100000),[6,13]),((-317583/1000000),[7]),((30333/100000),[7,12]),((-525147/1000000),[12]),((-221817/1000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,8,3,4) [6,7] true (.standard 1),(4,8,9),(3,8,9),(3,4,9),false,false,true,(53103/62500),74,47⟩,[((17785717082987/50000000000000),[]),((-53103/62500),[2,3]),((71171996879/100000000000),[2,10]),((13792803121/100000000000),[2,12]),((2432/15625),[3,11]),((347/500),[3,13]),((-2432/15625),[10]),((-55607196879/100000000000),[10,13]),((-71171996879/100000000000),[11]),((55607196879/100000000000),[11,12]),((-347/500),[12]),((-13792803121/100000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),271,237⟩,[((-133344471757/500000000000),[]),((-135457/500000),[0,1]),((354599/1000000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (9,1,0,2,8) true,(1,8,9),(2,8,9),(1,2,9),true,true,true,(1023/1000),96,39⟩,[((-10474930261/125000000000),[]),((-1023/1000),[0,1]),((54767/62500),[0,10]),((18341/125000),[0,12]),((571121/1000000),[1,11]),((451879/1000000),[1,13]),((-305151/1000000),[10,13]),((305151/1000000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,3,7,5,0) true,(0,2,3),(0,2,5),(2,3,5),true,true,true,(1023/1000),264,292⟩,[((-34027674639/200000000000),[]),((95961/200000),[1,2]),((-668401/1000000),[1,5]),((-1023/1000),[2,4]),((1023/1000),[5])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,9) true,(0,2,9),(0,6,9),(0,2,6),true,true,true,(1023/1000),58,291⟩,[((-353396406077/1000000000000),[]),((1023/1000),[1,7]),((-621157/1000000),[1,13]),((879439/1000000),[6,13]),((-879439/1000000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,4,1) true,(1,2,8),(1,2,4),(2,4,8),true,true,false,(1023/1000),85,63⟩,[((-1450317284707707/12500000000000000),[]),((145364003/12500000000),[0,1]),((131931/1000000),[0,3]),((-1794501503/12500000000),[0,10]),((-891069/1000000),[1]),((10992998497/12500000000),[1,11]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),258,270⟩,[((-15200584497/250000000000),[]),((402039/1000000),[0,1]),((-225297/250000),[0,6]),((499149/1000000),[0,12]),((30453/250000),[1,7]),((-523851/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,4,7) true,(2,7,8),(2,4,7),(2,4,8),false,true,false,(1023/1000),166,200⟩,[((-1910519477/40000000000),[]),((-183277/200000),[1]),((46839/100000),[1,9]),((89599/200000),[1,11]),((21323/200000),[3,9]),((-1023/1000),[3,11]),((-21323/200000),[8]),((115001/200000),[8,11]),((-115001/200000),[9,10]),((1023/1000),[10])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,4,9) true,(2,8,9),(2,4,9),(2,4,8),true,true,false,(1023/1000),39,70⟩,[((-1419098193/12500000000),[]),((-54767/62500),[1]),((77373/100000),[1,11]),((51271/500000),[1,13]),((-1023/1000),[3,11]),((18341/125000),[3,13]),((1023/1000),[10]),((-24927/100000),[10,13]),((24927/100000),[11,12]),((-18341/125000),[12])]⟩]

def polynomialsRootppppmmpppmmm : List Polynomial := factorsRootppppmmpppmmm.map PhysicalFactor.polynomial

theorem factorsRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : ∀ p ∈ polynomialsRootppppmmpppmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmpppmmm_sound S hp) (signsRootppppmmpppmmm_sound S hp) (recordsRootppppmmpppmmm_sound S hp)
  decide +kernel

def midRootppppmmpppmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((395437/1000000),(10993/12500)),((28329/250000),(134717/250000)),((192189/1000000),(599997/1000000)),((22393/50000),(171459/200000)),((37733/200000),(74101/125000)),((349173/1000000),(174633/250000)),((364079/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(33311/62500)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmpppmmm : Box := [((169571/200000),(10997/12500)),((163293/250000),(97711/125000)),((169571/200000),(879759/1000000)),((639481/1000000),(83181/125000)),((11923/100000),(37811/100000)),((283197/1000000),(530069/1000000)),((293233/500000),(196941/250000)),((4153/12500),(269207/500000)),((210819/500000),(78653/125000)),((273113/500000),(1923/2500)),((200143/250000),(103443/125000)),((105749/1000000),(21763/200000)),((10571/100000),(27253/250000)),((959213/1000000),(15178/15625))]

def cutsRootppppmmpppmmm : List Cut := [
   ⟨45,2,true,(468723/1000000)⟩,
   ⟨45,11,false,(103357/200000)⟩,
   ⟨47,0,true,(347/500)⟩,
   ⟨30,3,true,(107343/250000)⟩,
   ⟨35,2,true,(103221/125000)⟩,
   ⟨35,10,false,(492471/500000)⟩,
   ⟨35,11,false,(71191/500000)⟩,
   ⟨35,12,false,(37009/250000)⟩,
   ⟨35,13,true,(110757/125000)⟩,
   ⟨37,3,true,(116519/250000)⟩,
   ⟨24,4,false,(125493/250000)⟩,
   ⟨44,7,true,(191711/1000000)⟩,
   ⟨36,6,false,(213523/250000)⟩,
   ⟨38,7,false,(589543/1000000)⟩,
   ⟨49,6,true,(91519/200000)⟩,
   ⟨34,8,false,(689279/1000000)⟩,
   ⟨48,8,true,(379853/1000000)⟩,
   ⟨27,8,false,(167531/250000)⟩,
   ⟨52,9,true,(397949/1000000)⟩,
   ⟨23,9,true,(85087/200000)⟩,
   ⟨46,5,true,(221817/1000000)⟩,
   ⟨51,4,true,(3639/31250)⟩,
   ⟨25,4,false,(492133/1000000)⟩,
   ⟨22,7,true,(219697/1000000)⟩,
   ⟨42,9,true,(444299/1000000)⟩,
   ⟨21,9,true,(229241/500000)⟩,
   ⟨40,5,false,(27279/50000)⟩,
   ⟨54,0,true,(103221/125000)⟩,
   ⟨53,1,true,(116519/250000)⟩,
   ⟨0,13,true,(179039/200000)⟩,
   ⟨55,8,true,(77327/200000)⟩,
   ⟨59,8,true,(100303/250000)⟩,
   ⟨1,13,true,(912463/1000000)⟩,
   ⟨56,7,false,(573777/1000000)⟩,
   ⟨60,5,false,(544023/1000000)⟩,
   ⟨2,13,true,(117031/125000)⟩,
   ⟨61,3,true,(238489/500000)⟩,
   ⟨62,8,false,(331571/500000)⟩,
   ⟨65,7,true,(58313/250000)⟩,
   ⟨67,4,false,(122831/250000)⟩,
   ⟨68,6,true,(120153/250000)⟩,
   ⟨26,1,true,(238489/500000)⟩,
   ⟨4,4,false,(243903/500000)⟩,
   ⟨6,4,false,(413859/1000000)⟩,
   ⟨7,4,false,(49371/125000)⟩,
   ⟨12,7,true,(276859/1000000)⟩,
   ⟨14,9,true,(48859/100000)⟩,
   ⟨16,7,true,(30771/100000)⟩,
   ⟨18,9,true,(16543/31250)⟩,
   ⟨19,6,true,(512711/1000000)⟩,
   ⟨20,7,true,(80501/250000)⟩,
   ⟨43,1,true,(163293/250000)⟩,
   ⟨28,1,false,(215683/250000)⟩,
   ⟨28,10,true,(200143/250000)⟩,
   ⟨30,3,true,(478857/1000000)⟩,
   ⟨35,2,true,(169571/200000)⟩,
   ⟨35,11,false,(130539/1000000)⟩,
   ⟨35,12,false,(8397/62500)⟩,
   ⟨37,3,true,(248717/500000)⟩,
   ⟨33,3,true,(512837/1000000)⟩,
   ⟨39,13,true,(59269/62500)⟩,
   ⟨41,3,true,(639481/1000000)⟩,
   ⟨41,13,true,(47623/50000)⟩,
   ⟨36,6,false,(853721/1000000)⟩,
   ⟨29,6,false,(211637/250000)⟩,
   ⟨32,6,true,(526003/1000000)⟩,
   ⟨52,8,true,(103013/250000)⟩,
   ⟨31,6,true,(54993/100000)⟩,
   ⟨46,5,true,(7093/31250)⟩,
   ⟨50,5,true,(583/2500)⟩,
   ⟨51,4,true,(117651/1000000)⟩,
   ⟨54,0,true,(169571/200000)⟩,
   ⟨53,3,false,(215683/250000)⟩,
   ⟨59,8,true,(210819/500000)⟩,
   ⟨56,7,false,(28049/50000)⟩,
   ⟨60,5,false,(530069/1000000)⟩,
   ⟨2,13,true,(959213/1000000)⟩,
   ⟨57,8,false,(78653/125000)⟩,
   ⟨58,7,false,(551143/1000000)⟩,
   ⟨63,7,false,(269207/500000)⟩,
   ⟨64,3,false,(83181/125000)⟩,
   ⟨64,10,false,(103443/125000)⟩,
   ⟨64,11,false,(21763/200000)⟩,
   ⟨64,12,false,(27253/250000)⟩,
   ⟨64,13,false,(15178/15625)⟩,
   ⟨66,1,false,(827029/1000000)⟩,
   ⟨69,1,false,(802259/1000000)⟩,
   ⟨70,6,true,(293233/500000)⟩,
   ⟨71,1,false,(398123/500000)⟩,
   ⟨72,1,false,(97711/125000)⟩,
   ⟨3,5,true,(267027/1000000)⟩,
   ⟨5,9,false,(1923/2500)⟩,
   ⟨7,4,false,(37811/100000)⟩,
   ⟨8,5,true,(283197/1000000)⟩,
   ⟨9,6,false,(413181/500000)⟩,
   ⟨10,6,false,(815413/1000000)⟩,
   ⟨11,4,true,(11923/100000)⟩,
   ⟨13,6,false,(814613/1000000)⟩,
   ⟨15,6,false,(202171/250000)⟩,
   ⟨17,6,false,(196941/250000)⟩,
   ⟨18,9,true,(273113/500000)⟩,
   ⟨20,7,true,(4153/12500)⟩]

theorem midRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : midRootppppmmpppmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmpppmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmpppmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmpppmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmpppmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : boxRootppppmmpppmmm.Holds x := by
  have hb := midRootppppmmpppmmm_sound S hp
  have hf := factorsRootppppmmpppmmm_sound S hp
  have b0 : Box.Holds [((103221/125000),(10997/12500)),((116519/250000),(879439/1000000)),((103221/125000),(879759/1000000)),((116519/250000),(10993/12500)),((3639/31250),(492133/1000000)),((221817/1000000),(27279/50000)),((91519/200000),(213523/250000)),((219697/1000000),(589543/1000000)),((100303/250000),(167531/250000)),((229241/500000),(19669/25000)),((356243/500000),(492471/500000)),((105749/1000000),(71191/500000)),((10571/100000),(37009/250000)),((179039/200000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmpppmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((103221/125000),(10997/12500)),((163293/250000),(215683/250000)),((169571/200000),(879759/1000000)),((639481/1000000),(10993/12500)),((3639/31250),(49371/125000)),((221817/1000000),(544023/1000000)),((512711/1000000),(853721/1000000)),((80501/250000),(573777/1000000)),((100303/250000),(331571/500000)),((16543/31250),(19669/25000)),((200143/250000),(492471/500000)),((105749/1000000),(130539/1000000)),((10571/100000),(8397/62500)),((47623/50000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmmpppmmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((169571/200000),(10997/12500)),((163293/250000),(97711/125000)),((169571/200000),(879759/1000000)),((639481/1000000),(83181/125000)),((117651/1000000),(37811/100000)),((283197/1000000),(530069/1000000)),((293233/500000),(815413/1000000)),((80501/250000),(269207/500000)),((210819/500000),(78653/125000)),((16543/31250),(1923/2500)),((200143/250000),(103443/125000)),((105749/1000000),(21763/200000)),((10571/100000),(27253/250000)),((959213/1000000),(15178/15625))] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmmpppmmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((169571/200000),(10997/12500)),((163293/250000),(97711/125000)),((169571/200000),(879759/1000000)),((639481/1000000),(83181/125000)),((11923/100000),(37811/100000)),((283197/1000000),(530069/1000000)),((293233/500000),(196941/250000)),((4153/12500),(269207/500000)),((210819/500000),(78653/125000)),((273113/500000),(1923/2500)),((200143/250000),(103443/125000)),((105749/1000000),(21763/200000)),((10571/100000),(27253/250000)),((959213/1000000),(15178/15625))] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmmpppmmm.drop 96).take 6) (by decide +kernel)
  exact b3

theorem terminalRootppppmmpppmmm_checked : emptyBox polynomialsRootppppmmpppmmm[43]! boxRootppppmmpppmmm = true := by decide +kernel

theorem caseRootppppmmpppmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpppmmm) : False :=
  by
  apply emptyBox_sound terminalRootppppmmpppmmm_checked (boxRootppppmmpppmmm_sound S hp)
  apply factorsRootppppmmpppmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootppppmmpppmmm) (n := 43) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
