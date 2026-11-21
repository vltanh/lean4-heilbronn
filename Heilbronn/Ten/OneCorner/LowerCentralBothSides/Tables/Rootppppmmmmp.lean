module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmmm

/-! Exact signed and affine deductions for rootppppmmmmp. -/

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

def pathRootppppmmmmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,5) true]

def inputRootppppmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((403619/1000000),(10993/12500)),((54657/500000),(26023/50000)),((154331/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(144503/250000)),((62493/125000),(857179/1000000)),((359493/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590043/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : inputRootppppmmmmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmp) (by decide +kernel) hp))) (boxRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmmp : List SignStep := [
   .box (0,5,9) true (83025660477/1000000000000),
   .box (0,6,9) true (-10658784961/100000000000),
   .box (0,7,9) true (-23641866277/125000000000),
   .box (1,4,5) false (5782249051/500000000000),
   .box (2,3,5) true (-5008791/250000000000),
   .box (3,5,9) false (-70216647/1562500000),
   .box (3,6,9) false (6318166877/200000000000),
   .box (4,5,8) true (-2989270817/500000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (594595541391/1000000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box]

def tableRootppppmmmmp : List SFact := conclusions (initial ++ pathRootppppmmmmp) traceRootppppmmmmp

theorem signsRootppppmmmmp_checked :
    replaySigns inputRootppppmmmmp (initial ++ pathRootppppmmmmp) traceRootppppmmmmp = some tableRootppppmmmmp := by decide +kernel

theorem signsRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : AllHold (SFact.Holds V) tableRootppppmmmmp :=
  S.stage_signs hp (inputRootppppmmmmp_sound S hp) signsRootppppmmmmp_checked

def seedsRootppppmmmmp : List (Seed × ℚ) := [
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(287217/1000000)⟩ 0,(287217/1000000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(607/6250)⟩ 1,(607/6250)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 2,(7339/40000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.ancestor ⟨79,true,(67843/200000)⟩ 3,(67843/200000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(5067555547/12500000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(93481/1000000)⟩ 4,(93481/1000000)),
   (.ancestor ⟨129,true,(57447/500000)⟩ 5,(57447/500000)),
   (.floor (1,3,4) true,(120240403619/1000000000000)),
   (.ancestor ⟨135,true,(168697/1000000)⟩ 6,(168697/1000000)),
   (.ancestor ⟨136,true,(75437/250000)⟩ 7,(75437/250000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 8,(60101/500000)),
   (.ancestor ⟨146,true,(182943/1000000)⟩ 9,(182943/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(101217/1000000)⟩ 10,(101217/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨179,true,(25087/250000)⟩ 11,(25087/250000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 12,(121583/1000000)),
   (.ancestor ⟨234,true,(154599/500000)⟩ 13,(154599/500000)),
   (.ancestor ⟨236,true,(135271/1000000)⟩ 14,(135271/1000000)),
   (.ancestor ⟨237,true,(61599/500000)⟩ 15,(61599/500000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) false [],(93/1000)),
   (.ancestor ⟨249,true,(376099/1000000)⟩ 16,(376099/1000000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 17,(123477/1000000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(159481/1000000)⟩ 18,(159481/1000000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨369,true,(37663/125000)⟩ 19,(37663/125000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨124,false,(345401/500000)⟩ 20,(345401/500000)),
   (.ancestor ⟨134,false,(153/500)⟩ 21,(153/500)),
   (.cap (2,3,4) true .box,(594595541391/1000000000000)),
   (.cap (2,3,5) true .box,(46866289887/62500000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootppppmmmmp : Array Endpoint := #[
   ⟨16,true,(287217/1000000)⟩,
   ⟨26,true,(607/6250)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨79,true,(67843/200000)⟩,
   ⟨126,true,(93481/1000000)⟩,
   ⟨129,true,(57447/500000)⟩,
   ⟨135,true,(168697/1000000)⟩,
   ⟨136,true,(75437/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨146,true,(182943/1000000)⟩,
   ⟨156,true,(101217/1000000)⟩,
   ⟨179,true,(25087/250000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨234,true,(154599/500000)⟩,
   ⟨236,true,(135271/1000000)⟩,
   ⟨237,true,(61599/500000)⟩,
   ⟨249,true,(376099/1000000)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨345,true,(159481/1000000)⟩,
   ⟨369,true,(37663/125000)⟩,
   ⟨124,false,(345401/500000)⟩,
   ⟨134,false,(153/500)⟩]

theorem seedsRootppppmmmmp_checked :
    (seedsRootppppmmmmp.all (fun (b,v) => b.check inputRootppppmmmmp tableRootppppmmmmp ancestorsRootppppmmmmp v)) = true := by decide +kernel

private theorem ancestorRootppppmmmmpValue0 :
    recordAt recordsRootppppmmmm 192 = (⟨16,true,(287217/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue1 :
    recordAt recordsRootppppmmmm 247 = (⟨26,true,(607/6250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue2 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue3 :
    recordAt recordsRootppppmmmm 273 = (⟨79,true,(67843/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue4 :
    recordAt recordsRootppppmmmm 224 = (⟨126,true,(93481/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue5 :
    recordAt recordsRootppppmmmm 64 = (⟨129,true,(57447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue6 :
    recordAt recordsRootppppmmmm 202 = (⟨135,true,(168697/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue7 :
    recordAt recordsRootppppmmmm 254 = (⟨136,true,(75437/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue8 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue9 :
    recordAt recordsRootppppmmmm 280 = (⟨146,true,(182943/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue10 :
    recordAt recordsRootppppmmmm 190 = (⟨156,true,(101217/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue11 :
    recordAt recordsRootppppmmmm 90 = (⟨179,true,(25087/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue12 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue13 :
    recordAt recordsRootppppmmmm 229 = (⟨234,true,(154599/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue14 :
    recordAt recordsRootppppmmmm 231 = (⟨236,true,(135271/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue15 :
    recordAt recordsRootppppmmmm 223 = (⟨237,true,(61599/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue16 :
    recordAt recordsRootppppmmmm 283 = (⟨249,true,(376099/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue17 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue18 :
    recordAt recordsRootppppmmmm 243 = (⟨345,true,(159481/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue19 :
    recordAt recordsRootppppmmmm 286 = (⟨369,true,(37663/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue20 :
    recordAt recordsRootppppmmmm 240 = (⟨124,false,(345401/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpValue21 :
    recordAt recordsRootppppmmmm 53 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : RecordsHold A ancestorsRootppppmmmmp := by
  intro i hi
  have h : i < 22 := hi
  interval_cases i
  · change (⟨16,true,(287217/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue0 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 192)
  · change (⟨26,true,(607/6250)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue1 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 247)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 123)
  · change (⟨79,true,(67843/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue3 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 273)
  · change (⟨126,true,(93481/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue4 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 224)
  · change (⟨129,true,(57447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue5 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 64)
  · change (⟨135,true,(168697/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue6 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 202)
  · change (⟨136,true,(75437/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue7 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 254)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 137)
  · change (⟨146,true,(182943/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue9 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 280)
  · change (⟨156,true,(101217/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue10 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 190)
  · change (⟨179,true,(25087/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue11 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 90)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 134)
  · change (⟨234,true,(154599/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue13 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 229)
  · change (⟨236,true,(135271/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue14 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 231)
  · change (⟨237,true,(61599/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue15 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 223)
  · change (⟨249,true,(376099/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue16 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 283)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue17 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 132)
  · change (⟨345,true,(159481/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue18 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 243)
  · change (⟨369,true,(37663/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue19 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 286)
  · change (⟨124,false,(345401/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue20 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 240)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpValue21 ▸ (S.area_record (recordsRootppppmmmm_sound S (scope_sound (earlier := pathRootppppmmmm) (later := pathRootppppmmmmp) (by decide +kernel) hp)) 53)

def stepsRootppppmmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [17,31,43,11,18,30,53],⟨167,true,(2503/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,32,46,30,44,31,53],⟨679,true,(120497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,56],⟨136,true,(6223/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,57],⟨279,true,(306497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,57],⟨369,true,(306497/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,9,24,59],⟨579,true,(153839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,58,13,21,32,41],⟨469,true,(309/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,4,true⟩) [51,30,20,13,52,53],⟨346,false,(475281/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,1,9,true⟩) [53,40,31,28,14,19,21],⟨179,true,(100679/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [54,42,33,27,14,19,23],⟨169,true,(99089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,61],⟨79,true,(339839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,62],⟨249,true,(3033/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [48,10,25,28,64,29,55],⟨178,true,(103753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [58,31,43,11,18,30,53],⟨167,true,(126621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,67,46,30,60,31,53],⟨679,true,(121783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,69],⟨136,true,(312621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [45,18,68],⟨138,true,(289753/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,70],⟨279,true,(307783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,70],⟨369,true,(307783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,66,64,73],⟨579,true,(1929/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,71,13,21,67,41],⟨469,true,(97337/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,75],⟨79,true,(2127/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,76],⟨249,true,(190337/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [71,31,43,11,18,30,53],⟨167,true,(126851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,78,46,30,74,31,53],⟨679,true,(61113/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,79],⟨136,true,(312851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,80],⟨279,true,(154113/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,80],⟨369,true,(154113/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,77,64,82],⟨579,true,(2413/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,81,13,21,78,41],⟨469,true,(195299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,84],⟨79,true,(21277/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,85],⟨249,true,(381299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [81,31,43,11,18,30,53],⟨167,true,(126887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,87,46,30,83,31,53],⟨679,true,(122393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,88],⟨136,true,(312887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,89],⟨279,true,(308393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,89],⟨369,true,(308393/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,86,64,91],⟨579,true,(30893/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,90,13,21,87,41],⟨469,true,(195533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,93],⟨79,true,(68093/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,94],⟨249,true,(381533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [90,31,43,11,18,30,53],⟨167,true,(126893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,96,46,30,92,31,53],⟨679,true,(15307/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,97],⟨136,true,(312893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,98],⟨279,true,(38557/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,98],⟨369,true,(38557/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,95,64,100],⟨579,true,(154477/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,99,13,21,96,41],⟨469,true,(97809/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,102],⟨79,true,(340477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,103],⟨249,true,(190809/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [99,31,43,11,18,30,53],⟨167,true,(63447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,105,46,30,101,31,53],⟨679,true,(122479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [36,13,106],⟨127,true,(2507/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [43,18,106],⟨136,true,(156447/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,107],⟨279,true,(308479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,107],⟨369,true,(308479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,104,64,110],⟨579,true,(154481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,109,13,21,105,41],⟨469,true,(195649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,112],⟨79,true,(340481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,113],⟨249,true,(381649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,115,46,30,111,31,53],⟨679,true,(15311/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,116],⟨279,true,(38561/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,116],⟨369,true,(38561/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,114,64,117],⟨579,true,(77241/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,109,13,21,115,41],⟨469,true,(9783/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,1,5,false⟩) [55,46,117,28,12,16,23],⟨157,true,(60129/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [7,8,119],⟨79,true,(170241/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,120],⟨249,true,(19083/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,123,46,30,118,31,53],⟨679,true,(122491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [36,37,124],⟨279,true,(308491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,124],⟨369,true,(308491/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [49,12,4,0,122,64,125],⟨579,true,(154483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,109,13,21,123,41],⟨469,true,(12229/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,128],⟨249,true,(11927/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [43,129,46,30,126,31,53],⟨679,true,(30623/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 3 4 5 6)) [38,37,42,129,39,35,55],⟨456,true,(98959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,5,6))) [30,33,131],⟨245,true,(284959/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [46,43,130],⟨369,true,(77123/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,9,false⟩) [49,12,4,0,6,21,129],⟨459,true,(138573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,109,13,21,129,41],⟨469,true,(39133/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,135],⟨249,true,(76333/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [50,27,109,13,21,136,41],⟨469,true,(97833/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,37,137],⟨249,true,(190833/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [15,37,39,14,109,138,55],⟨146,true,(18987/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [50,28,18,108,21,138,41],⟨479,true,(24703/200000)⟩⟩]

def recordsRootppppmmmmp : Array Endpoint := recordsThrough seedsRootppppmmmmp stepsRootppppmmmmp 85

theorem recordsRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : RecordsHold A recordsRootppppmmmmp := by
  have hsigns := signsRootppppmmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmmp_sound S hp) (ancestorsRootppppmmmmp_sound S hp) seedsRootppppmmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmmmp stepsRootppppmmmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmmmp stepsRootppppmmmmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmmmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmmmp stepsRootppppmmmmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmmmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmmmp stepsRootppppmmmmp 85) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmmmp.drop 72).take 13) (by decide +kernel)
  exact h3

def factorsRootppppmmmmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(3,4,6),7,0,2,false⟩,63,47,43,40,2,3,5⟩,[((-119142567/6250000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((-93/1000),[1,7]),((475281/1000000),[1,9])]⟩,
   ⟨.endpoint (2,4,7) false 31,[((-93/1000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (2,4,9) true 138,[((-190833/500000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,5,7) false 34,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (1,3,8) false 72,[((-289753/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 109,[((-156447/500000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,5,7) false 7,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 8,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩]

def polynomialsRootppppmmmmp : List Polynomial := factorsRootppppmmmmp.map PhysicalFactor.polynomial

theorem factorsRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : ∀ p ∈ polynomialsRootppppmmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmmmp_sound S hp) (signsRootppppmmmmp_sound S hp) (recordsRootppppmmmmp_sound S hp)
  decide +kernel

def midRootppppmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((403619/1000000),(10993/12500)),((54657/500000),(26023/50000)),((154331/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(144503/250000)),((62493/125000),(857179/1000000)),((359493/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590043/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmmmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((410281/1000000),(10993/12500)),((109453/1000000),(520417/1000000)),((155707/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(283433/500000)),((252513/500000),(857179/1000000)),((369739/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590007/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmmmp : List Cut := [
   ⟨2,3,true,(410281/1000000)⟩,
   ⟨4,11,false,(590007/1000000)⟩,
   ⟨1,8,true,(252513/500000)⟩,
   ⟨5,7,false,(283433/500000)⟩,
   ⟨0,9,true,(369739/1000000)⟩,
   ⟨6,5,true,(155647/1000000)⟩,
   ⟨7,4,true,(109453/1000000)⟩,
   ⟨3,4,false,(520417/1000000)⟩,
   ⟨6,5,true,(155707/1000000)⟩]

theorem midRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : midRootppppmmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmp) : boxRootppppmmmmp.Holds x := by
  have hb := midRootppppmmmmp_sound S hp
  have hf := factorsRootppppmmmmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((410281/1000000),(10993/12500)),((109453/1000000),(520417/1000000)),((155707/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(283433/500000)),((252513/500000),(857179/1000000)),((369739/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590007/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmmmp.drop 0).take 9) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
