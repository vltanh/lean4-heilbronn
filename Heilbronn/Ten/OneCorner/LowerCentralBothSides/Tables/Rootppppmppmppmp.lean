module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmppmppm

/-! Exact signed and affine deductions for rootppppmppmppmp. -/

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

def pathRootppppmppmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) true,Bracket.fact (4,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (1,6,8) false,Bracket.fact (6,8,9) true]

def inputRootppppmppmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : inputRootppppmppmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp))) (boxRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootppppmppmppmp : List SignStep := [
   .box (0,6,9) true (-4876680011/250000000000),
   .box (0,7,8) false (2660916517/125000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (12843022311/500000000000),
   .box (4,5,8) true (20278688263/250000000000),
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
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 2 8 true ⟨(6,7,9),[],8,Bracket.fact (6,7,8) false⟩,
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
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,6) true),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true)]

def tableRootppppmppmppmp : List SFact := conclusions (initial ++ pathRootppppmppmppmp) traceRootppppmppmppmp

theorem signsRootppppmppmppmp_checked :
    replaySigns inputRootppppmppmppmp (initial ++ pathRootppppmppmppmp) traceRootppppmppmppmp = some tableRootppppmppmppmp := by decide +kernel

theorem signsRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : AllHold (SFact.Holds V) tableRootppppmppmppmp :=
  S.stage_signs hp (inputRootppppmppmppmp_sound S hp) signsRootppppmppmppmp_checked

def seedsRootppppmppmppmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 0,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.ancestor ⟨23,true,(78889/500000)⟩ 1,(78889/500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 3,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.ancestor ⟨89,true,(428087/1000000)⟩ 4,(428087/1000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 5,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨145,true,(121673/1000000)⟩ 6,(121673/1000000)),
   (.cost (1,4,8) false [6,7],(347/500)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(102823/1000000)⟩ 7,(102823/1000000)),
   (.ancestor ⟨157,true,(98703/1000000)⟩ 8,(98703/1000000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 9,(124599/1000000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(99919/1000000)⟩ 10,(99919/1000000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.ancestor ⟨169,true,(100643/1000000)⟩ 11,(100643/1000000)),
   (.ancestor ⟨235,true,(761/2500)⟩ 12,(761/2500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 13,(60101/500000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨456,true,(157141/500000)⟩ 14,(157141/500000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,5,8) true [6,7],(347/500)),
   (.ancestor ⟨459,true,(25669/200000)⟩ 15,(25669/200000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [7],(279/1000)),
   (.ancestor ⟨567,true,(64141/500000)⟩ 16,(64141/500000)),
   (.ancestor ⟨568,true,(48391/500000)⟩ 17,(48391/500000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 18,(12089/15625)),
   (.ancestor ⟨16,false,(752601/1000000)⟩ 19,(752601/1000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,8) true .box,(104733269949/250000000000)),
   (.cap (0,3,5) true .box,(7008411/12500000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.cap (0,5,8) false .box,(58881827321/100000000000)),
   (.cap (0,7,8) false .box,(833863297589/1000000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.cap (1,8,9) true .box,(166052185937/250000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,4,8) false .box,(37694217393/62500000000)),
   (.cap (2,5,8) false .box,(124476026829/250000000000)),
   (.cap (3,4,5) true .box,(11076604941/15625000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (3,5,8) true .box,(6921894029/10000000000)),
   (.cap (4,5,8) true .box,(79594921279/100000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000)),
   (.cap (5,8,9) true .box,(19567232521/25000000000))]

def ancestorsRootppppmppmppmp : Array Endpoint := #[
   ⟨18,true,(404027/1000000)⟩,
   ⟨23,true,(78889/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨89,true,(428087/1000000)⟩,
   ⟨135,true,(148193/1000000)⟩,
   ⟨145,true,(121673/1000000)⟩,
   ⟨156,true,(102823/1000000)⟩,
   ⟨157,true,(98703/1000000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨167,true,(99919/1000000)⟩,
   ⟨169,true,(100643/1000000)⟩,
   ⟨235,true,(761/2500)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨456,true,(157141/500000)⟩,
   ⟨459,true,(25669/200000)⟩,
   ⟨567,true,(64141/500000)⟩,
   ⟨568,true,(48391/500000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨16,false,(752601/1000000)⟩]

theorem seedsRootppppmppmppmp_checked :
    (seedsRootppppmppmppmp.all (fun (b,v) => b.check inputRootppppmppmppmp tableRootppppmppmppmp ancestorsRootppppmppmppmp v)) = true := by decide +kernel

private theorem ancestorRootppppmppmppmpValue0 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue1 :
    recordAt recordsGlobalFinal 144 = (⟨23,true,(78889/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue3 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue4 :
    recordAt recordsGlobalFinal 121 = (⟨89,true,(428087/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue5 :
    recordAt recordsGlobalFinal 128 = (⟨135,true,(148193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue6 :
    recordAt recordsGlobalFinal 133 = (⟨145,true,(121673/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue7 :
    recordAt recordsRootppppmppmppm 71 = (⟨156,true,(102823/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue8 :
    recordAt recordsRootppppmppmppm 72 = (⟨157,true,(98703/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue9 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue10 :
    recordAt recordsRootppppmppmppm 77 = (⟨167,true,(99919/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue11 :
    recordAt recordsRootppppmppmppm 59 = (⟨169,true,(100643/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue12 :
    recordAt recordsRootppppmppmppm 85 = (⟨235,true,(761/2500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue13 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue14 :
    recordAt recordsRootppppmppmppm 83 = (⟨456,true,(157141/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue15 :
    recordAt recordsRootppppmppmppm 68 = (⟨459,true,(25669/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue16 :
    recordAt recordsRootppppmppmppm 80 = (⟨567,true,(64141/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue17 :
    recordAt recordsRootppppmppmppm 53 = (⟨568,true,(48391/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue18 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmppmppmpValue19 :
    recordAt recordsRootppppmppmppm 41 = (⟨16,false,(752601/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : RecordsHold A ancestorsRootppppmppmppmp := by
  intro i hi
  have h : i < 20 := hi
  interval_cases i
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 135)
  · change (⟨23,true,(78889/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 144)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 123)
  · change (⟨89,true,(428087/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 121)
  · change (⟨135,true,(148193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 128)
  · change (⟨145,true,(121673/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 133)
  · change (⟨156,true,(102823/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue7 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 71)
  · change (⟨157,true,(98703/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue8 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 72)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 131)
  · change (⟨167,true,(99919/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue10 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 77)
  · change (⟨169,true,(100643/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue11 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 59)
  · change (⟨235,true,(761/2500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue12 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 85)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue13 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 136)
  · change (⟨456,true,(157141/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue14 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 83)
  · change (⟨459,true,(25669/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue15 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 68)
  · change (⟨567,true,(64141/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue16 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 80)
  · change (⟨568,true,(48391/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue17 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 53)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue18 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 120)
  · change (⟨16,false,(752601/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmppmppmpValue19 ▸ (S.area_record (recordsRootppppmppmppm_sound S (scope_sound (earlier := pathRootppppmppmppm) (later := pathRootppppmppmppmp) (by decide +kernel) hp)) 41)

def stepsRootppppmppmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [26,27,55],⟨178,true,(285919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,28,57],⟨189,true,(286643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [79,27,57],⟨169,false,(478209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [86,48,54],⟨456,false,(75771/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [53,54,55],⟨578,true,(19879/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,8⟩)) [33,2,20,7,73],⟨48,true,(35717/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,5,7,8⟩)) [50,19,44,20,86],⟨147,true,(11913/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [44,48,45,47,92],⟨478,true,(120743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,89,9,71],⟨128,true,(16707/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [52,27,20,57,79],⟨468,true,(27247/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 5 1 6 8 9)) [27,46,57,19,90,43,86],⟨169,true,(71197/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 3 5 6)) [17,98,40,20,22,39,86],⟨136,true,(59233/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [38,18,95],⟨134,true,(35163/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,6,8,9))) [27,99,57],⟨189,true,(164197/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,7,8,9))) [96,51,58],⟨489,true,(306743/1000000)⟩⟩,
   ⟨.support (.quad (4,8,2,5) [6,7] false (.standard 1)) [45,81],⟨245,true,(6293/31250)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [101],⟨123,false,(89837/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [59,16,8,3,64,105],⟨235,false,(168521/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [61,22,12,3,9,97,35],⟨258,true,(12769/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,1),5,4,9,false⟩) [62,24,13,3,11,21,103],⟨459,true,(16051/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,42,27,100,16,29,107],⟨256,true,(119801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,0,1,false⟩) [79,57,99,27,62,63],⟨16,false,(689503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,1,4,false⟩) [79,57,99,27,77,21],⟨146,false,(297071/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,5,true⟩) [79,57,99,27,19,86,108],⟨456,false,(538043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,8,true⟩) [79,57,99,27,20,103],⟨468,true,(3503/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,9,true⟩) [79,57,99,27,78,87],⟨469,false,(70441/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,54,42,40,18,23,89],⟨167,true,(59843/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [112,53,47,44,45,113],⟨478,true,(9011/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,54,113,43,21,25,102],⟨169,true,(37189/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,0,8,true⟩) [86,93,116,44,69,70],⟨78,false,(31239/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,4,true⟩) [86,93,116,44,19,20],⟨147,true,(103127/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,8,true⟩) [86,93,116,44,77,24],⟨178,false,(569459/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,93,116,44,21,25,102],⟨179,true,(120503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [86,93,116,44,80,106,32],⟨237,false,(140849/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,8,true⟩) [86,93,116,44,81,82],⟨278,false,(32099/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,5,8,true⟩) [86,93,116,44,86],⟨578,false,(279387/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,4,9,true⟩) [114,56,51,47,114],⟨479,false,(47191/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [87,58,51,116,19,24,25],⟨157,true,(807/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,4,8,true⟩) [124,55,54,53,45,116],⟨468,true,(70239/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [110,3,12],⟨156,false,(503503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [38,18,119],⟨134,true,(289127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [47,119,115],⟨146,true,(315813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [115,27,55],⟨178,true,(152843/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,117,57],⟨189,true,(74389/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,109,40],⟨235,true,(305801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [116,51,58],⟨489,true,(5159/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,5,6,7,8⟩)) [44,127,45,47,112],⟨478,true,(72119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,131,9,118],⟨128,true,(90369/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,5,6⟩)) [45,27,127,24,77],⟨568,true,(12161/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [134,27,20,57,79],⟨468,true,(143401/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,37,119,77],⟨279,true,(106639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,132,56,136,139,27,120],⟨269,true,(4307/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 3 5 6)) [17,138,40,20,22,39,86],⟨136,true,(119801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,121,4,51,77],⟨79,true,(117329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,140,57],⟨289,true,(11747/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,7,8,9))) [135,51,58],⟨489,true,(165119/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [53,137,55],⟨578,true,(31857/100000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [49,112],⟨459,true,(132261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [129],⟨123,false,(710873/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [59,16,8,3,64,147],⟨235,false,(84143/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [110,22,12,3,9,136,35],⟨258,true,(52417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,42,27,141,16,133,149],⟨256,true,(301/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,5,8,false⟩) [77,138,27,130,24,45],⟨568,true,(2443/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,2,false⟩) [77,135,131,119,0,7,9],⟨27,true,(60697/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,5,true⟩) [79,57,117,27,19,86,146],⟨456,false,(537503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,8,true⟩) [79,57,117,27,20,144],⟨468,true,(143409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [122,41,34,30,16,17,126],⟨156,true,(10341/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [123,55,35,34,10,142,14],⟨69,true,(44047/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,151,42,40,18,126,131],⟨167,true,(122633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [153,53,47,44,45,154],⟨478,true,(14489/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,151,154,43,21,25,132],⟨169,true,(203141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,0,8,true⟩) [86,145,158,44,69,70],⟨78,false,(780641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,4,true⟩) [86,145,158,44,19,20],⟨147,true,(25809/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,8,true⟩) [86,145,158,44,77,24],⟨178,false,(568591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,145,158,44,21,25,132],⟨179,true,(15699/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [86,145,158,44,80,148,32],⟨237,false,(140727/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,8,true⟩) [86,145,158,44,81,82],⟨278,false,(513489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [155,3,12],⟨16,true,(28941/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [38,18,161],⟨134,true,(72309/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [47,161,157],⟨146,true,(318869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [157,27,55],⟨178,true,(308633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,159,57],⟨189,true,(389141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,150,40],⟨235,true,(383/1250)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [158,51,58],⟨489,true,(33089/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,169,9,160],⟨128,true,(181167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,5,6⟩)) [45,27,154,24,77],⟨568,true,(97721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [172,27,20,57,79],⟨468,true,(143501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,143,161,77],⟨279,true,(13559/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 8)) [152,27,36,166,9,157,160],⟨126,true,(18371/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,170,56,173,176,27,162],⟨269,true,(55511/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 3 5 6)) [17,175,40,20,155,39,86],⟨136,true,(7493/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,42,6,27,1,35,147],⟨68,true,(126243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,163,4,51,77],⟨79,true,(29871/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,8,9))) [180,156,57],⟨89,true,(219739/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,178,57],⟨289,true,(148511/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,7,8))) [53,174,55],⟨578,true,(319003/1000000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [49,153],⟨459,true,(16551/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [167],⟨123,false,(177691/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [59,16,8,3,64,186],⟨235,false,(673131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [110,155,12,3,9,173,35],⟨258,true,(104891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,5,false⟩) [186,30,179,177,3,65,68],⟨56,false,(18783/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [75,38,161,18,155,40,43],⟨567,true,(128371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,42,27,179,16,171,188],⟨256,true,(60241/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [111,47,157,161,60,110],⟨17,false,(318981/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),6,5,8,false⟩) [77,175,27,168,24,45],⟨568,true,(19547/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,2,false⟩) [77,158,169,161,0,7,9],⟨27,true,(244069/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,5,true⟩) [79,57,159,27,19,86,185],⟨456,false,(537483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [164,41,34,30,16,17,126],⟨156,true,(103419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [165,55,35,34,10,181,182],⟨69,true,(55923/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,193,42,40,18,126,169],⟨167,true,(123029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [195,190,47,44,45,175],⟨478,true,(144911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,175,43,21,25,170],⟨169,true,(209931/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,0,8,true⟩) [86,184,199,44,69,70],⟨78,false,(780631/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,4,true⟩) [86,184,199,44,19,20],⟨147,true,(103239/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,8,true⟩) [86,184,199,44,77,24],⟨178,false,(284283/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,184,199,44,21,25,170],⟨179,true,(127601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [86,184,199,44,80,187,32],⟨237,false,(281437/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,8,true⟩) [86,184,199,44,81,82],⟨278,false,(513487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [196,3,12],⟨16,true,(289419/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [38,18,202],⟨134,true,(289239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [198,27,55],⟨178,true,(309029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,200,57],⟨189,true,(395931/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,191,40],⟨235,true,(153241/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,8) 6)) [40,42,193],⟨358,true,(56747/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [44,47,190],⟨456,true,(314371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [199,51,58],⟨489,true,(330911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [190,193,55],⟨578,true,(159553/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,209,9,201],⟨128,true,(5663/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,1,4,6,9⟩)) [214,27,20,57,79],⟨468,true,(8969/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,183,202,77],⟨279,true,(54441/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 8)) [194,27,36,207,9,198,201],⟨126,true,(147173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,210,56,216,218,27,203],⟨269,true,(112213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 3 5 6)) [17,217,40,20,196,39,86],⟨136,true,(119889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,42,6,27,1,35,186],⟨68,true,(126263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,204,4,51,77],⟨79,true,(24067/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,8,9))) [222,197,57],⟨89,true,(88591/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,220,57],⟨289,true,(298213/1000000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [49,195],⟨459,true,(132413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [208],⟨123,false,(710761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [59,16,8,3,64,227],⟨235,false,(67313/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [110,196,12,3,9,216,35],⟨258,true,(52449/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [227,30,221,219,227],⟨126,false,(31117/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [75,38,202,18,196,40,213],⟨567,true,(64193/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,3),6,2,5,true⟩) [76,42,27,221,16,211,229],⟨256,true,(120493/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,2,false⟩) [77,199,209,202,0,7,9],⟨27,true,(122113/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,9),6,4,5,true⟩) [79,57,200,27,19,86,226],⟨456,false,(268741/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,1,5,false⟩) [205,41,34,30,16,17,126],⟨156,true,(5171/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [206,55,35,34,10,223,224],⟨69,true,(7027/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,193,42,40,18,126,209],⟨167,true,(61541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,2,true⟩) [234,231,47,44,73,16,230],⟨127,false,(322579/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,4,8,true⟩) [234,231,47,44,45,217],⟨478,true,(9057/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,5,6,true⟩) [234,231,47,44,234],⟨567,false,(175741/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,213,21,25,210],⟨169,true,(106323/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,4,true⟩) [86,215,239,44,19,20],⟨147,true,(2581/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,8,true⟩) [86,215,239,44,77,24],⟨178,false,(142141/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,215,239,44,21,25,210],⟨179,true,(64197/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,8,true⟩) [86,215,239,44,81,82],⟨278,false,(256743/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,5,8,true⟩) [86,215,239,44,86],⟨578,false,(279019/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [235,3,12],⟨16,true,(14471/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,236,57],⟨89,true,(444127/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [38,18,242],⟨134,true,(7231/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [237,27,55],⟨178,true,(154541/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,241,57],⟨189,true,(199323/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [30,232,40],⟨235,true,(306493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [245,34,55],⟨268,false,(163743/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [44,47,231],⟨456,true,(157193/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,8,9) 7)) [239,51,58],⟨489,true,(10341/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [231,193,55],⟨578,true,(319121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,250,9,201],⟨128,true,(90611/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,225,242,77],⟨279,true,(109029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 8)) [233,27,36,247,9,237,201],⟨126,true,(73599/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,251,56,257,258,27,243],⟨269,true,(56341/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,244,4,51,77],⟨79,true,(120671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,260,57],⟨289,true,(149341/500000)⟩⟩,
   ⟨.support (.pentagon (4,9,1,5,6) true) [49,234],⟨459,true,(66207/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [249],⟨123,false,(17769/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,1,2,false⟩) [110,235,12,3,59,259],⟨125,false,(54513/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,2,8,false⟩) [110,235,12,3,9,257,35],⟨258,true,(104899/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,2,true⟩) [264,30,221,259,264],⟨126,false,(497871/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [75,38,242,18,16,252,104],⟨257,true,(145727/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [75,38,242,18,235,40,254],⟨567,true,(128389/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,2,false⟩) [77,239,250,242,0,7,9],⟨27,true,(244247/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,2,true⟩) [245,55,35,34,66,67],⟨26,false,(34981/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,261,248],⟨69,true,(225291/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,193,42,40,18,126,250],⟨167,true,(12309/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,254,21,25,251],⟨169,true,(53431/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,256,239,44,21,25,251],⟨179,true,(16089/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,272,57],⟨89,true,(222277/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [273,27,55],⟨178,true,(30909/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,274,57],⟨189,true,(99931/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,6) 7)) [44,47,269],⟨456,true,(314389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (4,5,8) 6)) [86,279,193],⟨468,false,(191913/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,7,8) 6)) [269,193,55],⟨578,true,(79781/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [31,1,18,6,264],⟨37,true,(14249/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨8,0,1,2,7⟩)) [36,4,277,9,201],⟨128,true,(181223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,262,242,77],⟨279,true,(54543/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 2 7 8)) [270,27,36,247,9,273,201],⟨126,true,(73601/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,278,56,283,284,27,243],⟨269,true,(28217/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,41,6,273,1,34,264],⟨67,true,(132943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,275,4,51,77],⟨79,true,(24161/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,286,57],⟨289,true,(74717/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,5,7,8))) [44,86,281],⟨478,false,(191913/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,7,false⟩) [59,16,8,3,282,18,31],⟨357,true,(131583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,9,false⟩) [111,47,273,242,78,91],⟨179,false,(379911/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,288,276],⟨69,true,(112727/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,5,8),6,1,7,true⟩) [85,193,42,40,18,126,277],⟨167,true,(123091/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,6,8,true⟩) [234,269,47,44,280,193],⟨678,false,(234089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,278],⟨169,true,(214151/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,0,1,true⟩) [86,281,239,44,2,3,4],⟨17,true,(171083/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,278],⟨179,true,(64419/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,2,3,true⟩) [86,281,239,44,80,228,32],⟨237,false,(112573/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,3,8,false⟩) [86,281,239,44,84,85],⟨378,false,(135543/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,8,7),6,4,7,true⟩) [246,55,193,269,44,290],⟨467,false,(237137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,293,57],⟨89,true,(444717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [47,242,294],⟨146,true,(319331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,7,8) 6)) [294,27,55],⟨178,true,(309091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,296,57],⟨189,true,(400151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,289,242,77],⟨279,true,(109109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,305,56,283,306,27,243],⟨269,true,(56471/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,298,4,51,77],⟨79,true,(120859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,307,57],⟨289,true,(149471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,308,302],⟨69,true,(112759/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,305],⟨169,true,(2679/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,305],⟨179,true,(16111/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,310,57],⟨89,true,(444781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,311,57],⟨189,true,(1251/3125)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,309,242,77],⟨279,true,(54559/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,314,56,283,315,27,243],⟨269,true,(112971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,312,4,51,77],⟨79,true,(1511/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,316,57],⟨289,true,(298971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,317,313],⟨69,true,(225543/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,314],⟨169,true,(214387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,314],⟨179,true,(128907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,319,57],⟨89,true,(222403/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,320,57],⟨189,true,(400387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,318,242,77],⟨279,true,(109121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,323,56,283,324,27,243],⟨269,true,(56491/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,321,4,51,77],⟨79,true,(15111/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,325,57],⟨289,true,(149491/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,326,322],⟨69,true,(225553/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,323],⟨169,true,(214413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,323],⟨179,true,(25783/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,328,57],⟨89,true,(27801/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,329,57],⟨189,true,(400413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,327,242,77],⟨279,true,(109123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,330,4,51,77],⟨79,true,(120891/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,334,331],⟨69,true,(56389/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,332],⟨169,true,(214423/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,332],⟨179,true,(64459/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,335,57],⟨89,true,(444819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,336,57],⟨189,true,(400423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,339,56,283,333,27,243],⟨269,true,(112989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 4 5 6 9)) [279,339,49,24,263,27,77],⟨569,true,(205101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,337,4,51,77],⟨79,true,(120893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,340,57],⟨289,true,(298989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [193,341,57],⟨589,true,(98959/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,342,338],⟨69,true,(112779/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,8,9,false⟩) [234,269,47,44,87,344,57],⟨789,false,(380841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,339],⟨169,true,(214427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,8,9) 6)) [222,345,57],⟨89,true,(444821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,347,57],⟨189,true,(400427/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 4 2 7 8 9)) [36,21,58,15,343,242,77],⟨279,true,(27281/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,7),6,7,9,true⟩) [243,55,27,294,292,346],⟨679,false,(63679/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,349],⟨169,true,(214429/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),7,1,9,true⟩) [86,281,239,44,21,25,349],⟨179,true,(3223/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,352,57],⟨189,true,(400429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,8⟩)) [343,5,354,10,72],⟨129,true,(179923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 2 6 7 9)) [34,354,56,283,350,27,243],⟨269,true,(11299/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 4 8)) [2,58,94,353,4,51,77],⟨79,true,(60447/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [35,356,57],⟨289,true,(29899/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,7),6,0,9,true⟩) [245,55,35,34,10,357,348],⟨69,true,(225559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,8),6,1,9,true⟩) [86,193,217,279,21,25,354],⟨169,true,(21443/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,2,false⟩) [87,58,51,239,15,283,355],⟨127,true,(25757/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,8,9) 6)) [27,360,57],⟨189,true,(40043/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 4 5 6 9)) [279,362,49,24,263,27,77],⟨569,true,(12819/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (5,6,8,9))) [193,363,57],⟨589,true,(395839/1000000)⟩⟩]

def recordsRootppppmppmppmp : Array Endpoint := recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 276

private theorem areaRootppppmppmppmpSlice0 :
    runArea tableRootppppmppmppmp (seedRecords seedsRootppppmppmppmp) ((stepsRootppppmppmppmp.drop 0).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 20) := by decide +kernel

private theorem areaRootppppmppmppmpSlice1 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 20) ((stepsRootppppmppmppmp.drop 20).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 40) := by decide +kernel

private theorem areaRootppppmppmppmpSlice2 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 40) ((stepsRootppppmppmppmp.drop 40).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 60) := by decide +kernel

private theorem areaRootppppmppmppmpSlice3 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 60) ((stepsRootppppmppmppmp.drop 60).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 80) := by decide +kernel

private theorem areaRootppppmppmppmpSlice4 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 80) ((stepsRootppppmppmppmp.drop 80).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 100) := by decide +kernel

private theorem areaRootppppmppmppmpSlice5 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 100) ((stepsRootppppmppmppmp.drop 100).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 120) := by decide +kernel

private theorem areaRootppppmppmppmpSlice6 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 120) ((stepsRootppppmppmppmp.drop 120).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 140) := by decide +kernel

private theorem areaRootppppmppmppmpSlice7 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 140) ((stepsRootppppmppmppmp.drop 140).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 160) := by decide +kernel

private theorem areaRootppppmppmppmpSlice8 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 160) ((stepsRootppppmppmppmp.drop 160).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 180) := by decide +kernel

private theorem areaRootppppmppmppmpSlice9 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 180) ((stepsRootppppmppmppmp.drop 180).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 200) := by decide +kernel

private theorem areaRootppppmppmppmpSlice10 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 200) ((stepsRootppppmppmppmp.drop 200).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 220) := by decide +kernel

private theorem areaRootppppmppmppmpSlice11 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 220) ((stepsRootppppmppmppmp.drop 220).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 240) := by decide +kernel

private theorem areaRootppppmppmppmpSlice12 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 240) ((stepsRootppppmppmppmp.drop 240).take 20) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 260) := by decide +kernel

private theorem areaRootppppmppmppmpSlice13 :
    runArea tableRootppppmppmppmp (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 260) ((stepsRootppppmppmppmp.drop 260).take 16) =
      some (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 276) := by decide +kernel

theorem recordsRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : RecordsHold A recordsRootppppmppmppmp := by
  have hsigns := signsRootppppmppmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmppmppmp_sound S hp) (ancestorsRootppppmppmppmp_sound S hp) seedsRootppppmppmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 20) :=
    S.run_area hsigns hbase areaRootppppmppmppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 40) :=
    S.run_area hsigns h0 areaRootppppmppmppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 60) :=
    S.run_area hsigns h1 areaRootppppmppmppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 80) :=
    S.run_area hsigns h2 areaRootppppmppmppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 100) :=
    S.run_area hsigns h3 areaRootppppmppmppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 120) :=
    S.run_area hsigns h4 areaRootppppmppmppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 140) :=
    S.run_area hsigns h5 areaRootppppmppmppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 160) :=
    S.run_area hsigns h6 areaRootppppmppmppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 180) :=
    S.run_area hsigns h7 areaRootppppmppmppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 200) :=
    S.run_area hsigns h8 areaRootppppmppmppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 220) :=
    S.run_area hsigns h9 areaRootppppmppmppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 240) :=
    S.run_area hsigns h10 areaRootppppmppmppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 260) :=
    S.run_area hsigns h11 areaRootppppmppmppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootppppmppmppmp stepsRootppppmppmppmp 276) :=
    S.run_area hsigns h12 areaRootppppmppmppmpSlice13
  exact h13

def factorsRootppppmppmppmp : List PhysicalFactor := [
   ⟨.quadArea (1,0,6,9) false (.original (.scalar 110)) [5] 247 5 360 359,[((-1345803/50000000),[]),((-10077/20000),[0,6]),((689503/1000000),[0,12]),((10077/20000),[6,13]),((-10077/20000),[7,12])]⟩,
   ⟨.quadArea (8,7,5,2) false (.original (.scalar 246)) [6] 281 36 266 268,[((-15286616573/1000000000000),[]),((-449/1000),[1,5]),((-54519/500000),[1,9]),((279019/500000),[1,11]),((-449/1000),[4,11]),((449/1000),[5,10]),((-54519/500000),[8,11]),((54519/500000),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),6,0,2,false⟩,77,217,303,27,0,9,7⟩,[((-167100624723/6250000000000),[]),((-8969/62500),[0,1]),((-93/1000),[1]),((5270749661/6250000000),[1,7]),((-319331/1000000),[1,11])]⟩,
   ⟨.barycentric ⟨⟨(1,8,4),7,0,1,true⟩,77,239,242,304,0,4,2⟩,[((-309091/1000000),[0,3]),((5270749661/6250000000),[0,8]),((-2581/25000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(2,3,7),6,0,1,true⟩,299,41,34,30,0,1,297⟩,[((-9712895159/200000000000),[]),((-93/1000),[0]),((-93/1000),[0,1]),((112573/200000),[0,6]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,5),7,0,1,true⟩,83,44,291,38,1,2,3⟩,[((-284318231319/7812500000000),[]),((-93/1000),[0]),((-131583/1000000),[0,3]),((-93/1000),[0,4]),((11076604941/15625000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(4,5,8),6,0,1,true⟩,86,193,217,279,2,3,4⟩,[((-2234987278947/100000000000000),[]),((-19547/200000),[0,3]),((-8969/62500),[0,4]),((79594921279/100000000000),[0,6]),((-314389/1000000),[0,10])]⟩,
   ⟨.barycentric ⟨⟨(4,5,8),7,0,1,true⟩,86,281,239,44,2,3,4⟩,[((-2221892878947/100000000000000),[]),((-79781/250000),[0,3]),((-9057/62500),[0,4]),((79594921279/100000000000),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.endpoint (1,2,3) true 264,[((17769/25000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,5,6) true 128,[((503503/1000000),[]),(1,[0,4]),((-1),[0,6]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,6,7) true 240,[((175741/500000),[]),((-1),[4,7]),(1,[4,9]),(1,[5,6]),((-1),[5,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (6,7,8) false 295,[((234089/1000000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,6) true 30,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,8) false 33,[((-60101/500000),[]),((-1),[1]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (2,7,8) false 36,[((-279/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,6,7) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (3,5,8) true 212,[((-56747/200000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 239,[((-9057/62500),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,7,9) false 51,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,5,7) true 44,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (4,5,8) true 45,[((-347/500),[]),(1,[3,5]),((-1),[3,11]),((-1),[4]),(1,[4,11]),((-1),[5,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,7) false 47,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,8) true 217,[((-8969/62500),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,9) false 49,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 249,[((17769/25000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,4,8) false 20,[((-347/500),[]),(1,[0,3]),((-1),[0,10]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 304,[((-309091/1000000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,6,8) false 27,[((-93/1000),[]),(1,[0,6]),((-1),[0,10]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,6) false 12,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (0,6,7) true 287,[((-132943/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (7,8,9) false 58,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,8) false 55,[((-93/1000),[]),((-1),[6,9]),(1,[6,11]),(1,[7,8]),((-1),[7,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (6,7,9) true 56,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) true 57,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (6,8,3,4,7) true true (.original (.scalar 301)),[((1023/1000),[3,7]),((-1023/1000),[3,11]),((-1023/1000),[6]),((785863/1000000),[6,9]),((237137/1000000),[6,11]),((-785863/1000000),[7,8]),((-237137/1000000),[7,10]),((785863/1000000),[8,11]),((-785863/1000000),[9,10]),((1023/1000),[10])]⟩,
   ⟨.pentagon (6,8,3,4,9) true true (.original (.scalar 114)),[((1023/1000),[3,7]),((-1023/1000),[3,11]),((-1023/1000),[6]),((70441/125000),[6,11]),((28717/62500),[6,13]),((-70441/125000),[7,10]),((-28717/62500),[7,12]),((1023/1000),[10]),((-28717/62500),[10,13]),((28717/62500),[11,12])]⟩,
   ⟨.pentagon (2,6,7,9,1) true false (.original (.scalar 267)),[((525129/1000000),[0,1]),((-1023/1000),[0,6]),((497871/1000000),[0,12]),((-525129/1000000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.pentagon (2,7,9,1,5) true true (.original (.scalar 265)),[((-1023/1000),[0,1]),((1023/1000),[0,8]),((47787/100000),[1,5]),((54513/100000),[1,9]),((47787/100000),[4,9]),((-47787/100000),[5,8])]⟩,
   ⟨.pentagon (9,1,5,7,4) true true (.original (.scalar 125)),[((20171/31250),[0,3]),((-1023/1000),[0,8]),((47191/125000),[0,12]),((-20171/31250),[3,13]),((1023/1000),[8,13]),((-1023/1000),[9,12]),((20171/31250),[12])]⟩,
   ⟨.pentagon (6,7,9,1,5) true true (.original (.scalar 128)),[((-1023/1000),[0,6]),((1023/1000),[0,8]),((-519497/1000000),[4,7]),((519497/1000000),[4,9]),((519497/1000000),[5,6]),((-519497/1000000),[5,8]),((503503/1000000),[6,9]),((-503503/1000000),[7,8])]⟩,
   ⟨.pentagon (6,5,0,2,8) true true (.original (.scalar 253)),[((-1023/1000),[1,5]),((1023/1000),[1,7]),((-163743/500000),[4,7]),((-347757/500000),[4,11]),((163743/500000),[5,6]),((347757/500000),[5,10]),((347757/500000),[6,11]),((-347757/500000),[7,10])]⟩,
   ⟨.pentagon (5,0,2,8,6) true false (.original (.scalar 189)),[((22137/40000),[4,7]),((-22137/40000),[4,11]),((-22137/40000),[5,6]),((22137/40000),[5,10]),((-18783/40000),[6,11]),((18783/40000),[7,10])]⟩,
   ⟨.pentagon (1,0,2,6,7) true false (.original (.scalar 192)),[((192519/500000),[0,6]),((-192519/500000),[0,8]),((318981/500000),[6,9]),((-318981/500000),[7,8])]⟩,
   ⟨.pentagon (7,9,0,2,6) true false (.original (.scalar 351)),[((63679/200000),[1,7]),((140921/200000),[1,9]),((-1023/1000),[1,13]),((-140921/200000),[6,9]),((1023/1000),[6,13]),((140921/200000),[7,8]),((-1023/1000),[7,12])]⟩,
   ⟨.pentagon (7,1,0,8,3) true true (.original (.scalar 300)),[((120207/250000),[0]),((135543/250000),[0,8]),((-1023/1000),[0,10]),((120207/250000),[2,8]),((-1023/1000),[8,11]),((-120207/250000),[9]),((1023/1000),[9,10])]⟩,
   ⟨.relation (.quad (0,3,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.relation (.quad (0,6,7,1) [5] false) true,[((-449/1000),[]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (0,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,2,8,4) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,3]),(1,[1,11]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,4,5) [6,7] false) true,[((-93/125),[]),((-1),[1,5]),(1,[1,11]),(1,[3,5]),((-1),[3,11]),((-1),[4]),(1,[10])]⟩,
   ⟨.relation (.quad (2,8,7,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (4,9,6,8) [7] false) true,[((-449/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10]),((-1),[12])]⟩,
   ⟨.relation (.quad (5,8,7,9) [6] false) true,[((-449/1000),[]),(1,[4,11]),((-1),[4,13]),((-1),[5,10]),(1,[5,12]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.quadSupport (1,2,8,7) true (.original (.scalar 238)) [6] (.opposite [6] [6] 12),[((235421/500000),[0,1]),((-235421/500000),[0,10]),((-279/250),[1,9]),((322579/500000),[1,11]),((-279/250),[8,11]),((279/250),[9,10])]⟩,
   ⟨.quadSupport (1,2,8,9) true (.original (.scalar 74)) [6] (.opposite [6] [6] 12),[((460506923331/1000000000000),[0,1]),((-460506923331/1000000000000),[0,10]),((655493076669/1000000000000),[1,11]),((-279/250),[1,13]),((279/250),[10,13]),((-279/250),[11,12])]⟩,
   ⟨.quadSupport (5,8,7,1) false (.original (.scalar 246)) [6] (.opposite [] [6] (149/20)),[((-279019/500000),[0,4]),((13857/20000),[0,8]),((-33703/250000),[0,10]),((13857/20000),[4,9]),((-33703/250000),[4,11]),((-13857/20000),[5,8]),((33703/250000),[5,10])]⟩,
   ⟨.quadSupport (5,8,9,1) false (.original (.scalar 88)) [6] (.opposite [] [6] (149/20)),[((-19567232521/25000000000),[0,4]),((2245982521/25000000000),[0,10]),((13857/20000),[0,12]),((2245982521/25000000000),[4,11]),((13857/20000),[4,13]),((-2245982521/25000000000),[5,10]),((-13857/20000),[5,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,3,7) [6] true (.standard 0),(1,7,8),(1,3,8),(1,3,7),false,false,true,(2697/5000),304,76⟩,[((-119619806888994887/500000000000000000),[]),((-230309/1000000),[0]),((387005143757/500000000000),[0,8]),((-271850643757/500000000000),[0,10]),((-2697/5000),[2,8]),((309091/1000000),[2,10]),((-117305143757/500000000000),[8,11]),((2697/5000),[9]),((117305143757/500000000000),[9,10]),((-309091/1000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (8,4,9,6) [7] true (.opposite [] [7] (149/20)),(4,6,8),(4,8,9),(6,8,9),true,false,true,(13857/20000),280,255⟩,[((-1984572333/15625000000),[]),((-180969/500000),[3,7]),((-342/15625),[3,11]),((191913/500000),[3,13]),((180969/500000),[6]),((10341/31250),[6,11]),((-13857/20000),[6,13]),((-10341/31250),[7,10]),((13857/20000),[7,12]),((342/15625),[10]),((9657/31250),[10,13]),((-9657/31250),[11,12]),((-191913/500000),[12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,8,6,1) true,(0,1,2),(0,1,6),(0,2,6),false,false,true,(1023/1000),0,110⟩,[((-192371337/1000000000),[]),((-333497/1000000),[0,1]),((279/1000),[0,6]),((1023/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,0) true,(0,2,6),(0,2,9),(2,6,9),true,true,true,(1023/1000),271,10⟩,[((-13113082603/62500000000),[]),((374863/1000000),[1,7]),((-57913/125000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,7,9,1) true,(1,2,6),(1,2,9),(2,6,9),true,true,true,(1023/1000),285,74⟩,[((-48244945935915069/500000000000000000),[]),((220304923331/1000000000000),[0,1]),((-367506923331/1000000000000),[0,6]),((73601/500000),[0,12]),((655493076669/1000000000000),[1,7]),((-437899/500000),[1,13]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩]

def polynomialsRootppppmppmppmp : List Polynomial := factorsRootppppmppmppmp.map PhysicalFactor.polynomial

theorem factorsRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : ∀ p ∈ polynomialsRootppppmppmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmppmppmp_sound S hp) (signsRootppppmppmppmp_sound S hp) (recordsRootppppmppmppmp_sound S hp)
  decide +kernel

def midRootppppmppmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(307829/500000)),((2141/15625),(599997/1000000)),((92959/250000),(171459/200000)),((115743/500000),(63941/100000)),((271839/1000000),(394689/500000)),((62237/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(119091/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmppmppmp : Box := [((149269/250000),(215749/250000)),((149269/250000),(780621/1000000)),((26209/62500),(796159/1000000)),((149269/250000),(780621/1000000)),((26941/250000),(25471/125000)),((78373/500000),(552421/1000000)),((13783/25000),(397879/500000)),((297271/1000000),(575667/1000000)),((99119/250000),(660691/1000000)),((120243/200000),(86261/100000)),((179939/200000),1),((23651/200000),(230447/1000000)),((107619/1000000),(362577/1000000)),((417837/500000),1)]

def cutsRootppppmppmppmp : List Cut := [
   ⟨27,3,true,(525981/1000000)⟩,
   ⟨27,11,false,(275539/1000000)⟩,
   ⟨26,2,false,(875283/1000000)⟩,
   ⟨15,1,false,(866519/1000000)⟩,
   ⟨22,8,false,(754469/1000000)⟩,
   ⟨21,4,false,(54929/250000)⟩,
   ⟨21,10,true,(881863/1000000)⟩,
   ⟨29,9,true,(258637/500000)⟩,
   ⟨23,6,false,(830741/1000000)⟩,
   ⟨34,5,true,(35351/250000)⟩,
   ⟨40,1,true,(525981/1000000)⟩,
   ⟨40,3,false,(866519/1000000)⟩,
   ⟨67,9,true,(545481/1000000)⟩,
   ⟨69,7,true,(251099/1000000)⟩,
   ⟨70,6,true,(77531/200000)⟩,
   ⟨71,6,true,(78911/200000)⟩,
   ⟨2,7,true,(27679/100000)⟩,
   ⟨3,8,true,(300739/1000000)⟩,
   ⟨4,6,true,(79979/200000)⟩,
   ⟨5,8,true,(301039/1000000)⟩,
   ⟨6,6,true,(92777/200000)⟩,
   ⟨7,8,true,(182449/500000)⟩,
   ⟨31,11,true,(4293/40000)⟩,
   ⟨27,3,true,(527951/1000000)⟩,
   ⟨27,11,false,(67943/250000)⟩,
   ⟨26,2,false,(873987/1000000)⟩,
   ⟨28,0,false,(438881/500000)⟩,
   ⟨17,2,true,(397901/1000000)⟩,
   ⟨33,4,true,(105951/1000000)⟩,
   ⟨24,7,false,(316643/500000)⟩,
   ⟨15,1,false,(409961/500000)⟩,
   ⟨22,8,false,(731129/1000000)⟩,
   ⟨21,4,false,(108733/500000)⟩,
   ⟨21,10,true,(884059/1000000)⟩,
   ⟨23,6,false,(813903/1000000)⟩,
   ⟨34,5,true,(30059/200000)⟩,
   ⟨40,1,true,(527951/1000000)⟩,
   ⟨40,3,false,(409961/500000)⟩,
   ⟨67,9,true,(139139/250000)⟩,
   ⟨58,12,false,(107949/250000)⟩,
   ⟨2,7,true,(139733/500000)⟩,
   ⟨6,6,true,(46511/100000)⟩,
   ⟨7,8,true,(366061/1000000)⟩,
   ⟨31,11,true,(4537/40000)⟩,
   ⟨32,12,true,(105951/1000000)⟩,
   ⟨27,3,true,(107143/200000)⟩,
   ⟨27,11,false,(128599/500000)⟩,
   ⟨26,2,false,(54311/62500)⟩,
   ⟨28,0,false,(869743/1000000)⟩,
   ⟨17,2,true,(405571/1000000)⟩,
   ⟨33,4,true,(6683/62500)⟩,
   ⟨24,7,false,(152307/250000)⟩,
   ⟨15,1,false,(404237/500000)⟩,
   ⟨16,6,true,(49129/100000)⟩,
   ⟨22,8,false,(86213/125000)⟩,
   ⟨21,4,false,(52431/250000)⟩,
   ⟨21,10,true,(111593/125000)⟩,
   ⟨23,6,false,(804411/1000000)⟩,
   ⟨34,5,true,(152761/1000000)⟩,
   ⟨40,1,true,(107143/200000)⟩,
   ⟨40,3,false,(404237/500000)⟩,
   ⟨41,0,true,(107143/200000)⟩,
   ⟨67,9,true,(572941/1000000)⟩,
   ⟨58,12,false,(52267/125000)⟩,
   ⟨2,7,true,(283601/1000000)⟩,
   ⟨7,8,true,(370659/1000000)⟩,
   ⟨31,11,true,(115031/1000000)⟩,
   ⟨32,12,true,(6683/62500)⟩,
   ⟨8,2,false,(431233/500000)⟩,
   ⟨27,3,true,(546051/1000000)⟩,
   ⟨27,11,false,(251581/1000000)⟩,
   ⟨26,2,false,(856281/1000000)⟩,
   ⟨28,0,false,(216859/250000)⟩,
   ⟨17,2,true,(102477/250000)⟩,
   ⟨33,4,true,(26803/250000)⟩,
   ⟨24,7,false,(602307/1000000)⟩,
   ⟨15,1,false,(401257/500000)⟩,
   ⟨16,6,true,(127711/250000)⟩,
   ⟨22,8,false,(677879/1000000)⟩,
   ⟨21,4,false,(207627/1000000)⟩,
   ⟨21,10,true,(447557/500000)⟩,
   ⟨23,6,false,(801361/1000000)⟩,
   ⟨34,5,true,(76997/500000)⟩,
   ⟨40,1,true,(546051/1000000)⟩,
   ⟨40,3,false,(401257/500000)⟩,
   ⟨41,0,true,(546051/1000000)⟩,
   ⟨67,9,true,(289941/500000)⟩,
   ⟨58,12,false,(407337/1000000)⟩,
   ⟨2,7,true,(14313/50000)⟩,
   ⟨7,8,true,(375217/1000000)⟩,
   ⟨31,11,true,(23177/200000)⟩,
   ⟨32,12,true,(26803/250000)⟩,
   ⟨8,2,false,(105961/125000)⟩,
   ⟨27,3,true,(279021/500000)⟩,
   ⟨27,11,false,(15433/62500)⟩,
   ⟨26,2,false,(841207/1000000)⟩,
   ⟨28,0,false,(433123/500000)⟩,
   ⟨17,2,true,(205777/500000)⟩,
   ⟨33,4,true,(107359/1000000)⟩,
   ⟨24,7,false,(37421/62500)⟩,
   ⟨15,1,false,(797423/1000000)⟩,
   ⟨16,6,true,(521867/1000000)⟩,
   ⟨22,8,false,(671993/1000000)⟩,
   ⟨21,4,false,(103261/500000)⟩,
   ⟨21,5,false,(597931/1000000)⟩,
   ⟨21,10,true,(89637/100000)⟩,
   ⟨23,6,false,(79963/100000)⟩,
   ⟨34,5,true,(154737/1000000)⟩,
   ⟨40,1,true,(279021/500000)⟩,
   ⟨40,3,false,(797423/1000000)⟩,
   ⟨41,0,true,(279021/500000)⟩,
   ⟨67,9,true,(146297/250000)⟩,
   ⟨58,12,false,(396863/1000000)⟩,
   ⟨68,7,false,(598407/1000000)⟩,
   ⟨2,7,true,(72219/250000)⟩,
   ⟨7,8,true,(380243/1000000)⟩,
   ⟨31,11,true,(933/8000)⟩,
   ⟨32,12,true,(107359/1000000)⟩,
   ⟨8,2,false,(83171/100000)⟩,
   ⟨27,3,true,(570983/1000000)⟩,
   ⟨27,11,false,(60493/250000)⟩,
   ⟨26,2,false,(206377/250000)⟩,
   ⟨28,0,false,(86523/100000)⟩,
   ⟨17,2,true,(413017/1000000)⟩,
   ⟨33,4,true,(21497/200000)⟩,
   ⟨24,7,false,(74527/125000)⟩,
   ⟨15,1,false,(198023/250000)⟩,
   ⟨16,6,true,(132851/250000)⟩,
   ⟨22,8,false,(166983/250000)⟩,
   ⟨21,4,false,(205637/1000000)⟩,
   ⟨21,5,false,(582747/1000000)⟩,
   ⟨21,10,true,(448711/500000)⟩,
   ⟨23,6,false,(399077/500000)⟩,
   ⟨34,5,true,(7771/50000)⟩,
   ⟨40,1,true,(570983/1000000)⟩,
   ⟨40,3,false,(198023/250000)⟩,
   ⟨41,0,true,(570983/1000000)⟩,
   ⟨67,9,true,(590327/1000000)⟩,
   ⟨58,12,false,(96447/250000)⟩,
   ⟨68,7,false,(73911/125000)⟩,
   ⟨2,7,true,(145813/500000)⟩,
   ⟨7,8,true,(77123/200000)⟩,
   ⟨31,11,true,(11741/100000)⟩,
   ⟨32,12,true,(21497/200000)⟩,
   ⟨8,2,false,(101973/125000)⟩,
   ⟨27,3,true,(146053/250000)⟩,
   ⟨27,11,false,(7389/31250)⟩,
   ⟨26,2,false,(810241/1000000)⟩,
   ⟨28,0,false,(216039/250000)⟩,
   ⟨17,2,true,(41617/100000)⟩,
   ⟨33,4,true,(107619/1000000)⟩,
   ⟨15,1,false,(78643/100000)⟩,
   ⟨16,6,true,(271251/500000)⟩,
   ⟨22,8,false,(83039/125000)⟩,
   ⟨21,4,false,(8189/40000)⟩,
   ⟨21,5,false,(567641/1000000)⟩,
   ⟨21,10,true,(224631/250000)⟩,
   ⟨23,6,false,(797033/1000000)⟩,
   ⟨34,5,true,(156059/1000000)⟩,
   ⟨40,1,true,(146053/250000)⟩,
   ⟨40,3,false,(78643/100000)⟩,
   ⟨41,0,true,(146053/250000)⟩,
   ⟨67,9,true,(595751/1000000)⟩,
   ⟨58,12,false,(374061/1000000)⟩,
   ⟨68,7,false,(145773/250000)⟩,
   ⟨2,7,true,(147231/500000)⟩,
   ⟨7,8,true,(48889/125000)⟩,
   ⟨31,11,true,(23651/200000)⟩,
   ⟨32,12,true,(107619/1000000)⟩,
   ⟨8,2,false,(400413/500000)⟩,
   ⟨27,3,true,(149269/250000)⟩,
   ⟨27,11,false,(230447/1000000)⟩,
   ⟨26,2,false,(796159/1000000)⟩,
   ⟨28,0,false,(215749/250000)⟩,
   ⟨17,2,true,(26209/62500)⟩,
   ⟨33,4,true,(26941/250000)⟩,
   ⟨15,1,false,(780621/1000000)⟩,
   ⟨16,6,true,(13783/25000)⟩,
   ⟨22,8,false,(660691/1000000)⟩,
   ⟨21,4,false,(25471/125000)⟩,
   ⟨21,5,false,(552421/1000000)⟩,
   ⟨21,10,true,(179939/200000)⟩,
   ⟨23,6,false,(397879/500000)⟩,
   ⟨34,5,true,(78373/500000)⟩,
   ⟨40,1,true,(149269/250000)⟩,
   ⟨40,3,false,(780621/1000000)⟩,
   ⟨41,0,true,(149269/250000)⟩,
   ⟨67,9,true,(120243/200000)⟩,
   ⟨58,12,false,(362577/1000000)⟩,
   ⟨68,7,false,(575667/1000000)⟩,
   ⟨2,7,true,(297271/1000000)⟩,
   ⟨7,8,true,(99119/250000)⟩]

theorem midRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : midRootppppmppmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmppmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmppmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmppmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmppmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : boxRootppppmppmppmp.Holds x := by
  have hb := midRootppppmppmppmp_sound S hp
  have hf := factorsRootppppmppmppmp_sound S hp
  have b0 : Box.Holds [((528203/1000000),(438881/500000)),((525981/1000000),(409961/500000)),((397901/1000000),(873987/1000000)),((527951/1000000),(866519/1000000)),((105951/1000000),(54929/250000)),((35351/250000),(599997/1000000)),((92777/200000),(830741/1000000)),((27679/100000),(316643/500000)),((182449/500000),(731129/1000000)),((545481/1000000),(86261/100000)),((881863/1000000),1),((4293/40000),(67943/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmppmppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((107143/200000),(869743/1000000)),((107143/200000),(404237/500000)),((405571/1000000),(54311/62500)),((107143/200000),(404237/500000)),((6683/62500),(52431/250000)),((152761/1000000),(599997/1000000)),((49129/100000),(804411/1000000)),((139733/500000),(152307/250000)),((366061/1000000),(86213/125000)),((572941/1000000),(86261/100000)),((111593/125000),1),((4537/40000),(128599/500000)),((105951/1000000),(52267/125000)),((417837/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmppmppmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((546051/1000000),(216859/250000)),((546051/1000000),(401257/500000)),((102477/250000),(841207/1000000)),((279021/500000),(401257/500000)),((26803/250000),(207627/1000000)),((76997/500000),(599997/1000000)),((127711/250000),(801361/1000000)),((14313/50000),(602307/1000000)),((375217/1000000),(677879/1000000)),((289941/500000),(86261/100000)),((447557/500000),1),((23177/200000),(15433/62500)),((26803/250000),(407337/1000000)),((417837/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmppmppmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((279021/500000),(86523/100000)),((279021/500000),(198023/250000)),((413017/1000000),(206377/250000)),((570983/1000000),(797423/1000000)),((21497/200000),(103261/500000)),((154737/1000000),(597931/1000000)),((132851/250000),(79963/100000)),((72219/250000),(74527/125000)),((380243/1000000),(671993/1000000)),((146297/250000),(86261/100000)),((89637/100000),1),((933/8000),(60493/250000)),((107359/1000000),(396863/1000000)),((417837/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmppmppmp.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((570983/1000000),(216039/250000)),((146053/250000),(78643/100000)),((41617/100000),(810241/1000000)),((146053/250000),(198023/250000)),((107619/1000000),(8189/40000)),((156059/1000000),(567641/1000000)),((271251/500000),(797033/1000000)),((145813/500000),(73911/125000)),((77123/200000),(83039/125000)),((590327/1000000),(86261/100000)),((224631/250000),1),((11741/100000),(7389/31250)),((21497/200000),(96447/250000)),((417837/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppppmppmppmp.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((149269/250000),(215749/250000)),((149269/250000),(780621/1000000)),((26209/62500),(796159/1000000)),((149269/250000),(780621/1000000)),((26941/250000),(25471/125000)),((78373/500000),(552421/1000000)),((13783/25000),(397879/500000)),((297271/1000000),(575667/1000000)),((99119/250000),(660691/1000000)),((120243/200000),(86261/100000)),((179939/200000),1),((23651/200000),(230447/1000000)),((107619/1000000),(362577/1000000)),((417837/500000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppppmppmppmp.drop 160).take 32) (by decide +kernel)
  exact b5

def combinationRootppppmppmppmp : Combination := ⟨[.coordinate 0 false,.physical 41,.coordinate 6 false,.coordinate 13 false,.coordinate 12 false,.coordinate 0 true,.coordinate 6 true,.physical 40,.coordinate 9 true,.coordinate 10 false,.coordinate 10 true,.coordinate 11 true,.coordinate 4 false,.coordinate 1 false,.coordinate 3 false,.coordinate 1 true,.coordinate 5 true,.coordinate 7 true,.coordinate 9 false,.coordinate 2 true,.coordinate 3 true,.coordinate 5 false,.coordinate 4 true,.coordinate 11 false,.coordinate 8 false,.coordinate 8 true,.coordinate 13 true,.coordinate 12 true,.coordinate 2 false,.coordinate 7 false,.physical 42,.physical 31,.physical 14,.physical 27,.physical 33,.physical 25,.physical 13,.physical 15,.physical 19,.physical 35,.physical 38,.physical 36,.physical 16,.physical 22,.physical 20,.physical 30,.physical 39,.physical 21,.physical 37,.physical 11,.physical 9,.physical 18,.physical 10,.physical 54,.physical 55,.physical 0,.physical 56,.physical 57,.physical 63,.physical 64,.physical 65,.physical 66,.physical 59,.physical 1,.physical 60,.physical 61,.physical 62,.physical 12,.physical 51,.physical 53,.physical 49,.physical 50,.physical 52,.physical 46,.physical 45,.physical 47,.physical 48,.physical 43,.physical 44],
   [(7,[0,1]),
    (27,[2,3]),
    (7,[1,4]),
    (37,[5,6,7]),
    (3,[5,8,9]),
    (1,[4,5,10]),
    (3,[5,11,12]),
    (2,[2,5,11]),
    (65,[5,13,14]),
    (48,[2,4,5]),
    (3,[3,15,15]),
    (9,[7,15,16]),
    (5,[15,17,18]),
    (3,[4,15,17]),
    (7,[3,15,17]),
    (7,[8,9,15]),
    (2,[3,10,15]),
    (1,[2,11,15]),
    (7,[4,15,18]),
    (12,[3,15,18]),
    (5,[13,18,19]),
    (6,[17,20,21]),
    (8,[17,18,20]),
    (15,[4,11,20]),
    (15,[3,11,20]),
    (4,[8,9,22]),
    (13,[11,18,22]),
    (6,[4,16,18]),
    (34,[6,7,23]),
    (11,[4,11,17]),
    (12,[12,17,18]),
    (3,[7,12,17]),
    (5,[17,21,24]),
    (4,[3,9,17]),
    (6,[4,7,17]),
    (2,[9,11,25]),
    (2,[9,25,26]),
    (14,[0,9,25]),
    (24,[8,9,27]),
    (6,[8,9,26]),
    (9,[7,8,26]),
    (13,[8,9,21]),
    (8,[7,8,23]),
    (8,[1,10,10]),
    (3,[1,10,26]),
    (72,[0,1,10]),
    (8,[9,10,13]),
    (3,[7,10,28]),
    (48,[2,3,10]),
    (13,[7,10,29]),
    (3,[1,10,29]),
    (2,[9,10,18]),
    (2,[1,10,18]),
    (9,[7,10,23]),
    (48,[2,11,27]),
    (1,[1,11,14]),
    (7,[2,3,11]),
    (6,[3,11,24]),
    (6,[7,27,29]),
    (5,[7,14,26]),
    (11,[2,7,26]),
    (3,[1,2,26]),
    (14,[7,26,29]),
    (13,[7,23,26]),
    (100,[0,9,13]),
    (45,[0,1,14]),
    (32,[0,9,12]),
    (3,[0,1,12]),
    (5,[0,2,7]),
    (24,[0,1,2]),
    (8,[0,7,29]),
    (19,[0,7,23]),
    (14,[9,13,21]),
    (16,[7,13,29]),
    (82,[7,13,23]),
    (17,[9,14,21]),
    (9,[7,14,29]),
    (1,[9,12,29]),
    (6,[3,12,18]),
    (14,[7,12,23]),
    (19,[2,18,21]),
    (27,[7,21,23]),
    (5,[2,18,30]),
    (3,[7,23,29]),
    (4,[7,24,30]),
    (8,[1,4,23]),
    (49,[31]),
    (51,[25,31]),
    (6,[8,31]),
    (9,[10,31]),
    (14,[26,31]),
    (27,[0,31]),
    (82,[13,31]),
    (28,[21,31]),
    (1,[29,31]),
    (3,[4,31]),
    (34,[1,32]),
    (22,[33]),
    (4,[22,33]),
    (52,[6,33]),
    (13,[10,33]),
    (8,[26,33]),
    (57,[0,33]),
    (11,[13,33]),
    (28,[21,33]),
    (5,[29,33]),
    (24,[34]),
    (7,[10,34]),
    (14,[0,34]),
    (1,[14,34]),
    (5,[2,34]),
    (6,[24,34]),
    (6,[18,34]),
    (25,[23,34]),
    (3,[2,35]),
    (5,[18,36]),
    (48,[15,37]),
    (43,[20,37]),
    (5,[17,38]),
    (46,[9,39]),
    (5,[16,40]),
    (26,[6,40]),
    (11,[11,40]),
    (19,[29,40]),
    (2,[6,41]),
    (33,[42]),
    (46,[10,42]),
    (23,[27,42]),
    (21,[26,42]),
    (12,[0,42]),
    (19,[13,42]),
    (2,[23,42]),
    (25,[43]),
    (25,[10,43]),
    (28,[26,43]),
    (13,[0,43]),
    (3,[13,43]),
    (16,[14,43]),
    (19,[21,43]),
    (10,[23,43]),
    (3,[4,43]),
    (27,[44]),
    (64,[10,44]),
    (6,[26,44]),
    (12,[0,44]),
    (3,[13,44]),
    (15,[14,44]),
    (12,[29,44]),
    (24,[23,44]),
    (45,[45]),
    (1,[10,45]),
    (3,[26,45]),
    (24,[0,45]),
    (25,[13,45]),
    (2,[12,45]),
    (5,[18,45]),
    (48,[4,45]),
    (27,[46]),
    (28,[25,46]),
    (18,[14,46]),
    (11,[18,46]),
    (40,[5,47]),
    (3,[15,47]),
    (15,[20,47]),
    (37,[8,47]),
    (3,[2,47]),
    (29,[24,47]),
    (4,[9,47]),
    (52,[48]),
    (5,[16,48]),
    (26,[6,48]),
    (1,[10,48]),
    (9,[26,48]),
    (19,[29,48]),
    (2,[4,48]),
    (12,[1,49]),
    (3,[7,50]),
    (25,[22,51]),
    (18,[21,51]),
    (13,[7,52]),
    (12,[1,52]),
    (2,[7,53]),
    (11,[7,54]),
    (30,[9,55]),
    (3,[7,56]),
    (12,[1,57]),
    (11,[1,58]),
    (8,[1,59]),
    (46,[9,60]),
    (3,[9,61]),
    (1,[3,62]),
    (19,[7,63]),
    (1,[16,64]),
    (19,[17,65]),
    (5,[14,65]),
    (5,[21,65]),
    (26,[2,65]),
    (13,[18,65]),
    (2,[9,66]),
    (8,[26,67]),
    (50,[23,67]),
    (33,[7,68]),
    (1,[7,69]),
    (2,[7,70]),
    (35,[7,71]),
    (22,[1,71]),
    (5,[7,72]),
    (3,[7,73]),
    (30,[9,74]),
    (23,[9,75]),
    (5,[9,76]),
    (10,[3,77]),
    (6,[7,78])]⟩

theorem terminalRootppppmppmppmp_checked : combinationRootppppmppmppmp.check polynomialsRootppppmppmppmp boxRootppppmppmppmp = true := by decide +kernel

theorem caseRootppppmppmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmppmppmp) : False :=
  Combination.false_of_check (boxRootppppmppmppmp_sound S hp) (factorsRootppppmppmppmp_sound S hp) terminalRootppppmppmppmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
