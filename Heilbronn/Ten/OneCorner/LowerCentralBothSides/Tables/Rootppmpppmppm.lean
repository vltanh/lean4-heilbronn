module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpppmpp

/-! Exact signed and affine deductions for rootppmpppmppm. -/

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

def pathRootppmpppmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) true,Bracket.fact (7,8,9) false,Bracket.fact (2,6,7) true,Bracket.fact (6,7,8) true,Bracket.fact (0,3,5) false]

def inputRootppmpppmppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((47439/250000),(617011/1000000)),((105749/1000000),(534159/1000000)),((404809/1000000),(171459/200000)),((4079/12500),(357849/500000)),((46303/200000),(31977/50000)),((65163/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

theorem inputRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : inputRootppmpppmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpppmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp))) (boxRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpppmppm : List SignStep := [
   .box (0,3,7) true (2066853543/50000000000),
   .box (0,5,9) true (-6197288409/1000000000000),
   .box (0,6,8) false (30211007/2500000000),
   .box (0,6,9) true (-16765595787/125000000000),
   .box (0,7,8) false (-11810224869/62500000000),
   .box (0,7,9) true (2630068777/50000000000),
   .box (1,4,5) false (-21072091723/250000000000),
   .box (2,3,5) true (79703823249/1000000000000),
   .box (3,5,9) false (-8141217369/250000000000),
   .box (4,5,8) true (4411266387/200000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 3 4 true ⟨(0,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,8),[],5,Bracket.fact (8,0,5) false⟩ true (15681276809/62500000000) .box,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,1,5,7⟩ (Bracket.fact (4,5,7) false),
   .plucker ⟨5,0,1,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,1,8) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,6,9) true),
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (69190882623/100000000000) .box,
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,0,6) true)]

def tableRootppmpppmppm : List SFact := conclusions (initial ++ pathRootppmpppmppm) traceRootppmpppmppm

theorem signsRootppmpppmppm_checked :
    replaySigns inputRootppmpppmppm (initial ++ pathRootppmpppmppm) traceRootppmpppmppm = some tableRootppmpppmppm := by decide +kernel

theorem signsRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : AllHold (SFact.Holds V) tableRootppmpppmppm :=
  S.stage_signs hp (inputRootppmpppmppm_sound S hp) signsRootppmpppmppm_checked

def seedsRootppmpppmppm : List (Seed × ℚ) := [
   (.ancestor ⟨12,true,(88427/250000)⟩ 0,(88427/250000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨14,true,(88427/250000)⟩ 1,(88427/250000)),
   (.ancestor ⟨17,true,(41927/250000)⟩ 2,(41927/250000)),
   (.ancestor ⟨18,true,(404027/1000000)⟩ 3,(404027/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(46171/100000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.floor (0,4,8) false,(721227009/1562500000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.cost (0,5,8) false [],(93/1000)),
   (.floor (0,8,9) true,(128505265531/250000000000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(345601/1000000)⟩ 4,(345601/1000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 5,(60101/500000)),
   (.ancestor ⟨145,true,(316871/1000000)⟩ 6,(316871/1000000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨156,true,(159601/1000000)⟩ 7,(159601/1000000)),
   (.ancestor ⟨157,true,(31959/250000)⟩ 8,(31959/250000)),
   (.ancestor ⟨158,true,(124599/1000000)⟩ 9,(124599/1000000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 10,(121583/1000000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 11,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 12,(60101/500000)),
   (.ancestor ⟨256,true,(100979/1000000)⟩ 13,(100979/1000000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.ancestor ⟨268,true,(3103/31250)⟩ 14,(3103/31250)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 15,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.ancestor ⟨358,true,(124579/1000000)⟩ 16,(124579/1000000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.cost (3,8,9) false [6],(279/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨568,true,(105407/1000000)⟩ 17,(105407/1000000)),
   (.ancestor ⟨569,true,(28613/200000)⟩ 18,(28613/200000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,5) false .box,(6785269967/12500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(627411841/2500000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,6) true .box,(314706366711/500000000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,3,5) false .box,(437071980349/1000000000000)),
   (.ancestor ⟨37,false,(147517/200000)⟩ 19,(147517/200000)),
   (.cap (0,3,8) false .box,(77401/100000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,5) false .box,(56818562921/100000000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 20,(721/1000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨137,false,(399231/1000000)⟩ 21,(399231/1000000)),
   (.cap (1,4,6) false .box,(1474496061/2500000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,5,7) true .box,(24587833977/50000000000)),
   (.ancestor ⟨237,false,(291517/500000)⟩ 22,(291517/500000)),
   (.cap (2,6,8) false .box,(100371676029/250000000000)),
   (.cap (3,4,5) true .box,(65215348279/100000000000)),
   (.cap (3,5,7) false .box,(24084948343/40000000000)),
   (.cap (3,5,9) false .box,(98701743963/125000000000)),
   (.cap (3,7,8) true .box,(11896301497/20000000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000)),
   (.cap (5,7,9) true .box,(46583093139/100000000000))]

def ancestorsRootppmpppmppm : Array Endpoint := #[
   ⟨12,true,(88427/250000)⟩,
   ⟨14,true,(88427/250000)⟩,
   ⟨17,true,(41927/250000)⟩,
   ⟨18,true,(404027/1000000)⟩,
   ⟨135,true,(345601/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨145,true,(316871/1000000)⟩,
   ⟨156,true,(159601/1000000)⟩,
   ⟨157,true,(31959/250000)⟩,
   ⟨158,true,(124599/1000000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨256,true,(100979/1000000)⟩,
   ⟨268,true,(3103/31250)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨358,true,(124579/1000000)⟩,
   ⟨568,true,(105407/1000000)⟩,
   ⟨569,true,(28613/200000)⟩,
   ⟨37,false,(147517/200000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨137,false,(399231/1000000)⟩,
   ⟨237,false,(291517/500000)⟩]

theorem seedsRootppmpppmppm_checked :
    (seedsRootppmpppmppm.all (fun (b,v) => b.check inputRootppmpppmppm tableRootppmpppmppm ancestorsRootppmpppmppm v)) = true := by decide +kernel

private theorem ancestorRootppmpppmppmValue0 :
    recordAt recordsRootppmpppmpp 0 = (⟨12,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue1 :
    recordAt recordsRootppmpppmpp 2 = (⟨14,true,(88427/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue2 :
    recordAt recordsRootppmpppmpp 4 = (⟨17,true,(41927/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue3 :
    recordAt recordsGlobalFinal 135 = (⟨18,true,(404027/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue4 :
    recordAt recordsRootppmpppmpp 121 = (⟨135,true,(345601/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue5 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue6 :
    recordAt recordsRootppmpppmpp 92 = (⟨145,true,(316871/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue7 :
    recordAt recordsRootppmpppmpp 119 = (⟨156,true,(159601/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue8 :
    recordAt recordsRootppmpppmpp 97 = (⟨157,true,(31959/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue9 :
    recordAt recordsGlobalFinal 131 = (⟨158,true,(124599/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue10 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue11 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue12 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue13 :
    recordAt recordsRootppmpppmpp 86 = (⟨256,true,(100979/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue14 :
    recordAt recordsRootppmpppmpp 80 = (⟨268,true,(3103/31250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue15 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue16 :
    recordAt recordsRootppmpppmpp 104 = (⟨358,true,(124579/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue17 :
    recordAt recordsRootppmpppmpp 110 = (⟨568,true,(105407/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue18 :
    recordAt recordsRootppmpppmpp 120 = (⟨569,true,(28613/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue19 :
    recordAt recordsRootppmpppmpp 61 = (⟨37,false,(147517/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue20 :
    recordAt recordsRootppmpppmpp 65 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue21 :
    recordAt recordsRootppmpppmpp 67 = (⟨137,false,(399231/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmpppmppmValue22 :
    recordAt recordsRootppmpppmpp 69 = (⟨237,false,(291517/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : RecordsHold A ancestorsRootppmpppmppm := by
  intro i hi
  have h : i < 23 := hi
  interval_cases i
  · change (⟨12,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue0 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 0)
  · change (⟨14,true,(88427/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue1 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 2)
  · change (⟨17,true,(41927/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue2 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 4)
  · change (⟨18,true,(404027/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 135)
  · change (⟨135,true,(345601/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue4 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 121)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 137)
  · change (⟨145,true,(316871/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue6 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 92)
  · change (⟨156,true,(159601/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue7 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 119)
  · change (⟨157,true,(31959/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue8 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 97)
  · change (⟨158,true,(124599/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue9 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 131)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 134)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 130)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue12 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 136)
  · change (⟨256,true,(100979/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue13 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 86)
  · change (⟨268,true,(3103/31250)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue14 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 80)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue15 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 127)
  · change (⟨358,true,(124579/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue16 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 104)
  · change (⟨568,true,(105407/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue17 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 110)
  · change (⟨569,true,(28613/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue18 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 120)
  · change (⟨37,false,(147517/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue19 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 61)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue20 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 65)
  · change (⟨137,false,(399231/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue21 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 67)
  · change (⟨237,false,(291517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmpppmppmValue22 ▸ (S.area_record (recordsRootppmpppmpp_sound S (scope_sound (earlier := pathRootppmpppmpp) (later := pathRootppmpppmppm) (by decide +kernel) hp)) 69)

def stepsRootppmpppmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [33,7,9],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [46,9,13],⟨38,true,(310579/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,55],⟨68,true,(291407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,7,8) 6)) [84,47,57],⟨368,false,(25551/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,8⟩)) [9,4,1,13,70],⟨15,true,(11201/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 5 1 2 3 4)) [32,91,18,7,16,9,73],⟨45,true,(114271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [16,13,23,8,17,11,62],⟨245,true,(65549/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [0,43,15,10,87,25,60],⟨247,true,(111569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 3 8 9)) [88,54,51,10,14,43,71],⟨478,true,(26709/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,89,3,48,69],⟨168,true,(15561/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [48,20,96],⟨138,true,(38811/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,8,true⟩) [59,17,7,91,88,97,35],⟨358,true,(9081/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,89,96,40],⟨568,true,(15677/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [65,93,92,7,60,73,18],⟨135,false,(368297/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,1,4,true⟩) [66,37,12,7,2,16,24],⟨145,true,(158991/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,6),5,4,7,false⟩) [66,37,12,7,10,94,53],⟨457,true,(95743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,3),5,1,9,true⟩) [70,98,13,9,5,22,31],⟨159,true,(49851/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,8,3),5,2,4,true⟩) [70,98,13,9,65,32,36],⟨245,false,(79897/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [74,43,25,21,17,33,93],⟨257,true,(103683/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,3),6,5,9,false⟩) [100,45,26,20,103,83],⟨569,false,(288819/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,5,false⟩) [76,53,29,25,91,92,12],⟨57,true,(99351/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),6,1,7,false⟩) [81,52,45,42,75,25,78],⟨167,false,(197587/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,9,5),6,2,8,false⟩) [83,56,49,45,35,38,41],⟨268,true,(1552/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,19,27,28],⟨156,true,(159659/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,9,true⟩) [84,57,48,47,22,30,31],⟨169,true,(50861/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [85,58,54,95,101,28,103],⟨157,true,(131477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [98,9,13],⟨38,true,(10353/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,99],⟨68,true,(38927/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [45,20,110],⟨135,true,(345659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [102,25,112],⟨145,true,(16011/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [16,13,116,8,17,11,62],⟨245,true,(32863/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 8)) [97,10,113,25,4,43,60],⟨478,true,(110553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,114,3,48,69],⟨168,true,(127011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [48,20,119],⟨138,true,(313011/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,114,119,109],⟨568,true,(128149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,8,true⟩) [67,105,107,7,113,35,50],⟨358,true,(148371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [74,43,25,21,17,33,117],⟨257,true,(103737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,115,112,28],⟨156,true,(160237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [85,58,54,118,116,28,103],⟨157,true,(13177/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [122,9,13],⟨38,true,(334371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,121],⟨68,true,(314149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [45,20,124],⟨135,true,(346237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [102,25,125],⟨145,true,(320513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [16,13,129,8,17,11,62],⟨245,true,(131483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 8)) [120,10,126,25,4,43,60],⟨478,true,(22229/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,127,3,48,69],⟨168,true,(25471/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [48,20,132],⟨138,true,(62671/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,127,132,109],⟨568,true,(64259/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,8,true⟩) [67,123,107,7,126,35,50],⟨358,true,(18601/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [74,43,25,21,17,33,130],⟨257,true,(103741/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,128,125,28],⟨156,true,(160373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [85,58,54,131,129,28,103],⟨157,true,(4119/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [135,9,13],⟨38,true,(41851/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,134],⟨68,true,(157259/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [45,20,137],⟨135,true,(346373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [102,25,138],⟨145,true,(320551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 8 1 2 4 5)) [16,13,142,8,17,11,62],⟨245,true,(131487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 3 8 9)) [139,30,51,3,14,21,71],⟨178,true,(65439/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 8)) [133,10,139,25,4,43,60],⟨478,true,(111227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,140,3,48,69],⟨168,true,(63701/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [48,20,146],⟨138,true,(156701/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,140,146,109],⟨568,true,(16071/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,8,true⟩) [67,136,107,7,139,35,50],⟨358,true,(148869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,2,5,true⟩) [74,43,25,21,17,33,143],⟨257,true,(51871/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,8,4),7,0,5,true⟩) [77,145,144,25,61,72,13],⟨57,false,(245963/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,0,5,true⟩) [79,47,39,34,7,68,151],⟨56,false,(3119/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,141,138,28],⟨156,true,(401/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [85,58,54,145,142,28,103],⟨157,true,(131813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [149,9,13],⟨38,true,(334869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,148],⟨68,true,(39321/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [45,20,153],⟨135,true,(433/1250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [102,25,154],⟨145,true,(80139/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 8)) [147,10,155,25,4,43,60],⟨478,true,(111239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,156,3,48,69],⟨168,true,(7963/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,156,160,109],⟨568,true,(5143/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,8,true⟩) [67,150,107,7,155,35,50],⟨358,true,(74439/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,157,154,28],⟨156,true,(32081/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,8),7,1,5,false⟩) [85,58,54,159,158,28,103],⟨157,true,(65907/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [162,9,13],⟨38,true,(167439/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,161],⟨68,true,(12583/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 6)) [45,20,163],⟨135,true,(69281/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,5) 7)) [102,25,164],⟨145,true,(320557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 7)) [1,57,21,166,3,48,69],⟨168,true,(127409/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,8,true⟩) [59,17,7,91,166,169,109],⟨568,true,(2009/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,3,8,true⟩) [67,150,107,7,165,35,50],⟨358,true,(148879/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,7,8),6,1,5,false⟩) [84,57,48,47,167,164,28],⟨156,true,(80203/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,8) 5)) [171,9,13],⟨38,true,(334879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,8) 5)) [13,12,170],⟨68,true,(19661/62500)⟩⟩]

def recordsRootppmpppmppm : Array Endpoint := recordsThrough seedsRootppmpppmppm stepsRootppmpppmppm 88

theorem recordsRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : RecordsHold A recordsRootppmpppmppm := by
  have hsigns := signsRootppmpppmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpppmppm_sound S hp) (ancestorsRootppmpppmppm_sound S hp) seedsRootppmpppmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpppmppm stepsRootppmpppmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpppmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpppmppm stepsRootppmpppmppm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpppmppm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpppmppm stepsRootppmpppmppm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpppmppm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpppmppm stepsRootppmpppmppm 88) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpppmppm.drop 72).take 16) (by decide +kernel)
  exact h3

def factorsRootppmpppmppm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.affine 1) [5,7] 16 6 0 2,[((-7819334329/62500000000),[]),((407709/500000),[0,1]),((-407709/500000),[1]),((471797/1000000),[1,1]),((528203/1000000),[1,3])]⟩,
   ⟨.barycentric ⟨⟨(3,7,8),6,0,1,true⟩,84,57,48,47,1,3,4⟩,[((-264823572864719/5000000000000000),[]),((-93/1000),[0]),((11896301497/20000000000),[0,6]),((-93/1000),[0,8]),((-93/1000),[0,10])]⟩,
   ⟨.endpoint (3,6,8) true 90,[((25551/62500),[]),(1,[2,6]),((-1),[2,10]),((-1),[6,11]),((-1),[7]),(1,[7,10]),(1,[11])]⟩,
   ⟨.endpoint (1,2,3) true 73,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,4,8) false 77,[((5270749661/6250000000),[]),((-1),[0,3]),(1,[0,10]),(1,[3,11]),((-1),[10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 35,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,8) false 38,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,8) false 109,[((-1552/15625),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,4,8) true 44,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,7,8) true 50,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 45,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 47,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,6,7) false 53,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,3,7) true 21,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,6) false 20,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 25,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,7,9) true 30,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) true 29,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 111,[((-50861/500000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,8) false 173,[((-334879/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,8) false 13,[((-93/1000),[]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (0,5,6) true 12,[((-93/1000),[]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (0,6,8) false 174,[((-19661/62500),[]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (7,8,9) false 58,[((-93/1000),[]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.endpoint (6,7,8) true 57,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (5,2,8,3,4) true false (.original (.scalar 104)),[((79897/125000),[]),((-1023/1000),[1]),((1023/1000),[1,2]),((-79897/125000),[2,3]),((-23989/62500),[2,4]),((-23989/62500),[3,5]),((23989/62500),[4]),((23989/62500),[5])]⟩,
   ⟨.pentagon (5,2,8,3,4) true true (.original (.scalar 81)),[((-37084651721/100000000000),[1]),((1023/1000),[1,2]),((-65215348279/100000000000),[1,5]),((-1023/1000),[2,4]),((-37084651721/100000000000),[3,5]),((37084651721/100000000000),[4]),((1023/1000),[5])]⟩,
   ⟨.pentagon (5,2,8,6,9) true true (.original (.scalar 106)),[((-288819/500000),[1,5]),((1023/1000),[1,7]),((-222681/500000),[1,13]),((-1023/1000),[4,7]),((222681/500000),[4,13]),((1023/1000),[5,6]),((-222681/500000),[5,12])]⟩,
   ⟨.pentagon (1,2,8,6,7) true true (.original (.scalar 108)),[((-197587/500000),[0,1]),((1023/1000),[0,6]),((-313913/500000),[0,8]),((1023/1000),[1,7]),((-313913/500000),[1,9])]⟩,
   ⟨.pentagon (6,9,0,2,8) true true (.original (.scalar 80)),[((1023/1000),[1,7]),((-1023/1000),[1,13]),((155378323971/250000000000),[6,11]),((100371676029/250000000000),[6,13]),((-155378323971/250000000000),[7,10]),((-100371676029/250000000000),[7,12]),((155378323971/250000000000),[10,13]),((-155378323971/250000000000),[11,12])]⟩,
   ⟨.pentagon (3,7,1,0,5) true false (.original (.scalar 82)),[((-16835051657/40000000000),[2,4]),((1023/1000),[4,9]),((16835051657/40000000000),[5]),((-1023/1000),[5,8])]⟩,
   ⟨.pentagon (7,9,1,0,5) true false (.original (.scalar 86)),[((-55716906861/100000000000),[4,9]),((1023/1000),[4,13]),((55716906861/100000000000),[5,8]),((-1023/1000),[5,12])]⟩,
   ⟨.pentagon (6,4,1,0,5) true true (.original (.scalar 152)),[((-1013/1600),[3,5]),((-3119/8000),[3,7]),((1013/1600),[4]),((-1013/1600),[4,7]),((1013/1600),[5,6]),((3119/8000),[6])]⟩,
   ⟨.pentagon (6,9,1,0,5) true true (.original (.scalar 152)),[((-1013/1600),[4,7]),((1013/1600),[4,13]),((1013/1600),[5,6]),((-1013/1600),[5,12]),((3119/8000),[6,13]),((-3119/8000),[7,12])]⟩,
   ⟨.pentagon (0,6,4,9,1) true true (.original (.scalar 63)),[((-1930088159/2500000000),[0,6]),((1023/1000),[6,13]),((-1023/1000),[7,12])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,5,3,4) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.relation (.quad (0,5,3,9) [6] false) true,[((-449/1000),[]),(1,[2,4]),((-1),[2,12]),((-1),[5]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[2,3]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,7,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,9]),((-1),[8]),(1,[8,11]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (3,4,9,8) [6,7] false) true,[((32/125),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.spread (0,2,4,9) 5 7 0 4 true (1457/250),[((-135501/250000),[]),(1,[1]),(1,[3,5]),((-1),[3,9]),(1,[3,13]),((-1),[4]),(1,[8]),((-1),[12])]⟩,
   ⟨.quadSupport (4,1,6,3) true (.affine 2) [7] (.standard 0),[((2697/5000),[0]),((-1507/12500),[0,0,3]),((1507/12500),[0,0,6]),((-10993/12500),[0,2,3]),((10993/12500),[0,2,6]),((2303/5000),[0,3]),((1507/12500),[0,3,7]),((-14007/12500),[0,6]),((10993/12500),[2,3,7]),((-8501/25000),[2,6]),((-2303/5000),[3,7]),((2303/5000),[6]),((-2697/5000),[7])]⟩,
   ⟨.quadSupport (4,1,5,6) true (.original (.scalar 76)) [7] (.standard 0),[((125996061/2500000000),[0,3]),((-1474496061/2500000000),[0,4]),((2697/5000),[0,6]),((-125996061/2500000000),[3,5]),((125996061/2500000000),[4]),((2697/5000),[4,7]),((-2697/5000),[5,6])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5] true (.standard 0),(0,3,8),(0,2,3),(2,3,8),false,true,false,(2697/5000),173,64⟩,[((-259093998672935679/1000000000000000000),[]),((-204521/1000000),[1,2]),((2697/5000),[1,11]),((773694375201/1000000000000),[2,10]),((-773694375201/1000000000000),[11])]⟩]

def polynomialsRootppmpppmppm : List Polynomial := factorsRootppmpppmppm.map PhysicalFactor.polynomial

theorem factorsRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : ∀ p ∈ polynomialsRootppmpppmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpppmppm_sound S hp) (signsRootppmpppmppm_sound S hp) (recordsRootppmpppmppm_sound S hp)
  decide +kernel

def midRootppmpppmppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((93/250),(879759/1000000)),((46171/100000),(10993/12500)),((47439/250000),(617011/1000000)),((105749/1000000),(534159/1000000)),((404809/1000000),(171459/200000)),((4079/12500),(357849/500000)),((46303/200000),(31977/50000)),((65163/125000),(86261/100000)),((356243/500000),1),((105749/1000000),(17831/62500)),((10571/100000),(57053/200000)),((417837/500000),1)]

def boxRootppmpppmppm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((46311/100000),(879759/1000000)),((46171/100000),(10993/12500)),((240303/1000000),(617011/1000000)),((118409/1000000),(449821/1000000)),((10129/25000),(171459/200000)),((357421/1000000),(357849/500000)),((46303/200000),(31977/50000)),((579573/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(268287/1000000)),((10571/100000),(53651/200000)),((417837/500000),1)]

def cutsRootppmpppmppm : List Cut := [
   ⟨23,2,true,(110157/250000)⟩,
   ⟨15,9,true,(113039/200000)⟩,
   ⟨24,4,true,(225913/1000000)⟩,
   ⟨24,5,false,(449821/1000000)⟩,
   ⟨28,7,true,(44673/125000)⟩,
   ⟨26,5,true,(11689/100000)⟩,
   ⟨45,2,true,(461749/1000000)⟩,
   ⟨56,2,true,(46311/100000)⟩,
   ⟨52,11,false,(268287/1000000)⟩,
   ⟨52,12,false,(53651/200000)⟩,
   ⟨1,6,true,(10129/25000)⟩,
   ⟨15,9,true,(579573/1000000)⟩,
   ⟨24,4,true,(14911/62500)⟩,
   ⟨28,7,true,(357421/1000000)⟩,
   ⟨26,5,true,(118229/1000000)⟩,
   ⟨24,4,true,(120049/500000)⟩,
   ⟨26,5,true,(11839/100000)⟩,
   ⟨24,4,true,(240281/1000000)⟩,
   ⟨26,5,true,(118409/1000000)⟩,
   ⟨24,4,true,(240303/1000000)⟩]

theorem midRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : midRootppmpppmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpppmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpppmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpppmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpppmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : boxRootppmpppmppm.Holds x := by
  have hb := midRootppmpppmppm_sound S hp
  have hf := factorsRootppmpppmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((46311/100000),(879759/1000000)),((46171/100000),(10993/12500)),((240303/1000000),(617011/1000000)),((118409/1000000),(449821/1000000)),((10129/25000),(171459/200000)),((357421/1000000),(357849/500000)),((46303/200000),(31977/50000)),((579573/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(268287/1000000)),((10571/100000),(53651/200000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpppmppm.drop 0).take 20) (by decide +kernel)
  exact b0

def combinationRootppmpppmppm : Combination := ⟨[.coordinate 5 true,.coordinate 10 false,.coordinate 11 true,.coordinate 1 false,.coordinate 13 false,.coordinate 11 false,.physical 31,.coordinate 12 false,.physical 32,.coordinate 0 true,.coordinate 2 true,.coordinate 3 false,.coordinate 6 false,.coordinate 7 false,.coordinate 12 true,.coordinate 0 false,.coordinate 4 false,.physical 33,.coordinate 3 true,.coordinate 4 true,.coordinate 7 true,.coordinate 8 true,.coordinate 9 false,.coordinate 2 false,.coordinate 8 false,.coordinate 13 true,.coordinate 6 true,.coordinate 9 true,.coordinate 10 true,.coordinate 5 false,.physical 21,.physical 25,.physical 7,.physical 3,.physical 10,.physical 4,.physical 22,.physical 8,.coordinate 1 true,.physical 9,.physical 2,.physical 20,.physical 11,.physical 18,.physical 17,.physical 12,.physical 15,.physical 27,.physical 29,.physical 30,.physical 24,.physical 16,.physical 19,.physical 13,.physical 14,.physical 0,.physical 44,.physical 53,.physical 46,.physical 47,.physical 48,.physical 54,.physical 49,.physical 55,.physical 50,.physical 51,.physical 52,.physical 5,.physical 6,.physical 39,.physical 41,.physical 43,.physical 42,.physical 40,.physical 38,.physical 37,.physical 34,.physical 35,.physical 36],
   [(20,[0,1]),
    (40,[2,3]),
    (78,[1,4]),
    (141,[5,6]),
    (13,[7,8]),
    (22,[1,9,10]),
    (2,[3,9,11]),
    (16,[1,9,12]),
    (4,[6,9,13]),
    (4,[1,8,9]),
    (7,[2,10,12]),
    (304,[10,14,15]),
    (33,[1,10,16]),
    (108,[1,4,10]),
    (321,[6,10,17]),
    (10,[4,18,19]),
    (21,[4,18,20]),
    (1,[4,18,21]),
    (17,[4,15,18]),
    (65,[1,4,18]),
    (14,[4,4,18]),
    (256,[2,3,19]),
    (3,[2,8,19]),
    (4,[14,15,19]),
    (11,[14,19,22]),
    (9,[1,19,23]),
    (9,[17,19,23]),
    (11,[11,19,22]),
    (22,[11,17,19]),
    (7,[4,19,24]),
    (9,[17,19,24]),
    (126,[0,14,15]),
    (3,[0,1,14]),
    (286,[0,5,14]),
    (286,[0,6,25]),
    (7,[0,1,23]),
    (286,[0,6,23]),
    (3,[0,1,17]),
    (67,[2,3,26]),
    (24,[2,22,26]),
    (11,[4,17,26]),
    (40,[14,15,20]),
    (20,[6,20,25]),
    (12,[8,20,25]),
    (13,[3,8,20]),
    (32,[1,4,20]),
    (12,[1,17,20]),
    (4,[2,4,21]),
    (4,[4,16,21]),
    (1,[5,6,21]),
    (5,[6,17,21]),
    (5,[8,17,21]),
    (50,[14,15,27]),
    (4,[6,17,27]),
    (277,[14,15,28]),
    (223,[4,17,28]),
    (32,[2,13,14]),
    (46,[2,14,24]),
    (324,[2,14,17]),
    (71,[2,3,25]),
    (248,[2,3,15]),
    (46,[2,3,23]),
    (45,[2,3,29]),
    (4,[2,3,22]),
    (51,[2,3,8]),
    (6,[2,11,22]),
    (341,[2,8,11]),
    (5,[2,13,24]),
    (10,[2,8,24]),
    (522,[14,15,15]),
    (12,[3,14,15]),
    (86,[11,14,15]),
    (15,[4,14,15]),
    (46,[1,14,22]),
    (128,[6,15,25]),
    (13,[3,11,25]),
    (11,[3,8,25]),
    (25,[8,16,25]),
    (21,[8,12,25]),
    (37,[1,8,25]),
    (17,[3,12,15]),
    (67,[1,11,15]),
    (12,[4,13,15]),
    (58,[6,15,17]),
    (3,[3,17,17]),
    (4,[1,11,23]),
    (17,[8,11,23]),
    (20,[5,6,23]),
    (37,[7,8,23]),
    (13,[11,13,17]),
    (1,[1,11,22]),
    (4,[7,11,22]),
    (308,[4,11,17]),
    (35,[8,11,17]),
    (28,[1,4,16]),
    (5,[1,6,29]),
    (25,[7,8,29]),
    (7,[6,8,29]),
    (8,[1,4,12]),
    (51,[1,12,17]),
    (6,[1,4,4]),
    (20,[1,8,17]),
    (266,[5,6,7]),
    (162,[5,7,8]),
    (257,[10,30]),
    (380,[19,30]),
    (250,[0,30]),
    (75,[26,30]),
    (94,[15,30]),
    (114,[3,30]),
    (318,[11,30]),
    (9,[24,30]),
    (166,[7,30]),
    (224,[4,30]),
    (326,[10,31]),
    (185,[18,31]),
    (126,[0,31]),
    (21,[26,31]),
    (68,[20,31]),
    (41,[21,31]),
    (50,[27,31]),
    (522,[15,31]),
    (26,[16,31]),
    (1000,[5,31]),
    (8,[4,31]),
    (51,[23,32]),
    (57,[16,32]),
    (295,[29,32]),
    (4,[22,32]),
    (273,[17,32]),
    (11,[19,33]),
    (48,[22,34]),
    (24,[8,35]),
    (74,[1,36]),
    (341,[37]),
    (3,[9,37]),
    (64,[37,38]),
    (286,[25,37]),
    (21,[14,39]),
    (8,[25,39]),
    (3,[8,40]),
    (8,[2,41]),
    (1,[12,42]),
    (101,[1,42]),
    (35,[43]),
    (28,[18,43]),
    (177,[28,43]),
    (4,[2,43]),
    (11,[16,43]),
    (59,[44]),
    (5,[9,44]),
    (27,[10,44]),
    (11,[19,44]),
    (1,[26,44]),
    (41,[5,44]),
    (33,[7,44]),
    (51,[45]),
    (20,[10,45]),
    (44,[19,45]),
    (20,[0,45]),
    (7,[28,45]),
    (7,[25,45]),
    (20,[15,45]),
    (3,[3,45]),
    (13,[11,45]),
    (46,[18,46]),
    (9,[19,46]),
    (7,[20,46]),
    (177,[28,46]),
    (28,[5,46]),
    (44,[19,47]),
    (20,[0,47]),
    (7,[25,47]),
    (31,[3,47]),
    (4,[11,47]),
    (101,[1,48]),
    (65,[49]),
    (32,[23,49]),
    (30,[7,49]),
    (19,[17,49]),
    (44,[26,50]),
    (20,[20,50]),
    (32,[28,50]),
    (14,[15,50]),
    (29,[23,50]),
    (44,[16,50]),
    (20,[29,50]),
    (7,[4,50]),
    (4,[4,51]),
    (27,[10,52]),
    (30,[14,52]),
    (11,[12,52]),
    (64,[53]),
    (5,[15,53]),
    (11,[12,53]),
    (24,[5,53]),
    (18,[17,54]),
    (59,[4,55]),
    (4,[6,56]),
    (1,[6,57]),
    (9,[8,58]),
    (37,[8,59]),
    (20,[10,60]),
    (11,[26,60]),
    (7,[27,60]),
    (67,[28,60]),
    (13,[24,60]),
    (20,[5,60]),
    (34,[61]),
    (41,[19,62]),
    (8,[26,62]),
    (100,[28,62]),
    (12,[3,62]),
    (22,[23,62]),
    (266,[11,62]),
    (6,[13,62]),
    (104,[24,62]),
    (16,[6,63]),
    (7,[4,64]),
    (1,[26,65]),
    (19,[15,65]),
    (1,[11,65]),
    (96,[66]),
    (30,[38,66]),
    (324,[10,66]),
    (266,[18,66]),
    (286,[0,66]),
    (40,[20,66]),
    (76,[21,66]),
    (101,[28,66]),
    (249,[15,66]),
    (31,[16,66]),
    (8,[12,66]),
    (6,[4,66]),
    (9,[0,67]),
    (60,[6,67]),
    (60,[8,67]),
    (204,[25,68]),
    (51,[23,68]),
    (1,[11,68]),
    (2,[16,68]),
    (3,[22,68]),
    (379,[5,68]),
    (6,[8,69]),
    (10,[8,70]),
    (6,[8,71]),
    (21,[8,72]),
    (11,[8,73]),
    (16,[8,74]),
    (1,[8,75]),
    (10,[1,76]),
    (2,[1,77]),
    (7,[1,78])]⟩

theorem terminalRootppmpppmppm_checked : combinationRootppmpppmppm.check polynomialsRootppmpppmppm boxRootppmpppmppm = true := by decide +kernel

theorem caseRootppmpppmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpppmppm) : False :=
  Combination.false_of_check (boxRootppmpppmppm_sound S hp) (factorsRootppmpppmppm_sound S hp) terminalRootppmpppmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
