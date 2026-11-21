module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmmmmmpp

/-! Exact signed and affine deductions for rootppmmmmmppm. -/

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

def pathRootppmmmmmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) false,Bracket.fact (1,6,8) false,Bracket.fact (4,6,7) false,Bracket.fact (1,6,7) false,Bracket.fact (3,6,7) true,Bracket.fact (4,6,8) true,Bracket.fact (0,3,5) false]

def inputRootppmmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : inputRootppmmmmmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmmmmmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp))) (boxRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppmmmmmppm : List SignStep := [
   .box (0,6,9) true (4517942023/100000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (3,5,9) false (3289174443/125000000000),
   .box (4,5,8) true (16464934931/200000000000),
   .extreme 8 3 true ⟨(0,1,5),[],3,Bracket.fact (1,5,3) true⟩,
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,3,5),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],0,Bracket.fact (5,9,0) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨4,1,6,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨6,0,2,3,7⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨7,0,1,3,6⟩ (Bracket.fact (7,0,3) true),
   .plucker ⟨7,1,3,5,6⟩ (Bracket.fact (7,3,5) false),
   .plucker ⟨7,2,3,5,8⟩ (Bracket.fact (7,5,8) true),
   .extreme 0 2 true ⟨(3,5,7),[],0,Bracket.fact (5,7,0) true⟩]

def tableRootppmmmmmppm : List SFact := conclusions (initial ++ pathRootppmmmmmppm) traceRootppmmmmmppm

theorem signsRootppmmmmmppm_checked :
    replaySigns inputRootppmmmmmppm (initial ++ pathRootppmmmmmppm) traceRootppmmmmmppm = some tableRootppmmmmmppm := by decide +kernel

theorem signsRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : AllHold (SFact.Holds V) tableRootppmmmmmppm :=
  S.stage_signs hp (inputRootppmmmmmppm_sound S hp) signsRootppmmmmmppm_checked

def seedsRootppmmmmmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.ancestor ⟨17,true,(1367/8000)⟩ 0,(1367/8000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 2,(7339/40000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,8) true [],(93/1000)),
   (.cost (1,2,9) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨157,true,(98991/1000000)⟩ 4,(98991/1000000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.ancestor ⟨235,true,(124879/1000000)⟩ 5,(124879/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.ancestor ⟨237,true,(8607/62500)⟩ 6,(8607/62500)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨245,true,(23953/250000)⟩ 7,(23953/250000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 8,(60101/500000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.ancestor ⟨268,true,(49457/500000)⟩ 9,(49457/500000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 10,(18341/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,7) true [6],(279/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨379,true,(70539/500000)⟩ 11,(70539/500000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,7,8) true [6],(279/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.ancestor ⟨579,true,(19183/200000)⟩ 12,(19183/200000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,6) true .box,(378873753907/500000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,3,9) true .box,(24016897/25000000)),
   (.cap (0,4,8) false .box,(120067126397/125000000000)),
   (.ancestor ⟨68,false,(48793/62500)⟩ 13,(48793/62500)),
   (.cap (0,6,9) true .box,(41029423551/50000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,6) true .box,(93328168811/125000000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,3,5) false .box,(77401089429/100000000000)),
   (.ancestor ⟨168,false,(16433/25000)⟩ 14,(16433/25000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.ancestor ⟨269,false,(339059/500000)⟩ 15,(339059/500000)),
   (.cap (3,4,7) true .box,(66438880373/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.ancestor ⟨478,false,(607499/1000000)⟩ 16,(607499/1000000)),
   (.cap (5,6,9) true .box,(134421127567/200000000000))]

def ancestorsRootppmmmmmppm : Array Endpoint := #[
   ⟨17,true,(1367/8000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨157,true,(98991/1000000)⟩,
   ⟨235,true,(124879/1000000)⟩,
   ⟨237,true,(8607/62500)⟩,
   ⟨245,true,(23953/250000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨268,true,(49457/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨379,true,(70539/500000)⟩,
   ⟨579,true,(19183/200000)⟩,
   ⟨68,false,(48793/62500)⟩,
   ⟨168,false,(16433/25000)⟩,
   ⟨269,false,(339059/500000)⟩,
   ⟨478,false,(607499/1000000)⟩]

theorem seedsRootppmmmmmppm_checked :
    (seedsRootppmmmmmppm.all (fun (b,v) => b.check inputRootppmmmmmppm tableRootppmmmmmppm ancestorsRootppmmmmmppm v)) = true := by decide +kernel

private theorem ancestorRootppmmmmmppmValue0 :
    recordAt recordsRootppmmmmmpp 65 = (⟨17,true,(1367/8000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue2 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue4 :
    recordAt recordsRootppmmmmmpp 66 = (⟨157,true,(98991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue5 :
    recordAt recordsGlobalFinal 130 = (⟨235,true,(124879/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue6 :
    recordAt recordsRootppmmmmmpp 61 = (⟨237,true,(8607/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue7 :
    recordAt recordsGlobalFinal 118 = (⟨245,true,(23953/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue8 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue9 :
    recordAt recordsRootppmmmmmpp 82 = (⟨268,true,(49457/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue10 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue11 :
    recordAt recordsRootppmmmmmpp 60 = (⟨379,true,(70539/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue12 :
    recordAt recordsRootppmmmmmpp 74 = (⟨579,true,(19183/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue13 :
    recordAt recordsRootppmmmmmpp 83 = (⟨68,false,(48793/62500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue14 :
    recordAt recordsRootppmmmmmpp 59 = (⟨168,false,(16433/25000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue15 :
    recordAt recordsRootppmmmmmpp 64 = (⟨269,false,(339059/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppmmmmmppmValue16 :
    recordAt recordsRootppmmmmmpp 68 = (⟨478,false,(607499/1000000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : RecordsHold A ancestorsRootppmmmmmppm := by
  intro i hi
  have h : i < 17 := hi
  interval_cases i
  · change (⟨17,true,(1367/8000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue0 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 65)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 123)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 137)
  · change (⟨157,true,(98991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue4 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 66)
  · change (⟨235,true,(124879/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 130)
  · change (⟨237,true,(8607/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue6 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 61)
  · change (⟨245,true,(23953/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 118)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 136)
  · change (⟨268,true,(49457/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue9 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 82)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 127)
  · change (⟨379,true,(70539/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue11 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 60)
  · change (⟨579,true,(19183/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue12 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 74)
  · change (⟨68,false,(48793/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue13 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 83)
  · change (⟨168,false,(16433/25000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue14 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 59)
  · change (⟨269,false,(339059/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue15 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 64)
  · change (⟨478,false,(607499/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppmmmmmppmValue16 ▸ (S.area_record (recordsRootppmmmmmpp_sound S (scope_sound (earlier := pathRootppmmmmmpp) (later := pathRootppmmmmmppm) (by decide +kernel) hp)) 68)

def stepsRootppmmmmmppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [26,5,9],⟨23,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [68,42,23],⟨137,false,(29101/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [23,24,49],⟨156,true,(284991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,42,50],⟨359,true,(329993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [5,1,9,0,57],⟨15,true,(97027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 2 7 9)) [6,20,35,1,8,19,65],⟨79,true,(133583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,35,20,6,3,28,61],⟨127,true,(49687/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [0,43,15,14,76,24,54],⟨267,true,(103671/1000000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,77],⟨134,true,(120267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [76],⟨12,true,(310879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [84],⟨123,false,(879733/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,80,81,25,35],⟨579,true,(48939/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,2,3,false⟩) [55,24,14,2,76,15,27],⟨237,true,(15659/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [57,26,9,5,85,1],⟨15,true,(100859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [57,26,9,5,3,18,20],⟨159,true,(96269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,6,7,false⟩) [57,26,9,5,14,83,43],⟨567,true,(47141/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,86,84],⟨135,false,(387003/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,2,8,false⟩) [64,52,81,14,7,34,36],⟨278,true,(100051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,81,14,9,41,79],⟨357,true,(119859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [66,83,24,82,56,7,63],⟨78,false,(745407/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [70,45,35,88,85,1,3],⟨17,true,(44031/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,83,16,78,90],⟨157,true,(11983/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,2,false⟩) [72,46,43,37,76,4,6],⟨26,true,(308981/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [72,46,43,37,29,31,93],⟨268,true,(98993/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [74,51,47,46,62,95],⟨68,false,(780559/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,6,9),7,2,8,false⟩) [75,52,87,91,33,99,36],⟨278,true,(101409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [54,19,96],⟨37,false,(152659/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [92,94,97],⟨137,false,(534317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [97,24,91],⟨156,true,(38389/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [88,35,45],⟨239,true,(97667/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,94,87],⟨359,true,(71763/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 3 9)) [1,35,20,6,3,88,61],⟨127,true,(101201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 3 6 7)) [10,35,43,8,14,105,71],⟨37,true,(58871/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 3)) [85,43,15,14,76,24,54],⟨267,true,(107041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,86],⟨79,true,(34639/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,109,52],⟨269,true,(293041/1000000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,103],⟨134,true,(133277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [112],⟨123,false,(866723/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,89,110,25,35],⟨579,true,(3939/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),7,0,2,true⟩) [55,24,14,96,53,59],⟨27,false,(674569/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,6,7,false⟩) [57,26,9,5,14,109,43],⟨567,true,(94687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,113,112],⟨135,false,(385627/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,110,14,9,41,106],⟨357,true,(197/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [66,109,24,107,56,7,100],⟨78,false,(745147/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,109,16,104,90],⟨157,true,(384/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,0,3,true⟩) [72,46,43,37,60,102],⟨36,false,(333329/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [72,46,43,37,29,31,101],⟨268,true,(9923/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [74,51,47,46,62,119],⟨68,false,(780519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,6,9),7,2,8,false⟩) [75,52,114,116,33,122,36],⟨278,true,(50741/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [117,118,120],⟨137,false,(525249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [120,24,116],⟨156,true,(310567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,118,114],⟨359,true,(181339/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,113],⟨79,true,(35159/250000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,125],⟨134,true,(543/4000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [129],⟨123,false,(3457/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,89,128,25,35],⟨579,true,(3949/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,130,129],⟨135,false,(770731/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,128,14,9,41,127],⟨357,true,(123563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,8,true⟩) [66,109,24,107,56,7,123],⟨78,false,(745141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,109,16,126,90],⟨157,true,(61677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [72,46,43,37,29,31,124],⟨268,true,(99243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,7,8),6,0,8,true⟩) [74,51,47,46,62,134],⟨68,false,(390259/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(5,6,9),7,2,8,false⟩) [75,52,131,116,33,136,36],⟨278,true,(50743/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [132,133,135],⟨137,false,(261907/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [135,24,116],⟨156,true,(311041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,133,131],⟨359,true,(181683/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,130],⟨79,true,(70519/500000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,139],⟨134,true,(136141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [143],⟨123,false,(863859/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,89,142,25,35],⟨579,true,(49387/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,144,143],⟨135,false,(96331/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,142,14,9,41,141],⟨357,true,(123641/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,109,16,140,90],⟨157,true,(123419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,7),6,2,8,false⟩) [72,46,43,37,29,31,138],⟨268,true,(24811/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [146,147,148],⟨137,false,(130897/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [148,24,116],⟨156,true,(155553/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,147,145],⟨359,true,(363493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,144],⟨79,true,(70551/500000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,150],⟨134,true,(136203/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [154],⟨123,false,(863797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,89,153,25,35],⟨579,true,(98781/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,155,154],⟨135,false,(154127/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,153,14,9,41,152],⟨357,true,(24731/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,109,16,151,90],⟨157,true,(30857/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [157,158,159],⟨137,false,(16361/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [159,24,116],⟨156,true,(62223/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,5,9) 7)) [45,158,156],⟨359,true,(181757/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,155],⟨79,true,(17639/125000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,160],⟨134,true,(136213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [164],⟨123,false,(863787/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [53,16,5,89,163,25,35],⟨579,true,(98783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,4),5,1,3,false⟩) [58,30,11,5,54,165,164],⟨135,false,(770633/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,9),7,3,5,true⟩) [64,52,163,14,9,41,162],⟨357,true,(61829/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [71,52,35,109,16,161,90],⟨157,true,(123429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [168,19,169],⟨135,true,(340087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,5) 7)) [167,168,169],⟨137,false,(261773/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,6,9) 7)) [166,116,52],⟨569,true,(28647/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [85,45,76,25,1,35,165],⟨79,true,(70557/500000)⟩⟩,
   ⟨.support (.pentagon (3,4,9,1,7) true) [38,171],⟨134,true,(68107/500000)⟩⟩]

def recordsRootppmmmmmppm : Array Endpoint := recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 99

theorem recordsRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : RecordsHold A recordsRootppmmmmmppm := by
  have hsigns := signsRootppmmmmmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmmmmmppm_sound S hp) (ancestorsRootppmmmmmppm_sound S hp) seedsRootppmmmmmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmmmmmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmmmmmppm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmmmmmppm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmmmmmppm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmmmmmppm stepsRootppmmmmmppm 99) :=
    S.run_area hsigns h3 (ss := (stepsRootppmmmmmppm.drop 96).take 3) (by decide +kernel)
  exact h4

def factorsRootppmmmmmppm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,1),5,7,9,false⟩,53,16,89,5,173,35,25⟩,[((-565947146019/12500000000000),[]),((93/1000),[0,8]),((-93/1000),[0,12]),((-100859/1000000),[1,9]),((100859/1000000),[1,13]),((9671190683/12500000000),[4,9]),((-9671190683/12500000000),[4,13]),((-9671190683/12500000000),[5,8]),((9671190683/12500000000),[5,12]),((6085453183/12500000000),[8,13]),((-6085453183/12500000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,4,9,false⟩,54,19,96,108,12,40,22⟩,[((-110981571/500000000),[]),((58871/500000),[0,3]),((-58871/500000),[0,12]),((44031/250000),[2,3]),((-44031/250000),[2,12]),((-10997/12500),[3,9]),((246447/500000),[3,13]),((10997/12500),[8]),((-10997/12500),[8,13]),((10997/12500),[9,12]),((-246447/500000),[12]),((44031/250000),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,2,8,false⟩,55,24,96,14,7,149,17⟩,[((-91160889939/2500000000000),[]),((93/1000),[0,1]),((-93/1000),[0,10]),((44031/250000),[1,7]),((-1885534623/2500000000),[1,9]),((980224623/2500000000),[1,11]),((44031/250000),[6,11]),((-44031/250000),[7,10]),((-1885534623/2500000000),[8,11]),((1885534623/2500000000),[9,10])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),5,6,7,false⟩,57,26,9,5,14,109,43⟩,[((-43041829893693/1000000000000000),[]),((-93/1000),[1,7]),((93/1000),[1,9]),((93/1000),[2,6]),((-93/1000),[2,8]),((773694375201/1000000000000),[4,7]),((-773694375201/1000000000000),[4,9]),((-773694375201/1000000000000),[5,6]),((773694375201/1000000000000),[5,8]),((462815375201/1000000000000),[6,9]),((-93/1000),[7]),((-462815375201/1000000000000),[7,8]),((93/1000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,1,5,false⟩,70,45,35,88,16,170,90⟩,[((-21669728437473/500000000000000),[]),((-93/1000),[0]),((-70539/500000),[0,1]),((-233007832661/500000000000),[0,4]),((428341832661/500000000000),[0,8]),((-15659/100000),[0,12]),((70539/500000),[1,5]),((-93/1000),[2,4]),((428341832661/500000000000),[4,9]),((-15659/100000),[4,13]),((93/1000),[5]),((-428341832661/500000000000),[5,8]),((15659/100000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,0,2,false⟩,72,46,43,37,76,4,6⟩,[((-8806322624067/125000000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((66438880373/125000000000),[1,7]),((-93/1000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,0,5,false⟩,72,46,43,37,9,11,13⟩,[((-2935440874689/125000000000000),[]),((-93/1000),[2,4]),((93/1000),[3,5]),((-93/1000),[4]),((66438880373/125000000000),[4,7]),((-93/1000),[4,9]),((93/1000),[5]),((-66438880373/125000000000),[5,6]),((93/1000),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(3,4,7),6,2,8,false⟩,72,46,43,37,29,31,138⟩,[((-2935440874689/125000000000000),[]),((93/1000),[1]),((93/1000),[1,2]),((-66438880373/125000000000),[1,7]),((93/1000),[1,9]),((31563880373/125000000000),[1,11]),((-93/1000),[2,10]),((93/1000),[3,11]),((-66438880373/125000000000),[6,11]),((66438880373/125000000000),[7,10]),((93/1000),[8,11]),((-93/1000),[9,10]),((-93/1000),[10]),((93/1000),[11])]⟩,
   ⟨.endpoint (0,1,3) false 54,[((10997/12500),[]),((-1),[0])]⟩,
   ⟨.endpoint (0,6,8) false 137,[((390259/500000),[]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 29,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,9) true 35,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 32,[((-93/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,5,8) false 33,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,9) true 111,[((-293041/1000000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 38,[((721/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,8) true 39,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,6) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 43,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 44,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 48,[((-279/1000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,6,7) false 46,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,8) true 47,[((-93/1000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,5) false 16,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) false 19,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 25,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,6,7) false 24,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,7) true 6,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 98,[((-308981/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 89,[((-100859/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 13,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 14,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (5,6,9) true 172,[((-28647/100000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (0,2,8,3,7) true true (.original (.scalar 102)),[((1023/1000),[1,2]),((-103091/250000),[1,9])]⟩,
   ⟨.pentagon (6,1,0,2,8) true false (.original (.scalar 69)),[((-1023/1000),[0,1]),((1023/1000),[0,10]),((4571/12500),[1,7]),((16433/25000),[1,11]),((4571/12500),[6,11]),((-4571/12500),[7,10])]⟩,
   ⟨.relation (.quad (0,2,8,3) [5] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (0,2,6,7) [5] false) true,[((-449/1000),[]),(1,[1,7]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.quad (0,2,8,7) [5] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.relation (.quad (1,8,4,9) [6] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,7,8) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,9]),((-1),[8]),(1,[8,11]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.spread (0,2,3,1) 5 7 2 1 false (1457/250),[((-135501/250000),[]),(1,[0]),(1,[0,4]),((-1),[0,8]),(1,[1,2]),(1,[1,5]),((-1),[1,9])]⟩,
   ⟨.spread (0,2,3,1) 5 7 0 3 true (1457/250),[((-135501/250000),[]),(1,[0]),(1,[1,2]),((-1),[2,4]),(1,[2,8]),(1,[5]),((-1),[9])]⟩,
   ⟨.quadSupport (3,6,0,2) false (.original (.scalar 121)) [5] (.opposite [5] [5] 12),[((333329/500000),[1,2]),((224671/500000),[1,7]),((224671/500000),[2,6]),((-224671/500000),[7])]⟩,
   ⟨.quadSupport (4,1,7,3) true (.original (.scalar 67)) [6] (.opposite [6] [] (149/20)),[((13857/20000),[0]),((-1046022921/12500000000),[0,3]),((-7614602079/12500000000),[0,8]),((13857/20000),[2,8]),((1046022921/12500000000),[3,9]),((-1046022921/12500000000),[8]),((-13857/20000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,4,1,7) [6] true (.standard 0),(3,4,7),(1,3,4),(1,3,7),true,true,false,(2697/5000),38,67⟩,[((2235128098959/12500000000000),[]),((651/2500),[0]),((279/1000),[0,3]),((-2697/5000),[0,8]),((-4359602079/12500000000),[2,3]),((7614602079/12500000000),[2,8]),((872102079/12500000000),[3,9]),((-872102079/12500000000),[8]),((-7614602079/12500000000),[9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,7,9,1,0) true,(0,2,7),(0,1,2),(1,2,7),true,false,true,(1023/1000),115,85⟩,[((-209709336151/1000000000000),[]),((-348431/1000000),[0,1]),((1023/1000),[0,8]),((310879/1000000),[1,9])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (4,9,1,7,3) true,(3,4,9),(3,4,7),(4,7,9),true,true,false,(1023/1000),73,38⟩,[((-2371128168589/6250000000000),[]),((1489290109/6250000000),[2,3]),((3160709891/6250000000),[2,8]),((-93/125),[2,12]),((-3233040109/6250000000),[3,9]),((279/1000),[3,13]),((3233040109/6250000000),[8]),((-1023/1000),[8,13]),((-3160709891/6250000000),[9]),((1023/1000),[9,12]),((-279/1000),[12]),((93/125),[13])]⟩]

def polynomialsRootppmmmmmppm : List Polynomial := factorsRootppmmmmmppm.map PhysicalFactor.polynomial

theorem factorsRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : ∀ p ∈ polynomialsRootppmmmmmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmmmmmppm_sound S hp) (signsRootppmmmmmppm_sound S hp) (recordsRootppmmmmmppm_sound S hp)
  decide +kernel

def midRootppmmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((415543/1000000),(171459/200000)),((173619/500000),(430813/500000)),((254297/1000000),(416751/500000)),((271159/1000000),(782881/1000000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppmmmmmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((27791/62500),(171459/200000)),((230997/500000),(430813/500000)),((133419/500000),(758731/1000000)),((317247/1000000),(187997/250000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppmmmmmppm : List Cut := [
   ⟨34,4,true,(114643/1000000)⟩,
   ⟨31,7,true,(175669/500000)⟩,
   ⟨29,9,true,(317247/1000000)⟩,
   ⟨15,6,true,(86469/200000)⟩,
   ⟨32,4,true,(225913/1000000)⟩,
   ⟨32,5,false,(449821/1000000)⟩,
   ⟨37,6,true,(27791/62500)⟩,
   ⟨21,8,false,(758731/1000000)⟩,
   ⟨43,2,true,(461749/1000000)⟩,
   ⟨52,9,false,(758009/1000000)⟩,
   ⟨53,8,true,(265971/1000000)⟩,
   ⟨5,7,true,(230997/500000)⟩,
   ⟨52,9,false,(188101/250000)⟩,
   ⟨53,8,true,(266781/1000000)⟩,
   ⟨52,9,false,(150403/200000)⟩,
   ⟨53,8,true,(133419/500000)⟩,
   ⟨52,9,false,(187997/250000)⟩]

theorem midRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : midRootppmmmmmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmmmmmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmmmmmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmmmmmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmmmmmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : boxRootppmmmmmppm.Holds x := by
  have hb := midRootppmmmmmppm_sound S hp
  have hf := factorsRootppmmmmmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((225913/1000000),(617011/1000000)),((105749/1000000),(449821/1000000)),((27791/62500),(171459/200000)),((230997/500000),(430813/500000)),((133419/500000),(758731/1000000)),((317247/1000000),(187997/250000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmmmmmppm.drop 0).take 17) (by decide +kernel)
  exact b0

def combinationRootppmmmmmppm : Combination := ⟨[.coordinate 11 true,.coordinate 10 false,.coordinate 3 false,.coordinate 7 false,.coordinate 13 false,.coordinate 0 true,.coordinate 5 true,.physical 40,.physical 38,.coordinate 2 true,.coordinate 0 false,.coordinate 3 true,.coordinate 8 false,.coordinate 4 true,.coordinate 7 true,.coordinate 8 true,.physical 39,.coordinate 9 true,.coordinate 6 false,.coordinate 12 true,.coordinate 2 false,.coordinate 9 false,.coordinate 1 false,.coordinate 4 false,.coordinate 5 false,.coordinate 13 true,.coordinate 11 false,.coordinate 6 true,.coordinate 10 true,.coordinate 12 false,.physical 33,.coordinate 1 true,.physical 11,.physical 17,.physical 26,.physical 30,.physical 14,.physical 24,.physical 20,.physical 18,.physical 29,.physical 16,.physical 27,.physical 36,.physical 12,.physical 25,.physical 22,.physical 28,.physical 19,.physical 23,.physical 32,.physical 9,.physical 13,.physical 35,.physical 49,.physical 48,.physical 50,.physical 44,.physical 45,.physical 51,.physical 46,.physical 47,.physical 10,.physical 42,.physical 41,.physical 7,.physical 2,.physical 6,.physical 54,.physical 0,.physical 8,.physical 3,.physical 1,.physical 4],
   [(482,[0,1]),
    (384,[1,2]),
    (927,[1,3]),
    (1977,[4,4]),
    (45,[1,5,6]),
    (32,[1,3,5]),
    (1079,[5,7,8]),
    (195,[9,9,10]),
    (203,[1,9,9]),
    (1349,[9,11,12]),
    (24,[1,9,13]),
    (263,[6,9,12]),
    (446,[9,10,14]),
    (418,[8,9,15]),
    (3715,[9,15,16]),
    (608,[9,17,18]),
    (47,[1,9,17]),
    (158,[0,1,9]),
    (2407,[9,10,19]),
    (529,[9,19,20]),
    (564,[9,19,21]),
    (3933,[4,9,19]),
    (391,[9,10,10]),
    (3,[9,10,22]),
    (1532,[9,10,23]),
    (20,[1,9,22]),
    (983,[1,2,9]),
    (45,[1,9,24]),
    (372,[1,9,18]),
    (494,[4,9,18]),
    (220,[7,9,18]),
    (2442,[9,16,18]),
    (205,[1,3,9]),
    (629,[4,9,12]),
    (122,[1,4,9]),
    (87,[1,9,16]),
    (72,[4,4,11]),
    (3451,[4,8,11]),
    (118,[10,13,17]),
    (199,[0,7,13]),
    (36,[10,13,18]),
    (27,[1,10,13]),
    (2777,[7,13,21]),
    (65,[4,8,13]),
    (1112,[7,8,13]),
    (654,[6,10,15]),
    (1364,[4,6,15]),
    (2172,[6,8,17]),
    (180,[0,6,18]),
    (628,[6,10,19]),
    (735,[6,8,25]),
    (735,[2,6,10]),
    (188,[6,22,22]),
    (2696,[6,21,22]),
    (414,[4,6,22]),
    (243,[6,16,22]),
    (61,[6,18,20]),
    (1768,[6,8,20]),
    (67,[1,6,18]),
    (119,[6,7,18]),
    (31,[6,8,18]),
    (180,[1,3,6]),
    (35,[3,6,8]),
    (29,[1,6,12]),
    (65,[6,8,12]),
    (101,[6,12,16]),
    (253,[6,8,26]),
    (638,[0,4,27]),
    (30,[14,15,16]),
    (391,[10,10,14]),
    (1347,[10,14,22]),
    (139,[2,10,14]),
    (205,[10,14,18]),
    (38,[2,14,18]),
    (470,[8,8,14]),
    (173,[0,15,16]),
    (99,[10,10,15]),
    (65,[4,15,23]),
    (643,[4,15,18]),
    (608,[3,7,15]),
    (3566,[4,8,15]),
    (2135,[4,15,16]),
    (882,[10,17,19]),
    (252,[2,17,19]),
    (65,[17,19,23]),
    (643,[17,18,19]),
    (1431,[8,17,19]),
    (1578,[8,17,25]),
    (373,[10,17,18]),
    (1355,[2,17,18]),
    (346,[2,16,17]),
    (174,[8,17,18]),
    (807,[3,8,17]),
    (1897,[8,8,17]),
    (3604,[8,16,17]),
    (35,[1,10,28]),
    (455,[4,4,28]),
    (205,[0,0,18]),
    (444,[0,19,21]),
    (22,[0,1,22]),
    (79,[0,4,22]),
    (31,[0,1,2]),
    (356,[0,18,18]),
    (364,[0,12,18]),
    (221,[0,16,18]),
    (205,[0,1,3]),
    (444,[0,4,12]),
    (586,[0,8,26]),
    (113,[0,7,8]),
    (4416,[10,10,19]),
    (17,[2,10,19]),
    (97,[10,19,23]),
    (191,[10,18,19]),
    (2140,[10,12,19]),
    (109,[10,19,26]),
    (1624,[4,10,19]),
    (6499,[8,10,19]),
    (611,[4,19,21]),
    (455,[1,25,25]),
    (1521,[8,10,25]),
    (5,[1,22,25]),
    (638,[1,3,25]),
    (522,[8,25,26]),
    (1748,[8,8,25]),
    (195,[10,10,10]),
    (2650,[2,8,10]),
    (719,[4,10,23]),
    (74,[8,10,23]),
    (331,[1,10,12]),
    (173,[1,10,21]),
    (76,[1,10,29]),
    (1921,[1,8,10]),
    (2276,[8,8,10]),
    (1090,[8,10,16]),
    (50,[4,20,22]),
    (643,[4,18,22]),
    (1578,[4,4,22]),
    (1242,[4,7,22]),
    (317,[4,16,22]),
    (147,[8,12,20]),
    (1402,[8,20,21]),
    (943,[8,16,20]),
    (3,[1,2,24]),
    (36,[2,4,18]),
    (386,[1,2,3]),
    (306,[1,2,21]),
    (127,[2,8,26]),
    (67,[1,3,23]),
    (29,[1,21,23]),
    (65,[1,8,24]),
    (356,[1,3,18]),
    (344,[1,18,21]),
    (36,[7,8,18]),
    (142,[3,3,8]),
    (20,[1,3,12]),
    (847,[3,8,12]),
    (114,[1,3,16]),
    (1129,[3,8,26]),
    (198,[3,4,8]),
    (55,[3,7,7]),
    (336,[3,7,16]),
    (685,[3,8,16]),
    (611,[4,4,12]),
    (176,[7,8,21]),
    (67,[1,4,8]),
    (2149,[8,8,26]),
    (456,[8,16,26]),
    (195,[7,7,8]),
    (195,[7,7,16]),
    (738,[30]),
    (1235,[30,31]),
    (592,[6,30]),
    (121,[14,30]),
    (3442,[17,30]),
    (81,[28,30]),
    (214,[25,30]),
    (4318,[10,30]),
    (514,[20,30]),
    (1317,[2,30]),
    (32,[23,30]),
    (227,[18,30]),
    (257,[12,30]),
    (347,[26,30]),
    (286,[17,32]),
    (295,[10,32]),
    (162,[2,32]),
    (1145,[8,32]),
    (5,[17,33]),
    (111,[34]),
    (65,[31,34]),
    (3451,[9,34]),
    (735,[6,34]),
    (36,[27,34]),
    (67,[28,34]),
    (238,[0,34]),
    (1507,[25,34]),
    (184,[10,34]),
    (65,[23,34]),
    (121,[3,34]),
    (1883,[12,34]),
    (3800,[21,34]),
    (4926,[8,34]),
    (3286,[9,35]),
    (124,[14,35]),
    (407,[0,35]),
    (195,[25,35]),
    (10000,[21,35]),
    (38,[1,35]),
    (1150,[8,35]),
    (460,[16,35]),
    (67,[11,36]),
    (89,[14,36]),
    (67,[18,36]),
    (29,[12,36]),
    (45,[7,36]),
    (8,[5,37]),
    (65,[31,37]),
    (1563,[9,37]),
    (36,[27,37]),
    (154,[0,37]),
    (3769,[21,37]),
    (20,[4,37]),
    (1121,[8,37]),
    (98,[17,38]),
    (316,[0,38]),
    (122,[4,38]),
    (139,[7,38]),
    (67,[8,38]),
    (739,[16,38]),
    (534,[10,39]),
    (5676,[12,39]),
    (139,[8,40]),
    (1868,[6,41]),
    (5676,[27,41]),
    (1963,[25,41]),
    (26,[1,41]),
    (1000,[26,41]),
    (72,[1,42]),
    (3374,[4,42]),
    (5503,[9,43]),
    (812,[6,43]),
    (239,[0,43]),
    (241,[10,43]),
    (210,[22,43]),
    (3162,[2,43]),
    (253,[23,43]),
    (318,[18,43]),
    (205,[3,43]),
    (121,[4,43]),
    (2344,[44]),
    (1431,[31,44]),
    (1364,[6,44]),
    (198,[14,44]),
    (72,[28,44]),
    (73,[10,44]),
    (1292,[20,44]),
    (1683,[2,44]),
    (65,[23,44]),
    (643,[18,44]),
    (444,[26,44]),
    (1578,[4,44]),
    (1883,[11,45]),
    (1579,[46]),
    (677,[5,46]),
    (2122,[31,46]),
    (873,[9,46]),
    (304,[6,46]),
    (495,[25,46]),
    (1897,[2,46]),
    (36,[23,46]),
    (318,[18,46]),
    (481,[26,46]),
    (4620,[9,47]),
    (119,[6,47]),
    (205,[3,47]),
    (1226,[48]),
    (545,[5,48]),
    (3150,[31,48]),
    (360,[9,48]),
    (217,[13,48]),
    (344,[28,48]),
    (658,[0,48]),
    (616,[25,48]),
    (5641,[2,48]),
    (389,[24,48]),
    (266,[5,49]),
    (644,[31,49]),
    (1113,[9,49]),
    (269,[6,49]),
    (142,[14,49]),
    (31,[28,49]),
    (790,[0,49]),
    (760,[25,49]),
    (1338,[2,49]),
    (67,[23,49]),
    (356,[18,49]),
    (364,[12,49]),
    (1476,[21,49]),
    (1029,[8,49]),
    (100,[9,50]),
    (217,[27,50]),
    (170,[0,50]),
    (569,[3,50]),
    (217,[12,50]),
    (3993,[21,50]),
    (1141,[8,50]),
    (29,[16,50]),
    (18,[1,51]),
    (96,[8,52]),
    (161,[16,52]),
    (1316,[9,53]),
    (16,[0,53]),
    (53,[1,54]),
    (27,[1,55]),
    (62,[1,56]),
    (336,[9,57]),
    (158,[0,58]),
    (382,[1,59]),
    (273,[8,60]),
    (342,[9,61]),
    (769,[14,61]),
    (335,[10,61]),
    (29,[23,61]),
    (1683,[1,62]),
    (34,[1,63]),
    (251,[1,64]),
    (1695,[0,65]),
    (807,[3,66]),
    (1737,[16,65]),
    (167,[0,67]),
    (194,[14,68]),
    (1071,[9,67]),
    (711,[7,68]),
    (901,[69,70]),
    (41,[11,71]),
    (5228,[4,68]),
    (244,[4,72]),
    (3910,[8,65]),
    (18,[70,73])]⟩

theorem terminalRootppmmmmmppm_checked : combinationRootppmmmmmppm.check polynomialsRootppmmmmmppm boxRootppmmmmmppm = true := by decide +kernel

theorem caseRootppmmmmmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmmmmmppm) : False :=
  Combination.false_of_check (boxRootppmmmmmppm_sound S hp) (factorsRootppmmmmmppm_sound S hp) terminalRootppmmmmmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
