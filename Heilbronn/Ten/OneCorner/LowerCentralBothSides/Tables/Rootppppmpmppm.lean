module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpmpp

/-! Exact signed and affine deductions for rootppppmpmppm. -/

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

def pathRootppppmpmppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false]

def inputRootppppmpmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : inputRootppppmpmppm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpmpp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppm) (by decide +kernel) hp))) (boxRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmppm : List SignStep := [
   .box (0,6,9) true (707477743/12500000000),
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (7134693507/200000000000),
   .box (3,5,9) false (-319383849/50000000000),
   .box (4,5,8) true (19256728629/1000000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (1,6,3) true⟩,
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 8 3 true ⟨(0,6,7),[],3,Bracket.fact (6,7,3) false⟩,
   .extreme 8 3 true ⟨(0,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 9 1 true ⟨(3,6,7),[],1,Bracket.fact (6,7,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(3,4,6),[7],5,Bracket.fact (4,6,5) false⟩ true (13487095751/25000000000) .box,
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,0,7) true),
   .plucker ⟨4,1,5,6,7⟩ (Bracket.fact (4,5,7) true),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false)]

def tableRootppppmpmppm : List SFact := conclusions (initial ++ pathRootppppmpmppm) traceRootppppmpmppm

theorem signsRootppppmpmppm_checked :
    replaySigns inputRootppppmpmppm (initial ++ pathRootppppmpmppm) traceRootppppmpmppm = some tableRootppppmpmppm := by decide +kernel

theorem signsRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : AllHold (SFact.Holds V) tableRootppppmpmppm :=
  S.stage_signs hp (inputRootppppmpmppm_sound S hp) signsRootppppmpmppm_checked

def seedsRootppppmpmppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.ancestor ⟨16,true,(284991/1000000)⟩ 0,(284991/1000000)),
   (.ancestor ⟨17,true,(134657/500000)⟩ 1,(134657/500000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 2,(374863/1000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.ancestor ⟨127,true,(155847/500000)⟩ 3,(155847/500000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(98991/1000000)⟩ 5,(98991/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.ancestor ⟨16,false,(133633/200000)⟩ 6,(133633/200000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.ancestor ⟨47,false,(568139/1000000)⟩ 7,(568139/1000000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 8,(721/1000)),
   (.ancestor ⟨127,false,(72099/100000)⟩ 9,(72099/100000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.ancestor ⟨136,false,(500791/1000000)⟩ 10,(500791/1000000)),
   (.ancestor ⟨279,false,(349517/500000)⟩ 11,(349517/500000)),
   (.cap (3,4,6) true .box,(13487095751/25000000000))]

def ancestorsRootppppmpmppm : Array Endpoint := #[
   ⟨16,true,(284991/1000000)⟩,
   ⟨17,true,(134657/500000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨127,true,(155847/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(98991/1000000)⟩,
   ⟨16,false,(133633/200000)⟩,
   ⟨47,false,(568139/1000000)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨127,false,(72099/100000)⟩,
   ⟨136,false,(500791/1000000)⟩,
   ⟨279,false,(349517/500000)⟩]

theorem seedsRootppppmpmppm_checked :
    (seedsRootppppmpmppm.all (fun (b,v) => b.check inputRootppppmpmppm tableRootppppmpmppm ancestorsRootppppmpmppm v)) = true := by decide +kernel

private theorem ancestorRootppppmpmppmValue0 :
    recordAt recordsRootppppmpmpp 32 = (⟨16,true,(284991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue1 :
    recordAt recordsRootppppmpmpp 34 = (⟨17,true,(134657/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue2 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue3 :
    recordAt recordsRootppppmpmpp 9 = (⟨127,true,(155847/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue5 :
    recordAt recordsRootppppmpmpp 13 = (⟨156,true,(98991/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue6 :
    recordAt recordsRootppppmpmpp 22 = (⟨16,false,(133633/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue7 :
    recordAt recordsRootppppmpmpp 24 = (⟨47,false,(568139/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue8 :
    recordAt recordsRootppppmpmpp 25 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue9 :
    recordAt recordsRootppppmpmpp 26 = (⟨127,false,(72099/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue10 :
    recordAt recordsRootppppmpmpp 28 = (⟨136,false,(500791/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmppmValue11 :
    recordAt recordsRootppppmpmpp 29 = (⟨279,false,(349517/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : RecordsHold A ancestorsRootppppmpmppm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨16,true,(284991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue0 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 32)
  · change (⟨17,true,(134657/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue1 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 34)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 141)
  · change (⟨127,true,(155847/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue3 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 9)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(98991/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue5 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 13)
  · change (⟨16,false,(133633/200000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue6 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 22)
  · change (⟨47,false,(568139/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue7 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 24)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue8 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 25)
  · change (⟨127,false,(72099/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue9 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 26)
  · change (⟨136,false,(500791/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue10 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 28)
  · change (⟨279,false,(349517/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmppmValue11 ▸ (S.area_record (recordsRootppppmpmpp_sound S (scope_sound (earlier := pathRootppppmpmpp) (later := pathRootppppmpmppm) (by decide +kernel) hp)) 29)

def stepsRootppppmpmppm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [29,1,17,10,37],⟨136,true,(100627/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [29,1,17,10,42],⟨34,true,(346083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [30,1,18,46,41],⟨37,true,(66737/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [46,15,29,0,10,13,39],⟨46,true,(1259/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,28,45,27,18,39],⟨679,true,(52689/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 3 6)) [1,33,10,20,4,30,42],⟨47,true,(33657/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [30,47,50],⟨34,true,(394759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,49],⟨279,true,(145689/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,7,5,16,18],⟨167,true,(439/3125)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [41,30,20,18,1,51],⟨37,true,(70453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,6,false⟩) [41,30,20,18,4,10,48],⟨67,true,(27773/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,6),7,0,1,true⟩) [44,33,32,30,1,2,4],⟨17,true,(269337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [26,7,55],⟨27,true,(64973/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [30,54,50],⟨34,true,(402191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,53],⟨127,true,(4081/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [26,8,27,57,43],⟨26,true,(23273/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [30,1,18,58,41],⟨37,true,(3551/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [58,15,29,0,10,13,39],⟨46,true,(208677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,52,45,27,18,39],⟨679,true,(108833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [23,60,10],⟨23,true,(69773/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [26,60,55],⟨27,true,(324957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [30,61,50],⟨34,true,(16133/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,63],⟨279,true,(294833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [64],⟨12,true,(69773/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,4,false⟩) [35,22,11,3,66,17,29],⟨345,true,(297419/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,60,56,59,18],⟨167,true,(142261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [41,30,20,18,1,66],⟨37,true,(142213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,6,false⟩) [41,30,20,18,4,10,62],⟨67,true,(13997/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [43,63,27,26,65,8],⟨26,true,(5819/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [26,73,72],⟨27,true,(163037/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [30,71,50],⟨34,true,(201749/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,70],⟨127,true,(328261/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [26,8,27,74,43],⟨26,true,(93253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [30,1,18,75,41],⟨37,true,(889/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [75,15,29,68,10,13,39],⟨46,true,(208881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 6)) [69,15,31,13,29,14,39],⟨456,true,(30797/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,67,45,27,18,39],⟨679,true,(109797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [23,77,10],⟨23,true,(279253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [26,77,72],⟨27,true,(326223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [30,78,50],⟨34,true,(16141/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,81],⟨279,true,(295797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [82],⟨12,true,(279253/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,77,56,76,18],⟨167,true,(5699/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,3,false⟩) [41,30,20,18,1,84],⟨37,true,(35561/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,6,false⟩) [41,30,20,18,4,10,79],⟨67,true,(140001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [41,30,20,18,22,31,80],⟨567,true,(98523/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [43,81,27,26,83,8],⟨26,true,(11659/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [26,91,89],⟨27,true,(326273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [30,88,50],⟨34,true,(403529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,87],⟨127,true,(13139/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,7) 6)) [25,26,90],⟨257,true,(284523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [26,8,27,92,43],⟨26,true,(93279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 6)) [93,15,29,86,10,13,39],⟨46,true,(52237/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,85,45,27,18,39],⟨679,true,(55033/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [26,96,89],⟨27,true,(8157/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,98],⟨279,true,(148033/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,96,56,94,18],⟨167,true,(57/400)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,0,6,false⟩) [41,30,20,18,4,10,97],⟨67,true,(35003/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [43,98,27,26,99,8],⟨26,true,(583/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [26,103,102],⟨27,true,(81573/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,101],⟨127,true,(657/2000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [26,8,27,104,43],⟨26,true,(46641/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,100,45,27,18,39],⟨679,true,(110141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,107],⟨279,true,(296141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,106,56,105,18],⟨167,true,(142503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,109],⟨127,true,(328503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,108,45,27,18,39],⟨679,true,(55081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,111],⟨279,true,(148081/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,7,true⟩) [36,23,10,106,56,110,18],⟨167,true,(17813/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [26,15,113],⟨127,true,(41063/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,112,45,27,18,39],⟨679,true,(13771/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,115],⟨279,true,(37021/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 6 7 9)) [26,19,116,45,27,18,39],⟨679,true,(11017/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [26,27,117],⟨279,true,(29617/100000)⟩⟩]

def recordsRootppppmpmppm : Array Endpoint := recordsThrough seedsRootppppmpmppm stepsRootppppmpmppm 74

theorem recordsRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : RecordsHold A recordsRootppppmpmppm := by
  have hsigns := signsRootppppmpmppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmppm_sound S hp) (ancestorsRootppppmpmppm_sound S hp) seedsRootppppmpmppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmppm stepsRootppppmpmppm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmpmppm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmpmppm stepsRootppppmpmppm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmpmppm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmpmppm stepsRootppppmpmppm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmpmppm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmpmppm stepsRootppppmpmppm 74) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmpmppm.drop 72).take 2) (by decide +kernel)
  exact h3

def factorsRootppppmpmppm : List PhysicalFactor := [
   ⟨.quadArea (2,3,7,1) true (.original (.contact 0)) [6] 24 12 114 18,[((-3818859/125000000),[]),((-483831989883/1000000000000),[0]),(1,[0,1,2]),((-1),[0,1,9]),((-1),[0,2,8]),((483831989883/1000000000000),[0,8]),(1,[0,9]),((-483831989883/1000000000000),[1,2]),((483831989883/1000000000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,1,3,true⟩,39,23,45,15,0,12,0⟩,[((259873/500000),[0]),((100627/500000),[0,1]),((-721/1000),[0,6]),((-100627/500000),[1,2]),((721/1000),[2,6]),((-721/1000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,7),6,2,7,false⟩,40,26,113,15,114,0,0⟩,[((93/1000),[0,1]),((-93/1000),[0,8]),((-72099/100000),[1,7]),((62799/100000),[1,9]),((-72099/100000),[6,9]),((72099/100000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(1,3,4),7,1,3,false⟩,41,30,20,18,0,0,17⟩,[((-93/1000),[]),((-6452102079/12500000000),[0]),((-93/1000),[0,3]),((7614602079/12500000000),[0,8]),((93/1000),[2,3]),((-7614602079/12500000000),[2,8]),((7614602079/12500000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,7,9),6,2,7,false⟩,43,117,27,26,0,0,118⟩,[((-349517/500000),[1,7]),((303017/500000),[1,9]),((93/1000),[1,13]),((-349517/500000),[6,9]),((349517/500000),[7,8]),((-93/1000),[8,13]),((93/1000),[9,12])]⟩,
   ⟨.endpoint (0,4,7) false 38,[((568139/1000000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,6) true 23,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 118,[((-29617/100000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 95,[((-284523/1000000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) false 26,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 27,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 30,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,6) true 29,[((721/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 32,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 34,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) true 33,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,6) true 15,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) true 18,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,9) true 21,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,3,7) true 88,[((-35561/250000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 9,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) false 10,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,4,7) false 50,[((-33657/200000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,1,9) false 6,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,6) false 11,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5] false) true,[((-449/1000),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (2,3,7,1) true (.original (.contact 0)) [6] (.opposite [6] [] (149/20)),[((-13857/20000),[0]),(1,[0,1,2]),((-1),[0,1,9]),((-1),[0,2,8]),((13857/20000),[0,8]),(1,[0,9]),((-13857/20000),[1,2]),((13857/20000),[1,9])]⟩]

def polynomialsRootppppmpmppm : List Polynomial := factorsRootppppmpmppm.map PhysicalFactor.polynomial

theorem factorsRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : ∀ p ∈ polynomialsRootppppmpmppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmpmppm_sound S hp) (signsRootppppmpmppm_sound S hp) (recordsRootppppmpmppm_sound S hp)
  decide +kernel

def midRootppppmpmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109297/200000)),((33081/250000),(599997/1000000)),((323941/1000000),(171459/200000)),((37733/200000),(718627/1000000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmpmppm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109157/200000)),((7391/50000),(599997/1000000)),((323941/1000000),(764061/1000000)),((37733/200000),(57919/100000)),((230679/500000),(857179/1000000)),((7053/12500),(86261/100000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootppppmpmppm : List Cut := [
   ⟨8,8,true,(435179/1000000)⟩,
   ⟨22,7,false,(661213/1000000)⟩,
   ⟨9,4,false,(109237/200000)⟩,
   ⟨30,2,true,(461749/1000000)⟩,
   ⟨33,9,true,(487653/1000000)⟩,
   ⟨0,9,true,(254209/500000)⟩,
   ⟨32,11,false,(149603/250000)⟩,
   ⟨1,7,false,(10017/15625)⟩,
   ⟨3,9,true,(547053/1000000)⟩,
   ⟨4,6,false,(848353/1000000)⟩,
   ⟨18,9,true,(7053/12500)⟩,
   ⟨10,6,false,(766759/1000000)⟩,
   ⟨16,8,true,(230679/500000)⟩,
   ⟨21,5,true,(141811/1000000)⟩,
   ⟨22,7,false,(145391/250000)⟩,
   ⟨25,5,true,(1473/10000)⟩,
   ⟨9,4,false,(545799/1000000)⟩,
   ⟨2,6,false,(764061/1000000)⟩,
   ⟨22,7,false,(57919/100000)⟩,
   ⟨25,5,true,(7391/50000)⟩,
   ⟨9,4,false,(109157/200000)⟩]

theorem midRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : midRootppppmpmppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmpmppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmpmppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmppm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmpmppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : boxRootppppmpmppm.Holds x := by
  have hb := midRootppppmpmppm_sound S hp
  have hf := factorsRootppppmpmppm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(109157/200000)),((7391/50000),(599997/1000000)),((323941/1000000),(764061/1000000)),((37733/200000),(57919/100000)),((230679/500000),(857179/1000000)),((7053/12500),(86261/100000)),((356243/500000),1),((105749/1000000),(149603/250000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmpmppm.drop 0).take 21) (by decide +kernel)
  exact b0

def combinationRootppppmpmppm : Combination := ⟨[.coordinate 9 true,.physical 27,.coordinate 13 false,.coordinate 0 true,.coordinate 3 true,.coordinate 13 true,.coordinate 9 false,.coordinate 0 false,.coordinate 1 false,.coordinate 6 false,.coordinate 2 true,.coordinate 8 false,.coordinate 8 true,.physical 28,.coordinate 7 false,.coordinate 6 true,.coordinate 7 true,.coordinate 2 false,.coordinate 12 true,.physical 26,.coordinate 3 false,.physical 24,.physical 19,.physical 13,.physical 17,.physical 7,.physical 12,.coordinate 1 true,.physical 15,.physical 11,.physical 18,.physical 10,.physical 16,.physical 22,.physical 20,.physical 14,.physical 23,.physical 5,.physical 29,.physical 31,.physical 6],
   [(21,[0,1]),
    (10,[1,2]),
    (5,[1,1]),
    (1,[1,3,4]),
    (8,[3,5,6]),
    (7,[3,6,7]),
    (4,[1,3,7]),
    (1,[1,3,8]),
    (4,[3,6,9]),
    (9,[10,10,11]),
    (16,[4,6,10]),
    (15,[5,10,11]),
    (11,[1,7,10]),
    (11,[1,8,10]),
    (16,[2,9,10]),
    (4,[4,12,13]),
    (13,[0,2,4]),
    (21,[2,4,14]),
    (1,[6,15,16]),
    (2,[2,15,17]),
    (5,[2,2,15]),
    (9,[16,17,18]),
    (11,[14,16,18]),
    (27,[2,16,18]),
    (5,[5,11,16]),
    (48,[5,16,19]),
    (1,[7,11,16]),
    (7,[7,16,19]),
    (15,[8,16,19]),
    (11,[16,17,19]),
    (1,[13,16,20]),
    (11,[2,9,16]),
    (1,[11,14,16]),
    (9,[14,16,19]),
    (8,[2,7,12]),
    (3,[12,13,13]),
    (22,[0,7,18]),
    (9,[0,5,19]),
    (8,[0,1,5]),
    (7,[0,1,7]),
    (13,[2,7,18]),
    (2,[11,13,18]),
    (1,[5,17,19]),
    (22,[2,5,9]),
    (6,[2,5,19]),
    (8,[5,13,19]),
    (8,[2,7,8]),
    (2,[1,7,19]),
    (7,[2,6,8]),
    (21,[2,2,8]),
    (19,[6,17,19]),
    (40,[11,13,20]),
    (4,[13,13,20]),
    (15,[9,13,19]),
    (4,[11,13,19]),
    (2,[1,11,13]),
    (4,[21]),
    (2,[0,21]),
    (71,[7,21]),
    (7,[2,21]),
    (31,[11,22]),
    (17,[10,23]),
    (4,[16,23]),
    (7,[0,23]),
    (23,[11,24]),
    (15,[19,24]),
    (46,[11,25]),
    (100,[26]),
    (16,[3,26]),
    (11,[26,27]),
    (5,[10,26]),
    (15,[5,26]),
    (8,[3,28]),
    (20,[16,28]),
    (41,[29]),
    (25,[0,29]),
    (9,[17,29]),
    (11,[14,29]),
    (27,[2,29]),
    (46,[15,30]),
    (2,[18,30]),
    (1,[7,30]),
    (22,[8,30]),
    (1,[17,30]),
    (80,[20,30]),
    (74,[31]),
    (31,[5,31]),
    (7,[7,31]),
    (19,[17,31]),
    (20,[14,31]),
    (15,[32]),
    (6,[5,32]),
    (6,[7,32]),
    (25,[17,32]),
    (13,[14,32]),
    (25,[33]),
    (15,[4,33]),
    (15,[8,33]),
    (17,[17,33]),
    (9,[14,33]),
    (2,[6,33]),
    (9,[2,33]),
    (12,[1,34]),
    (6,[16,35]),
    (25,[13,36]),
    (11,[1,37]),
    (23,[11,38]),
    (5,[6,38]),
    (31,[12,39]),
    (13,[0,39]),
    (6,[2,39]),
    (11,[19,40])]⟩

theorem terminalRootppppmpmppm_checked : combinationRootppppmpmppm.check polynomialsRootppppmpmppm boxRootppppmpmppm = true := by decide +kernel

theorem caseRootppppmpmppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmpmppm) : False :=
  Combination.false_of_check (boxRootppppmpmppm_sound S hp) (factorsRootppppmpmppm_sound S hp) terminalRootppppmpmppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
