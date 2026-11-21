module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmppmmppm

/-! Exact signed and affine deductions for rootpmmppmmppmp. -/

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

def pathRootpmmppmmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) true,Bracket.fact (0,5,6) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,6,7) true,Bracket.fact (0,3,6) false,Bracket.fact (0,4,5) true]

def inputRootpmmppmmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : inputRootpmmppmmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmppmmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))) (boxRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmppmmppmp : List SignStep := [
   .box (0,4,6) false (278479543/3125000000),
   .box (0,6,9) true (-2256172443/25000000000),
   .box (0,7,8) false (43137850659/500000000000),
   .box (1,4,5) false (-6672814933/1000000000000),
   .box (2,3,5) true (19213664649/250000000000),
   .box (3,5,9) false (-33243117/1562500000),
   .box (3,6,9) false (2431984913/40000000000),
   .box (4,5,8) true (39129257679/500000000000),
   .extreme 3 4 true ⟨(0,2,5),[],4,Bracket.fact (2,5,4) false⟩,
   .extreme 8 3 true ⟨(0,5,6),[],3,Bracket.fact (5,6,3) true⟩,
   .extreme 3 4 true ⟨(0,5,6),[],4,Bracket.fact (5,6,4) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(4,5,6),[],8,Bracket.fact (6,4,8) false⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,5,8),[6],7,Bracket.fact (5,8,7) true⟩ false (521189637357/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,7) true),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨4,0,1,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,1,3,7⟩ (Bracket.fact (5,3,7) true),
   .plucker ⟨5,0,1,4,7⟩ (Bracket.fact (5,4,7) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmppmmppmp : List SFact := conclusions (initial ++ pathRootpmmppmmppmp) traceRootpmmppmmppmp

theorem signsRootpmmppmmppmp_checked :
    replaySigns inputRootpmmppmmppmp (initial ++ pathRootpmmppmmppmp) traceRootpmmppmmppmp = some tableRootpmmppmmppmp := by decide +kernel

theorem signsRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : AllHold (SFact.Holds V) tableRootpmmppmmppmp :=
  S.stage_signs hp (inputRootpmmppmmppmp_sound S hp) signsRootpmmppmmppmp_checked

def seedsRootpmmppmmppmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,4) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,7) false,(798114733/7812500000)),
   (.cost (0,2,3) true [6],(279/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.ancestor ⟨27,true,(286721/1000000)⟩ 0,(286721/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.ancestor ⟨38,true,(156869/1000000)⟩ 1,(156869/1000000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 2,(444837/1000000)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,4,7) true [5],(279/1000)),
   (.ancestor ⟨48,true,(123331/500000)⟩ 3,(123331/500000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.floor (1,2,3) true,(234880380347/500000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.ancestor ⟨136,true,(191773/1000000)⟩ 4,(191773/1000000)),
   (.ancestor ⟨138,true,(37697/250000)⟩ 5,(37697/250000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 6,(60101/500000)),
   (.cost (1,4,5) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.ancestor ⟨148,true,(218287/1000000)⟩ 7,(218287/1000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.ancestor ⟨239,true,(72207/200000)⟩ 8,(72207/200000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.ancestor ⟨347,true,(50387/500000)⟩ 9,(50387/500000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.ancestor ⟨389,true,(119711/1000000)⟩ 10,(119711/1000000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 11,(12089/15625)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,5) true .box,(527660761683/1000000000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(95118851321/100000000000)),
   (.cap (0,4,7) true .box,(706507173/1250000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,4,6) false .box,(222143043/312500000)),
   (.ancestor ⟨235,false,(333939/500000)⟩ 12,(333939/500000)),
   (.cap (2,4,7) true .box,(68603186261/100000000000)),
   (.cap (2,4,8) false .box,(2380174299/3906250000)),
   (.cap (2,5,8) false .box,(521189637357/1000000000000))]

def ancestorsRootpmmppmmppmp : Array Endpoint := #[
   ⟨27,true,(286721/1000000)⟩,
   ⟨38,true,(156869/1000000)⟩,
   ⟨39,true,(444837/1000000)⟩,
   ⟨48,true,(123331/500000)⟩,
   ⟨136,true,(191773/1000000)⟩,
   ⟨138,true,(37697/250000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨148,true,(218287/1000000)⟩,
   ⟨239,true,(72207/200000)⟩,
   ⟨347,true,(50387/500000)⟩,
   ⟨389,true,(119711/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨235,false,(333939/500000)⟩]

theorem seedsRootpmmppmmppmp_checked :
    (seedsRootpmmppmmppmp.all (fun (b,v) => b.check inputRootpmmppmmppmp tableRootpmmppmmppmp ancestorsRootpmmppmmppmp v)) = true := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue0 :
    recordAt recordsRootpmmppmmppm 5 = (⟨27,true,(286721/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue1 :
    recordAt recordsGlobalFinal 124 = (⟨38,true,(156869/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue2 :
    recordAt recordsGlobalFinal 143 = (⟨39,true,(444837/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue3 :
    recordAt recordsRootpmmppmmppm 8 = (⟨48,true,(123331/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue4 :
    recordAt recordsRootpmmppmmppm 54 = (⟨136,true,(191773/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue5 :
    recordAt recordsGlobalFinal 126 = (⟨138,true,(37697/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue6 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue7 :
    recordAt recordsGlobalFinal 129 = (⟨148,true,(218287/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue8 :
    recordAt recordsRootpmmppmmppm 78 = (⟨239,true,(72207/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue9 :
    recordAt recordsRootpmmppmmppm 31 = (⟨347,true,(50387/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue10 :
    recordAt recordsGlobalFinal 138 = (⟨389,true,(119711/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue11 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpmmppmmppmpValue12 :
    recordAt recordsRootpmmppmmppm 50 = (⟨235,false,(333939/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : RecordsHold A ancestorsRootpmmppmmppmp := by
  intro i hi
  have h : i < 13 := hi
  interval_cases i
  · change (⟨27,true,(286721/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue0 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 5)
  · change (⟨38,true,(156869/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 124)
  · change (⟨39,true,(444837/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 143)
  · change (⟨48,true,(123331/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue3 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 8)
  · change (⟨136,true,(191773/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue4 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 54)
  · change (⟨138,true,(37697/250000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 126)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 137)
  · change (⟨148,true,(218287/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue7 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 129)
  · change (⟨239,true,(72207/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue8 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 78)
  · change (⟨347,true,(50387/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue9 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 31)
  · change (⟨389,true,(119711/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue10 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 138)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue11 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 120)
  · change (⟨235,false,(333939/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpmmppmmppmpValue12 ▸ (S.area_record (recordsRootpmmppmmppm_sound S (scope_sound (earlier := pathRootpmmppmmppm) (later := pathRootpmmppmmppmp) (by decide +kernel) hp)) 50)

def stepsRootpmmppmmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,4) 5)) [53,13,3],⟨145,false,(36731/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,4,2,16,63],⟨15,true,(131001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,4,5,7⟩)) [6,16,8,13,63],⟨25,true,(116033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,4⟩)) [17,2,22,0,52],⟨124,true,(408703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,5,7⟩)) [27,73,30,2,72],⟨17,true,(16319/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,5⟩)) [17,26,18,22,66],⟨135,true,(32349/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,20,16,75,14,18,51],⟨457,true,(46921/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,74,15,18,55],⟨245,true,(137477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [0,44,17,14,5,27,52],⟨247,true,(52607/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [17,50,77,41,18,47,68],⟨168,true,(20177/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [27,53,76],⟨47,false,(8596/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,9))) [29,2,56],⟨49,true,(193151/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [78,13,16],⟨47,true,(139921/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,19,81],⟨128,true,(57377/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [78,27,30],⟨145,true,(139921/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [2],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,74,73,12,25,37],⟨359,true,(200001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,7,false⟩) [57,35,10,7,84,80,44],⟨467,true,(135479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,0,1,true⟩) [82,78,16,13,2,76],⟨15,true,(139387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [82,78,16,13,58,69],⟨245,false,(349039/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [65,35,23,19,87,5],⟨26,true,(12857/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,80,27,20,87,2],⟨17,true,(146779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,89,31,27,18,79,38],⟨257,true,(29201/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [71,50,41,38,59,60],⟨26,false,(51787/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [71,50,41,38,37,88,48],⟨369,true,(177099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,93],⟨47,false,(533917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,92,10],⟨23,true,(36107/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,96],⟨239,true,(363099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [6,90,13,87,53],⟨25,true,(15881/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,93,2,16,97],⟨15,true,(2929/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,4⟩)) [17,2,22,87,52],⟨124,true,(465423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [19,93,31,87,54],⟨127,true,(51837/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,6⟩)) [35,87,19,98,65],⟨26,true,(51949/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,21,104,61],⟨126,true,(106351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,103,16,102,84,18,51],⟨457,true,(25511/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,100,15,18,55],⟨245,true,(4462/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,44,17,84,98,27,52],⟨247,true,(4054/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [102,50,86,41,18,49,91],⟨168,true,(27919/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [85,87,55],⟨28,true,(809/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [85,60,87],⟨18,true,(112177/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [60,87,55],⟨128,false,(1893/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [61,87,56],⟨129,false,(586137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [106,13,16],⟨47,true,(72011/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,103,27],⟨247,false,(341383/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,105,109],⟨128,true,(311027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,103,33],⟨129,true,(144837/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [106,27,30],⟨145,true,(72011/250000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,95],⟨16,true,(206471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,8,true⟩) [51,18,100,101,60,112],⟨258,false,(46877/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,100,101,12,25,99],⟨359,true,(513/2500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,118,13,101,87,6],⟨25,true,(16263/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,0,2,true⟩) [53,27,114,93,51,58],⟨27,false,(734361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,4,7,false⟩) [57,35,10,104,114,108,44],⟨467,true,(71179/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,0,2,true⟩) [123,94,16,122,123],⟨25,false,(524557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [97,106,16,13,58,115],⟨245,false,(345999/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,108,27,103,87,2],⟨17,true,(155203/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,108,27,103,112,70],⟨278,false,(271919/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,109,105,51,55],⟨16,false,(725141/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,109,105,87,110],⟨26,true,(124301/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,0,2,true⟩) [113,43,33,103,51,61],⟨27,false,(1157/1600)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,3,4,false⟩) [113,43,33,103,22,34,46],⟨347,true,(50847/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,124,31,27,18,107,38],⟨257,true,(118193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [120,50,41,38,125,60],⟨26,false,(399747/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [120,50,41,38,99,121,48],⟨369,true,(184957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,127],⟨47,false,(525493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,130,10],⟨23,true,(310301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,133,16],⟨25,false,(127983/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [124,27,31],⟨146,true,(164179/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,135],⟨239,true,(370957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [137,2,9,87,52],⟨24,true,(211651/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [141,101,13,87,53],⟨25,true,(32709/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,119,10,2,52],⟨46,true,(89793/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,111,11,2,52],⟨48,true,(10721/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,127,2,16,136],⟨15,true,(150289/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [105,127,31,87,129],⟨127,true,(13971/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [40,87,146,130,131],⟨126,true,(54233/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,8⟩)) [41,87,147,110,112],⟨26,true,(62327/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,117,148,61],⟨126,true,(114449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,143,139,114,53],⟨467,true,(143833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,146,16,102,114,18,51],⟨457,true,(104003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,142,144,18,55],⟨245,true,(289001/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,114,137,27,52],⟨247,true,(66707/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [102,50,118,41,18,49,126],⟨168,true,(113759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [116,87,55],⟨28,true,(125267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [116,60,87],⟨18,true,(585027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [151,13,16],⟨47,true,(290003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [153,146,27],⟨124,true,(117899/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,146,27],⟨247,false,(42167/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,149,154],⟨128,true,(40151/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,146,33],⟨129,true,(37221/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [151,27,30],⟨145,true,(290003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [150,27,31],⟨146,true,(329833/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,134],⟨16,true,(105703/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,142,145,12,25,140],⟨359,true,(51983/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,162,13,145,87,141],⟨25,true,(33129/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,157,127,143,163],⟨467,true,(145217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,133,16,166,60,128],⟨258,false,(90731/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [136,151,16,13,58,159],⟨245,false,(17189/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,153,27,146,87,2],⟨17,true,(16159/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,153,27,146,112,70],⟨278,false,(8497/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,154,149,51,55],⟨16,false,(90597/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,154,149,87,155],⟨26,true,(65107/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,167,31,27,18,152,38],⟨257,true,(59321/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [168,50,41,38,138,60],⟨26,false,(388139/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [168,50,41,38,140,165,48],⟨369,true,(94651/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,170],⟨47,false,(259553/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,173,10],⟨23,true,(158107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,174,16],⟨25,false,(511483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [167,27,31],⟨146,true,(331217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,176],⟨239,true,(187651/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [178,2,9,87,52],⟨24,true,(213983/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [182,145,13,87,53],⟨25,true,(166551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,164,10,2,52],⟨46,true,(1457/8000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,156,11,2,52],⟨48,true,(54847/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,170,2,16,177],⟨15,true,(76641/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [149,170,31,87,172],⟨127,true,(114567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,161,173,61],⟨126,true,(58739/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,184,180,157,53],⟨467,true,(146041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,187,16,158,157,18,51],⟨457,true,(105317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,183,185,18,55],⟨245,true,(290403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,157,178,27,52],⟨247,true,(537/2000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [158,50,162,41,18,49,169],⟨168,true,(115593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [160,87,55],⟨28,true,(16931/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [160,60,87],⟨18,true,(74401/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [190,13,16],⟨47,true,(291317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [192,187,27],⟨124,true,(476067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,187,27],⟨247,false,(671873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,188,193],⟨128,true,(326071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,187,33],⟨129,true,(300567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [190,27,30],⟨145,true,(291317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [189,27,31],⟨146,true,(332041/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,175],⟨16,true,(430687/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,183,186,12,25,181],⟨359,true,(209763/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,201,13,186,87,182],⟨25,true,(168207/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,196,170,184,202],⟨467,true,(73457/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,174,16,205,60,171],⟨258,false,(453557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [177,190,16,13,58,198],⟨245,false,(342349/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,192,27,187,87,2],⟨17,true,(163799/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,192,27,187,112,70],⟨278,false,(543801/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,193,188,51,55],⟨16,false,(144891/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,193,188,87,194],⟨26,true,(26563/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,206,31,27,18,191,38],⟨257,true,(4753/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [207,50,41,38,179,60],⟨26,false,(48481/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [207,50,41,38,181,204,48],⟨369,true,(190583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,209],⟨47,false,(516897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,212,10],⟨23,true,(63763/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,213,16],⟨25,false,(5113/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [206,27,31],⟨146,true,(166457/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,215],⟨239,true,(376583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [217,2,9,87,52],⟨24,true,(215009/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [221,186,13,87,53],⟨25,true,(84307/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,203,10,2,52],⟨46,true,(3683/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,195,11,2,52],⟨48,true,(138427/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,209,2,16,216],⟨15,true,(30867/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [188,209,31,87,211],⟨127,true,(28913/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,200,212,61],⟨126,true,(59391/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,223,219,196,53],⟨467,true,(73743/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,226,16,197,196,18,51],⟨457,true,(106143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,222,224,18,55],⟨245,true,(36399/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,196,217,27,52],⟨247,true,(67369/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [197,50,201,41,18,49,208],⟨168,true,(58431/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [199,87,55],⟨28,true,(140311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [199,60,87],⟨18,true,(600071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [229,13,16],⟨47,true,(292143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [231,226,27],⟨124,true,(29883/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,226,27],⟨247,false,(167697/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,227,232],⟨128,true,(82161/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,226,33],⟨129,true,(75413/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [229,27,30],⟨145,true,(292143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [228,27,31],⟨146,true,(166743/500000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,214],⟨16,true,(86177/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,222,225,12,25,220],⟨359,true,(105183/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,240,13,225,87,221],⟨25,true,(169199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,235,209,223,241],⟨467,true,(148057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,213,16,244,60,210],⟨258,false,(453521/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [216,229,16,13,58,237],⟨245,false,(683671/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,231,27,226,87,2],⟨17,true,(32931/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,231,27,226,112,70],⟨278,false,(543797/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,232,227,51,55],⟨16,false,(724233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,232,227,87,233],⟨26,true,(6703/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,245,31,27,18,230,38],⟨257,true,(118929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [246,50,41,38,218,60],⟨26,false,(38773/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [246,50,41,38,220,243,48],⟨369,true,(7639/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,248],⟨47,false,(516041/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,251,10],⟨23,true,(16003/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,252,16],⟨25,false,(127799/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [245,27,31],⟨146,true,(334057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,254],⟨239,true,(15079/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [256,2,9,87,52],⟨24,true,(431/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [260,225,13,87,53],⟨25,true,(33879/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,242,10,2,52],⟨46,true,(184201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,234,11,2,52],⟨48,true,(55621/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,248,2,16,255],⟨15,true,(30949/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [227,248,31,87,250],⟨127,true,(58061/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,239,251,61],⟨126,true,(119373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,262,258,235,53],⟨467,true,(148279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,265,16,236,235,18,51],⟨457,true,(53273/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,261,263,18,55],⟨245,true,(145759/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,235,256,27,52],⟨247,true,(270049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [236,50,240,41,18,49,247],⟨168,true,(117431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [238,87,55],⟨28,true,(35721/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [238,60,87],⟨18,true,(150661/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [268,13,16],⟨47,true,(146273/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [270,265,27],⟨124,true,(479171/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,265,27],⟨247,false,(335159/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,266,271],⟨128,true,(82451/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,265,33],⟨129,true,(151061/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [268,27,30],⟨145,true,(146273/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [267,27,31],⟨146,true,(334279/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,253],⟨16,true,(86193/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,261,264,12,25,259],⟨359,true,(10529/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,279,13,264,87,260],⟨25,true,(169623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,274,248,262,280],⟨467,true,(148537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,252,16,283,60,249],⟨258,false,(907/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [255,268,16,13,58,276],⟨245,false,(683261/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,270,27,265,87,2],⟨17,true,(82513/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,270,27,265,112,70],⟨278,false,(108759/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,271,266,51,55],⟨16,false,(724133/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,271,266,87,272],⟨26,true,(8419/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,284,31,27,18,269,38],⟨257,true,(118971/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [285,50,41,38,257,60],⟨26,false,(387663/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [285,50,41,38,259,282,48],⟨369,true,(191103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,287],⟨47,false,(51567/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,290,10],⟨23,true,(5011/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,291,16],⟨25,false,(255577/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [284,27,31],⟨146,true,(334537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,293],⟨239,true,(377103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [295,2,9,87,52],⟨24,true,(107877/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [299,264,13,87,53],⟨25,true,(6789/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,281,10,2,52],⟨46,true,(92111/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,273,11,2,52],⟨48,true,(278767/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,287,2,16,294],⟨15,true,(154923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [266,287,31,87,289],⟨127,true,(58167/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,278,290,61],⟨126,true,(59833/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,301,297,274,53],⟨467,true,(148637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,304,16,275,274,18,51],⟨457,true,(21349/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,300,302,18,55],⟨245,true,(29167/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,274,295,27,52],⟨247,true,(67583/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [275,50,279,41,18,49,286],⟨168,true,(58849/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [277,87,55],⟨28,true,(36011/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [277,60,87],⟨18,true,(150951/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [307,13,16],⟨47,true,(58549/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [309,304,27],⟨124,true,(239833/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,304,27],⟨247,false,(335053/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,305,310],⟨128,true,(82591/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,304,33],⟨129,true,(151167/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [307,27,30],⟨145,true,(58549/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [306,27,31],⟨146,true,(334637/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,292],⟨16,true,(43101/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,300,303,12,25,298],⟨359,true,(42133/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,318,13,303,87,299],⟨25,true,(5307/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,313,287,301,319],⟨467,true,(148761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,291,16,322,60,288],⟨258,false,(113373/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [294,307,16,13,58,315],⟨245,false,(341541/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,309,27,304,87,2],⟨17,true,(165193/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,309,27,304,112,70],⟨278,false,(271897/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,310,305,51,55],⟨16,false,(362043/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,310,305,87,311],⟨26,true,(67501/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,323,31,27,18,308,38],⟨257,true,(118991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [324,50,41,38,296,60],⟨26,false,(96909/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [324,50,41,38,298,321,48],⟨369,true,(47787/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,326],⟨47,false,(515503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,329,10],⟨23,true,(160501/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,330,16],⟨25,false,(255567/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [323,27,31],⟨146,true,(334761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,332],⟨239,true,(94287/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [334,2,9,87,52],⟨24,true,(431743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [338,303,13,87,53],⟨25,true,(169871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,320,10,2,52],⟨46,true,(184233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,312,11,2,52],⟨48,true,(55813/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,326,2,16,333],⟨15,true,(155003/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [305,326,31,87,328],⟨127,true,(29109/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,317,329,61],⟨126,true,(119801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,340,336,313,53],⟨467,true,(148809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,343,16,314,313,18,51],⟨457,true,(106841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,339,341,18,55],⟨245,true,(145869/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,313,334,27,52],⟨247,true,(27047/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [314,50,318,41,18,49,325],⟨168,true,(117823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [316,87,55],⟨28,true,(36151/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [316,60,87],⟨18,true,(151091/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [346,13,16],⟨47,true,(292841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [348,343,27],⟨124,true,(239953/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,343,27],⟨247,false,(167501/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,344,349],⟨128,true,(5166/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,343,33],⟨129,true,(75609/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [346,27,30],⟨145,true,(292841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [345,27,31],⟨146,true,(334809/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,331],⟨16,true,(107757/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,339,342,12,25,337],⟨359,true,(2107/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,357,13,342,87,338],⟨25,true,(42479/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,352,326,340,358],⟨467,true,(148869/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,330,16,361,60,327],⟨258,false,(28343/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [333,346,16,13,58,354],⟨245,false,(683/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,348,27,343,87,2],⟨17,true,(82637/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,2,8,true⟩) [66,348,27,343,112,70],⟨278,false,(543793/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,349,344,51,55],⟨16,false,(22627/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,349,344,87,350],⟨26,true,(27029/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,362,31,27,18,347,38],⟨257,true,(119/1000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [363,50,41,38,335,60],⟨26,false,(387623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [363,50,41,38,337,360,48],⟨369,true,(38233/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,365],⟨47,false,(257711/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,368,10],⟨23,true,(64229/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,369,16],⟨25,false,(4089/8000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [362,27,31],⟨146,true,(334869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,371],⟨239,true,(75433/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [373,2,9,87,52],⟨24,true,(26991/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [377,342,13,87,53],⟨25,true,(84969/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,359,10,2,52],⟨46,true,(92119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,351,11,2,52],⟨48,true,(279209/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,365,2,16,372],⟨15,true,(77521/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [344,365,31,87,367],⟨127,true,(29121/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,356,368,61],⟨126,true,(23973/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,379,375,352,53],⟨467,true,(37223/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,382,16,353,352,18,51],⟨457,true,(106887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,378,380,18,55],⟨245,true,(29177/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,352,373,27,52],⟨247,true,(33817/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [353,50,357,41,18,49,364],⟨168,true,(117883/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [355,87,55],⟨28,true,(4527/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [355,60,87],⟨18,true,(37789/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [385,13,16],⟨47,true,(292887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [387,382,27],⟨124,true,(24001/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,382,27],⟨247,false,(167489/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,383,388],⟨128,true,(82687/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,382,33],⟨129,true,(75621/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [385,27,30],⟨145,true,(292887/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [384,27,31],⟨146,true,(83723/250000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,370],⟨16,true,(431037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,378,381,12,25,376],⟨359,true,(210717/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,396,13,381,87,377],⟨25,true,(4249/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,391,365,379,397],⟨467,true,(148921/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,369,16,400,60,366],⟨258,false,(90697/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [372,385,16,13,58,393],⟨245,false,(8537/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,387,27,382,87,2],⟨17,true,(165311/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,388,383,51,55],⟨16,false,(362027/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,388,383,87,389],⟨26,true,(33803/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,401,31,27,18,386,38],⟨257,true,(29751/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [402,50,41,38,374,60],⟨26,false,(387617/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [402,50,41,38,376,399,48],⟨369,true,(47793/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,404],⟨47,false,(103077/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,406,10],⟨23,true,(80303/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,407,16],⟨25,false,(511121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [401,27,31],⟨146,true,(334921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,409],⟨239,true,(94293/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [411,2,9,87,52],⟨24,true,(431909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [415,381,13,87,53],⟨25,true,(169971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,398,10,2,52],⟨46,true,(2303/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,390,11,2,52],⟨48,true,(69819/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,404,2,16,410],⟨15,true,(7753/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [383,404,31,87,405],⟨127,true,(58253/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,395,406,61],⟨126,true,(14987/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,417,413,391,53],⟨467,true,(37233/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,420,16,392,391,18,51],⟨457,true,(106909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,416,418,18,55],⟨245,true,(58357/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,391,411,27,52],⟨247,true,(33821/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [392,50,396,41,18,49,403],⟨168,true,(14739/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [394,87,55],⟨28,true,(36247/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [423,13,16],⟨47,true,(292909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [425,420,27],⟨124,true,(240037/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,420,27],⟨247,false,(334967/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,421,426],⟨128,true,(41351/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,420,33],⟨129,true,(151253/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [423,27,30],⟨145,true,(292909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [422,27,31],⟨146,true,(83733/250000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,408],⟨16,true,(431041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,416,419,12,25,414],⟨359,true,(52681/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,428,404,417,434],⟨467,true,(29789/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [410,423,16,13,58,430],⟨245,false,(341471/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,425,27,420,87,2],⟨17,true,(165329/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,426,421,51,55],⟨16,false,(724049/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,426,421,87,427],⟨26,true,(33811/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,437,31,27,18,424,38],⟨257,true,(59503/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [402,50,41,38,412,60],⟨26,false,(77523/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [402,50,41,38,414,436,48],⟨369,true,(7647/40000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,439],⟨47,false,(515367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,441,10],⟨23,true,(80311/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [437,27,31],⟨146,true,(66989/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,444],⟨239,true,(15087/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [446,2,9,87,52],⟨24,true,(215967/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [449,419,13,87,53],⟨25,true,(84993/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,435,10,2,52],⟨46,true,(184241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,439,2,16,445],⟨15,true,(155069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [421,439,31,87,440],⟨127,true,(116517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,432,441,61],⟨126,true,(11991/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,451,447,428,53],⟨467,true,(148951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,453,16,429,428,18,51],⟨457,true,(2673/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,428,446,27,52],⟨247,true,(270583/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [429,50,433,41,18,49,438],⟨168,true,(4717/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [431,87,55],⟨28,true,(18131/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [456,13,16],⟨47,true,(7323/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [457,453,27],⟨124,true,(4801/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,453,27],⟨247,false,(669923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,454,458],⟨128,true,(66167/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,453,33],⟨129,true,(302517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [456,27,30],⟨145,true,(7323/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [455,27,31],⟨146,true,(334951/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,443],⟨16,true,(431043/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [51,18,450,452,12,25,448],⟨359,true,(26341/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,465,13,452,87,449],⟨25,true,(169991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,460,439,451,466],⟨467,true,(74479/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,2,8,true⟩) [131,442,16,469,60,366],⟨258,false,(113371/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [445,456,16,13,58,462],⟨245,false,(682933/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,457,27,453,87,2],⟨17,true,(165337/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,458,454,51,55],⟨16,false,(362023/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,458,454,87,459],⟨26,true,(135259/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,1,2,true⟩) [471,50,41,38,18,112],⟨126,false,(338231/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,3,9,false⟩) [471,50,41,38,448,468,48],⟨369,true,(191177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,473],⟨47,false,(515359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,475,10],⟨23,true,(321259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [470,27,31],⟨146,true,(167479/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 6)) [35,42,477],⟨239,true,(377177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,6⟩)) [9,467,10,2,52],⟨46,true,(92121/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,473,2,16,478],⟨15,true,(155073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [454,473,31,87,474],⟨127,true,(58261/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,464,475,61],⟨126,true,(119917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,482,480,460,53],⟨467,true,(931/6250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,484,16,461,460,18,51],⟨457,true,(4277/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,460,479,27,52],⟨247,true,(27059/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [461,50,465,41,18,49,472],⟨168,true,(29483/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [463,87,55],⟨28,true,(5803/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [463,60,87],⟨18,true,(120967/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [487,13,16],⟨47,true,(11717/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [488,484,27],⟨124,true,(30007/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,484,27],⟨247,false,(334959/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,485,489],⟨128,true,(330849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,484,33],⟨129,true,(151261/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [487,27,30],⟨145,true,(11717/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [486,27,31],⟨146,true,(4187/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,492,473,482,498],⟨467,true,(148963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [478,487,16,13,58,494],⟨245,false,(682929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,488,27,484,87,2],⟨17,true,(165341/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,489,485,51,55],⟨16,false,(144809/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,489,485,87,490],⟨26,true,(67633/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,501],⟨47,false,(103071/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,503,10],⟨23,true,(160633/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [499,27,31],⟨146,true,(334963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [505,2,9,87,52],⟨24,true,(26997/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [507,483,13,87,53],⟨25,true,(169997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [9,491,11,2,52],⟨48,true,(27933/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,501,2,16,504],⟨15,true,(6203/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [485,501,31,87,502],⟨127,true,(29131/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,496,503,61],⟨126,true,(1499/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,7⟩)) [27,482,506,492,53],⟨467,true,(37241/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,511,16,493,492,18,51],⟨457,true,(106927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 4 8)) [2,39,28,508,509,18,55],⟨245,true,(291797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,492,505,27,52],⟨247,true,(135297/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [493,50,497,41,18,49,500],⟨168,true,(23587/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [495,87,55],⟨28,true,(145089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [496,87,56],⟨29,true,(37239/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [13,53,510],⟨145,false,(525621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [514,13,16],⟨47,true,(292927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [516,511,27],⟨124,true,(240059/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [66,511,27],⟨247,false,(167479/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,512,517],⟨128,true,(66171/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,511,33],⟨129,true,(75631/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [514,27,30],⟨145,true,(292927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [513,27,31],⟨146,true,(83741/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,3,false⟩) [53,526,13,510,1,9],⟨35,true,(2177/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,521,501,482,527],⟨467,true,(74483/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,7),5,2,4,true⟩) [504,514,16,13,58,523],⟨245,false,(682927/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,516,27,511,87,2],⟨17,true,(165343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,517,512,87,518],⟨26,true,(135269/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,4),7,6,8,false⟩) [520,514,30,27,517,49,50],⟨678,true,(12259/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,5,true⟩) [67,529,31,27,18,515,38],⟨257,true,(3719/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,531],⟨47,false,(515353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,532,10],⟨23,true,(321269/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 5)) [131,534,16],⟨25,false,(511117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [529,27,31],⟨146,true,(167483/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [40,41,533],⟨278,true,(35509/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [536,2,9,87,52],⟨24,true,(215977/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [13,531,2,16,535],⟨15,true,(38769/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [512,531,31,87,502],⟨127,true,(4661/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,525,532,61],⟨126,true,(59961/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [481,83,46,519,62],⟨249,true,(52859/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,542,16,522,521,18,51],⟨457,true,(6683/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,521,536,27,52],⟨247,true,(54119/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [522,50,526,41,18,49,530],⟨168,true,(7371/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [524,87,55],⟨28,true,(29019/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [545,13,16],⟨47,true,(4577/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [546,542,27],⟨124,true,(12003/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,543,547],⟨128,true,(165429/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [545,27,30],⟨145,true,(4577/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),5,0,2,false⟩) [53,552,13,541,87,540],⟨25,true,(169999/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,0,1,false⟩) [53,27,549,531,53],⟨17,false,(48471/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,549,531,482,538],⟨467,true,(148967/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,546,27,542,87,2],⟨17,true,(5167/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,1,false⟩) [112,41,547,543,51,55],⟨16,false,(181011/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,547,543,87,548],⟨26,true,(135271/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,8,5),6,0,2,true⟩) [471,50,41,38,537,60],⟨26,false,(96903/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,558,10],⟨23,true,(321271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [555,27,31],⟨146,true,(334967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,6,7⟩)) [543,556,31,87,557],⟨127,true,(58263/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [87,132,17,549,560,27,52],⟨247,true,(67649/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 4 5)) [550,50,552,41,18,49,530],⟨168,true,(117937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [551,87,55],⟨28,true,(72549/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [563,562,27],⟨124,true,(240061/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,543,564],⟨128,true,(330859/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [43,562,33],⟨129,true,(151263/500000)⟩⟩,
   ⟨.support (.pentagon (0,2,6,7,1) true) [87,554],⟨27,true,(430939/1000000)⟩⟩,
   ⟨.support (.pentagon (0,1,7,6,2) false) [87,559],⟨16,true,(86209/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,true⟩) [66,563,27,562,87,2],⟨17,true,(33069/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,8),6,0,2,false⟩) [112,41,564,543,87,565],⟨26,true,(16909/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,4) 7)) [53,27,571],⟨47,false,(515351/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [35,572,10],⟨23,true,(40159/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [574,2,9,87,52],⟨24,true,(107989/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [42,87,568,572,61],⟨126,true,(119923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 7)) [13,562,16,566,549,18,51],⟨457,true,(106929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [567,87,55],⟨28,true,(145099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [568,87,56],⟨29,true,(148957/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [568,61,87],⟨19,true,(117087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [577,13,16],⟨47,true,(292929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [41,576,564],⟨128,true,(16543/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [577,27,30],⟨145,true,(292929/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,0,1,false⟩) [53,27,581,571,53],⟨17,false,(387767/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,4,1),7,4,6,true⟩) [53,27,581,571,482,561],⟨467,true,(18621/125000)⟩⟩]

def recordsRootpmmppmmppmp : Array Endpoint := recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 514

private theorem areaRootpmmppmmppmpSlice0 :
    runArea tableRootpmmppmmppmp (seedRecords seedsRootpmmppmmppmp) ((stepsRootpmmppmmppmp.drop 0).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 12) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice1 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 12) ((stepsRootpmmppmmppmp.drop 12).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 24) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice2 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 24) ((stepsRootpmmppmmppmp.drop 24).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 36) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice3 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 36) ((stepsRootpmmppmmppmp.drop 36).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 48) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice4 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 48) ((stepsRootpmmppmmppmp.drop 48).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 60) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice5 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 60) ((stepsRootpmmppmmppmp.drop 60).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 72) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice6 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 72) ((stepsRootpmmppmmppmp.drop 72).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 84) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice7 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 84) ((stepsRootpmmppmmppmp.drop 84).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 96) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice8 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 96) ((stepsRootpmmppmmppmp.drop 96).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 108) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice9 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 108) ((stepsRootpmmppmmppmp.drop 108).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 120) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice10 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 120) ((stepsRootpmmppmmppmp.drop 120).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 132) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice11 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 132) ((stepsRootpmmppmmppmp.drop 132).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 144) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice12 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 144) ((stepsRootpmmppmmppmp.drop 144).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 156) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice13 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 156) ((stepsRootpmmppmmppmp.drop 156).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 168) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice14 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 168) ((stepsRootpmmppmmppmp.drop 168).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 180) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice15 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 180) ((stepsRootpmmppmmppmp.drop 180).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 192) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice16 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 192) ((stepsRootpmmppmmppmp.drop 192).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 204) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice17 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 204) ((stepsRootpmmppmmppmp.drop 204).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 216) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice18 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 216) ((stepsRootpmmppmmppmp.drop 216).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 228) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice19 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 228) ((stepsRootpmmppmmppmp.drop 228).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 240) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice20 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 240) ((stepsRootpmmppmmppmp.drop 240).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 252) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice21 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 252) ((stepsRootpmmppmmppmp.drop 252).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 264) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice22 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 264) ((stepsRootpmmppmmppmp.drop 264).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 276) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice23 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 276) ((stepsRootpmmppmmppmp.drop 276).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 288) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice24 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 288) ((stepsRootpmmppmmppmp.drop 288).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 300) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice25 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 300) ((stepsRootpmmppmmppmp.drop 300).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 312) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice26 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 312) ((stepsRootpmmppmmppmp.drop 312).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 324) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice27 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 324) ((stepsRootpmmppmmppmp.drop 324).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 336) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice28 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 336) ((stepsRootpmmppmmppmp.drop 336).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 348) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice29 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 348) ((stepsRootpmmppmmppmp.drop 348).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 360) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice30 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 360) ((stepsRootpmmppmmppmp.drop 360).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 372) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice31 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 372) ((stepsRootpmmppmmppmp.drop 372).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 384) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice32 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 384) ((stepsRootpmmppmmppmp.drop 384).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 396) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice33 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 396) ((stepsRootpmmppmmppmp.drop 396).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 408) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice34 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 408) ((stepsRootpmmppmmppmp.drop 408).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 420) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice35 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 420) ((stepsRootpmmppmmppmp.drop 420).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 432) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice36 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 432) ((stepsRootpmmppmmppmp.drop 432).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 444) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice37 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 444) ((stepsRootpmmppmmppmp.drop 444).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 456) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice38 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 456) ((stepsRootpmmppmmppmp.drop 456).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 468) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice39 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 468) ((stepsRootpmmppmmppmp.drop 468).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 480) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice40 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 480) ((stepsRootpmmppmmppmp.drop 480).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 492) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice41 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 492) ((stepsRootpmmppmmppmp.drop 492).take 12) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 504) := by decide +kernel

private theorem areaRootpmmppmmppmpSlice42 :
    runArea tableRootpmmppmmppmp (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 504) ((stepsRootpmmppmmppmp.drop 504).take 10) =
      some (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 514) := by decide +kernel

theorem recordsRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : RecordsHold A recordsRootpmmppmmppmp := by
  have hsigns := signsRootpmmppmmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmppmmppmp_sound S hp) (ancestorsRootpmmppmmppmp_sound S hp) seedsRootpmmppmmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 12) :=
    S.run_area hsigns hbase areaRootpmmppmmppmpSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 24) :=
    S.run_area hsigns h0 areaRootpmmppmmppmpSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 36) :=
    S.run_area hsigns h1 areaRootpmmppmmppmpSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 48) :=
    S.run_area hsigns h2 areaRootpmmppmmppmpSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 60) :=
    S.run_area hsigns h3 areaRootpmmppmmppmpSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 72) :=
    S.run_area hsigns h4 areaRootpmmppmmppmpSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 84) :=
    S.run_area hsigns h5 areaRootpmmppmmppmpSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 96) :=
    S.run_area hsigns h6 areaRootpmmppmmppmpSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 108) :=
    S.run_area hsigns h7 areaRootpmmppmmppmpSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 120) :=
    S.run_area hsigns h8 areaRootpmmppmmppmpSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 132) :=
    S.run_area hsigns h9 areaRootpmmppmmppmpSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 144) :=
    S.run_area hsigns h10 areaRootpmmppmmppmpSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 156) :=
    S.run_area hsigns h11 areaRootpmmppmmppmpSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 168) :=
    S.run_area hsigns h12 areaRootpmmppmmppmpSlice13
  have h14 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 180) :=
    S.run_area hsigns h13 areaRootpmmppmmppmpSlice14
  have h15 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 192) :=
    S.run_area hsigns h14 areaRootpmmppmmppmpSlice15
  have h16 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 204) :=
    S.run_area hsigns h15 areaRootpmmppmmppmpSlice16
  have h17 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 216) :=
    S.run_area hsigns h16 areaRootpmmppmmppmpSlice17
  have h18 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 228) :=
    S.run_area hsigns h17 areaRootpmmppmmppmpSlice18
  have h19 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 240) :=
    S.run_area hsigns h18 areaRootpmmppmmppmpSlice19
  have h20 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 252) :=
    S.run_area hsigns h19 areaRootpmmppmmppmpSlice20
  have h21 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 264) :=
    S.run_area hsigns h20 areaRootpmmppmmppmpSlice21
  have h22 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 276) :=
    S.run_area hsigns h21 areaRootpmmppmmppmpSlice22
  have h23 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 288) :=
    S.run_area hsigns h22 areaRootpmmppmmppmpSlice23
  have h24 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 300) :=
    S.run_area hsigns h23 areaRootpmmppmmppmpSlice24
  have h25 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 312) :=
    S.run_area hsigns h24 areaRootpmmppmmppmpSlice25
  have h26 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 324) :=
    S.run_area hsigns h25 areaRootpmmppmmppmpSlice26
  have h27 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 336) :=
    S.run_area hsigns h26 areaRootpmmppmmppmpSlice27
  have h28 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 348) :=
    S.run_area hsigns h27 areaRootpmmppmmppmpSlice28
  have h29 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 360) :=
    S.run_area hsigns h28 areaRootpmmppmmppmpSlice29
  have h30 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 372) :=
    S.run_area hsigns h29 areaRootpmmppmmppmpSlice30
  have h31 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 384) :=
    S.run_area hsigns h30 areaRootpmmppmmppmpSlice31
  have h32 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 396) :=
    S.run_area hsigns h31 areaRootpmmppmmppmpSlice32
  have h33 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 408) :=
    S.run_area hsigns h32 areaRootpmmppmmppmpSlice33
  have h34 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 420) :=
    S.run_area hsigns h33 areaRootpmmppmmppmpSlice34
  have h35 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 432) :=
    S.run_area hsigns h34 areaRootpmmppmmppmpSlice35
  have h36 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 444) :=
    S.run_area hsigns h35 areaRootpmmppmmppmpSlice36
  have h37 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 456) :=
    S.run_area hsigns h36 areaRootpmmppmmppmpSlice37
  have h38 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 468) :=
    S.run_area hsigns h37 areaRootpmmppmmppmpSlice38
  have h39 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 480) :=
    S.run_area hsigns h38 areaRootpmmppmmppmpSlice39
  have h40 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 492) :=
    S.run_area hsigns h39 areaRootpmmppmmppmpSlice40
  have h41 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 504) :=
    S.run_area hsigns h40 areaRootpmmppmmppmpSlice41
  have h42 : RecordsHold A (recordsThrough seedsRootpmmppmmppmp stepsRootpmmppmmppmp 514) :=
    S.run_area hsigns h41 areaRootpmmppmmppmpSlice42
  exact h42

def factorsRootpmmppmmppmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,4,1),5,0,4,false⟩,53,583,541,13,0,0,2⟩,[((-93/1000),[0,3]),((12089/15625),[3,5]),((-12089/15625),[4])]⟩,
   ⟨.barycentric ⟨⟨(0,4,1),7,1,4,true⟩,53,27,571,581,2,0,0⟩,[((85087/125000),[0,3]),((-12089/15625),[0,8]),((-12089/15625),[3,9]),((12089/15625),[8])]⟩,
   ⟨.barycentric ⟨⟨(0,4,1),7,2,4,false⟩,53,27,571,581,575,0,566⟩,[((292929/1000000),[0,1]),((-292929/1000000),[0,3]),((387767/1000000),[1]),((-12089/15625),[1,9]),((12089/15625),[3,9]),((-12089/15625),[8])]⟩,
   ⟨.barycentric ⟨⟨(0,4,1),7,4,9,false⟩,53,27,571,581,83,0,29⟩,[((292929/1000000),[0,3]),((-292929/1000000),[0,12]),((-12089/15625),[3,9]),((387767/1000000),[3,13]),((12089/15625),[8]),((-12089/15625),[8,13]),((12089/15625),[9,12]),((-387767/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,7),5,0,7,true⟩,131,534,16,553,0,569,0⟩,[((-93/1000),[1,9]),((1157/1600),[4,9]),((-1157/1600),[5,8])]⟩,
   ⟨.barycentric ⟨⟨(0,4,7),5,0,1,true⟩,573,577,16,13,0,2,571⟩,[((-93/1000),[0,3]),((515351/1000000),[0,4]),((-93/1000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,0,1,true⟩,66,563,27,562,0,87,2⟩,[((-93/1000),[0,1]),((-58263/500000),[0,3]),((10992998497/12500000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,1,4,true⟩,66,563,27,562,0,566,0⟩,[((93/1000),[0,1]),((9830498497/12500000000),[0,3]),((-10992998497/12500000000),[0,8]),((-93/1000),[1]),((-10992998497/12500000000),[3,9]),((10992998497/12500000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,8),6,3,8,true⟩,112,41,564,576,24,36,0⟩,[((-93/1000),[0]),((93/1000),[0,10]),((117937/1000000),[1,2]),((-117937/1000000),[1,11]),((-1893/3125),[2,6]),((394823/1000000),[2,10]),((1893/3125),[6,11]),((1893/3125),[7]),((-1893/3125),[7,10]),((-394823/1000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(1,2,9),7,4,9,false⟩,113,43,33,562,29,544,0⟩,[((93/1000),[0,3]),((-93/1000),[0,12]),((-93/1000),[1]),((93/1000),[1,13]),((-586137/1000000),[3,9]),((400137/1000000),[3,13]),((586137/1000000),[8]),((-586137/1000000),[8,13]),((586137/1000000),[9,12]),((-400137/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,1,6,false⟩,67,585,27,31,0,0,561⟩,[((-93/1000),[0,3]),((-193080543/312500000),[0,6]),((222143043/312500000),[0,8]),((93/1000),[3,7]),((-93/1000),[6]),((222143043/312500000),[6,9]),((-222143043/312500000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(2,8,5),6,5,8,true⟩,471,50,38,41,39,0,0⟩,[((93/1000),[1,5]),((-93/1000),[1,11]),((113371/250000),[4,7]),((-90121/250000),[4,11]),((-113371/250000),[5,6]),((90121/250000),[5,10]),((113371/250000),[6,11]),((-113371/250000),[7,10])]⟩,
   ⟨.endpoint (0,2,6) true 559,[((96903/250000),[]),((-1),[1,7])]⟩,
   ⟨.endpoint (0,1,7) false 584,[((387767/1000000),[]),((-1),[0,8])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 36,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,7,8) false 539,[((-35509/125000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (2,5,8) false 39,[((-279/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,7) true 40,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 41,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 42,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 45,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 46,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (1,2,8) true 582,[((-16543/50000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 568,[((-151263/500000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 576,[((-119923/1000000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,4,7) false 27,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 29,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 30,[((-93/1000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,6,7) true 31,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,9) true 32,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 575,[((-107989/250000),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 569,[((-430939/1000000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 578,[((-145099/1000000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 579,[((-148957/250000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 553,[((-169999/1000000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,5) true 528,[((-2177/20000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,4,7) true 581,[((-292929/1000000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,9) true 83,[((-193151/500000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,4,5) true 13,[((-93/1000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,2) false 87,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,4) false 2,[((-347/500),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,9) false 580,[((-117087/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 541,[((-38769/250000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 570,[((-86209/200000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) true 16,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (5,6,8) true 50,[((-93/1000),[]),(1,[4,7]),((-1),[4,11]),((-1),[5,6]),(1,[5,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,2,8,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,11]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (1,5,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),((-1),[3,5]),(1,[3,13]),(1,[4]),((-1),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,4,9,1) [5,7] true (.standard 1),(0,1,4),(0,4,9),(0,1,9),false,true,false,(53103/62500),53,83⟩,[((-2335002439/7812500000),[]),((-231673/500000),[0,3]),((53103/62500),[0,12]),((12089/15625),[3,13]),((-12089/15625),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (0,4,9,1) [5,7] true (.standard 1),(0,1,4),(0,4,9),(0,1,9),false,true,false,(53103/62500),2,64⟩,[((-26848431/50000000),[]),((-37959/500000),[0,3]),((53103/62500),[0,12]),((347/500),[3,13]),((-347/500),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),113,576⟩,[((-70291307451/1000000000000),[]),((-1321/100000),[0,1]),((-106713/1000000),[0,6]),((119923/1000000),[0,12]),((586137/1000000),[1,7]),((-572927/1000000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),568,476⟩,[((-51161835753/500000000000),[]),((52093/1000000),[0,1]),((-97581/250000),[0,6]),((338231/1000000),[0,12]),((151263/500000),[1,7]),((-354619/1000000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,1,2,6) [7] true (.standard 0),(1,6,9),(1,2,9),(2,6,9),true,true,true,(2697/5000),32,113⟩,[((-163532223/1000000000),[]),((-279/1000),[0,1]),((-46737/1000000),[0,6]),((325737/1000000),[0,12]),((2697/5000),[1,7]),((-651/2500),[1,13]),((586137/1000000),[6,13]),((-586137/1000000),[7,12])]⟩]

def polynomialsRootpmmppmmppmp : List Polynomial := factorsRootpmmppmmppmp.map PhysicalFactor.polynomial

theorem factorsRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : ∀ p ∈ polynomialsRootpmmppmmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmppmmppmp_sound S hp) (signsRootpmmppmmppmp_sound S hp) (recordsRootpmmppmmppmp_sound S hp)
  decide +kernel

def midRootpmmppmmppmp : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((46647/125000),(10993/12500)),((147969/1000000),(38279/62500)),((40331/250000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(147351/250000)),((3022/15625),(120461/200000)),((397647/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmppmmppmp : Box := [((20567/25000),(208273/250000)),((165779/200000),(167881/200000)),((828897/1000000),(84051/100000)),((165779/200000),(841053/1000000)),((13591/62500),(74441/250000)),((380707/1000000),(11919/25000)),((718561/1000000),(761011/1000000)),((49133/200000),(15771/50000)),((227019/1000000),(93987/250000)),((631067/1000000),(779659/1000000)),((992959/1000000),1),((71343/250000),(320941/1000000)),((14193/50000),(158289/500000)),((496551/500000),1)]

def cutsRootpmmppmmppmp : List Cut := [
   ⟨35,11,true,(16499/100000)⟩,
   ⟨33,1,true,(107989/250000)⟩,
   ⟨36,1,true,(148957/250000)⟩,
   ⟨42,0,true,(789139/1000000)⟩,
   ⟨42,1,true,(788851/1000000)⟩,
   ⟨40,3,true,(123003/250000)⟩,
   ⟨43,3,true,(788851/1000000)⟩,
   ⟨44,12,true,(133089/1000000)⟩,
   ⟨15,1,false,(869889/1000000)⟩,
   ⟨15,2,true,(605437/1000000)⟩,
   ⟨15,10,true,(11677/12500)⟩,
   ⟨15,11,false,(27457/62500)⟩,
   ⟨23,11,true,(183937/1000000)⟩,
   ⟨24,12,true,(37731/250000)⟩,
   ⟨21,3,false,(877723/1000000)⟩,
   ⟨28,0,false,(436021/500000)⟩,
   ⟨28,12,false,(17467/40000)⟩,
   ⟨28,13,true,(116419/125000)⟩,
   ⟨37,5,true,(97713/500000)⟩,
   ⟨17,4,false,(442147/1000000)⟩,
   ⟨17,11,true,(118829/500000)⟩,
   ⟨45,4,true,(17783/100000)⟩,
   ⟨25,5,false,(293431/500000)⟩,
   ⟨12,7,false,(491363/1000000)⟩,
   ⟨19,6,false,(104261/125000)⟩,
   ⟨32,12,true,(21467/125000)⟩,
   ⟨46,6,true,(494293/1000000)⟩,
   ⟨34,9,true,(99079/200000)⟩,
   ⟨16,8,false,(556823/1000000)⟩,
   ⟨13,8,false,(24569/50000)⟩,
   ⟨27,9,false,(418861/500000)⟩,
   ⟨20,6,true,(70391/125000)⟩,
   ⟨38,5,true,(108257/500000)⟩,
   ⟨48,7,false,(2023/5000)⟩,
   ⟨41,4,false,(422103/1000000)⟩,
   ⟨41,5,true,(308559/1000000)⟩,
   ⟨39,8,false,(442359/1000000)⟩,
   ⟨39,9,true,(554089/1000000)⟩,
   ⟨51,2,false,(436021/500000)⟩,
   ⟨49,3,false,(869889/1000000)⟩,
   ⟨55,13,true,(943011/1000000)⟩,
   ⟨56,3,true,(20567/25000)⟩,
   ⟨56,13,true,(950907/1000000)⟩,
   ⟨52,6,true,(23377/40000)⟩,
   ⟨57,6,true,(614477/1000000)⟩,
   ⟨58,6,true,(318503/500000)⟩,
   ⟨59,6,true,(329337/500000)⟩,
   ⟨54,5,false,(136133/250000)⟩,
   ⟨14,1,true,(20567/25000)⟩,
   ⟨0,4,false,(6112/15625)⟩,
   ⟨1,9,false,(33441/40000)⟩,
   ⟨2,8,false,(437681/1000000)⟩,
   ⟨3,9,false,(417289/500000)⟩,
   ⟨5,4,true,(91681/500000)⟩,
   ⟨6,8,true,(98001/500000)⟩,
   ⟨7,9,false,(834369/1000000)⟩,
   ⟨8,6,false,(821143/1000000)⟩,
   ⟨9,9,false,(102629/125000)⟩,
   ⟨11,7,false,(100899/250000)⟩,
   ⟨42,0,true,(398901/500000)⟩,
   ⟨15,1,false,(426701/500000)⟩,
   ⟨15,2,true,(762133/1000000)⟩,
   ⟨15,10,true,(977651/1000000)⟩,
   ⟨15,11,false,(347567/1000000)⟩,
   ⟨21,3,false,(857909/1000000)⟩,
   ⟨28,0,false,(432233/500000)⟩,
   ⟨28,12,false,(99491/250000)⟩,
   ⟨17,4,false,(74441/250000)⟩,
   ⟨17,5,true,(12583/40000)⟩,
   ⟨17,11,true,(71343/250000)⟩,
   ⟨19,6,false,(761011/1000000)⟩,
   ⟨32,12,true,(205413/1000000)⟩,
   ⟨26,7,true,(8223/40000)⟩,
   ⟨16,8,false,(84847/200000)⟩,
   ⟨29,9,false,(779659/1000000)⟩,
   ⟨20,7,true,(49133/200000)⟩,
   ⟨47,4,true,(39673/200000)⟩,
   ⟨48,5,true,(380707/1000000)⟩,
   ⟨48,7,false,(15771/50000)⟩,
   ⟨31,9,true,(583377/1000000)⟩,
   ⟨30,8,true,(227019/1000000)⟩,
   ⟨39,8,false,(93987/250000)⟩,
   ⟨39,9,true,(37879/62500)⟩,
   ⟨18,6,true,(666123/1000000)⟩,
   ⟨51,2,false,(432233/500000)⟩,
   ⟨49,3,false,(426701/500000)⟩,
   ⟨50,0,true,(20567/25000)⟩,
   ⟨55,13,true,(121073/125000)⟩,
   ⟨56,3,true,(165779/200000)⟩,
   ⟨56,13,true,(973999/1000000)⟩,
   ⟨52,12,true,(207589/1000000)⟩,
   ⟨57,6,true,(349847/500000)⟩,
   ⟨59,6,true,(718561/1000000)⟩,
   ⟨53,12,true,(14193/50000)⟩,
   ⟨54,5,false,(11919/25000)⟩,
   ⟨14,1,true,(165779/200000)⟩,
   ⟨4,4,true,(13591/62500)⟩,
   ⟨10,9,true,(631067/1000000)⟩,
   ⟨15,1,false,(167881/200000)⟩,
   ⟨15,2,true,(828897/1000000)⟩,
   ⟨15,10,true,(992959/1000000)⟩,
   ⟨15,11,false,(320941/1000000)⟩,
   ⟨21,3,false,(841053/1000000)⟩,
   ⟨22,2,false,(84051/100000)⟩,
   ⟨22,12,false,(12867/40000)⟩,
   ⟨28,0,false,(208273/250000)⟩,
   ⟨28,12,false,(158289/500000)⟩,
   ⟨28,13,true,(496551/500000)⟩]

theorem midRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : midRootpmmppmmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmppmmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmppmmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmppmmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmppmmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : boxRootpmmppmmppmp.Holds x := by
  have hb := midRootpmmppmmppmp_sound S hp
  have hf := factorsRootpmmppmmppmp_sound S hp
  have b0 : Box.Holds [((789139/1000000),(436021/500000)),((788851/1000000),(869889/1000000)),((605437/1000000),(879759/1000000)),((788851/1000000),(877723/1000000)),((17783/100000),(442147/1000000)),((97713/500000),(293431/500000)),((70391/125000),(104261/125000)),((37733/200000),(491363/1000000)),((3022/15625),(24569/50000)),((99079/200000),(418861/500000)),((11677/12500),1),((118829/500000),(27457/62500)),((21467/125000),(17467/40000)),((116419/125000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmppmmppmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((398901/500000),(436021/500000)),((20567/25000),(426701/500000)),((762133/1000000),(436021/500000)),((20567/25000),(869889/1000000)),((91681/500000),(6112/15625)),((308559/1000000),(136133/250000)),((329337/500000),(821143/1000000)),((37733/200000),(100899/250000)),((98001/500000),(437681/1000000)),((554089/1000000),(102629/125000)),((977651/1000000),1),((118829/500000),(347567/1000000)),((21467/125000),(17467/40000)),((950907/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpmmppmmppmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((20567/25000),(432233/500000)),((165779/200000),(426701/500000)),((762133/1000000),(432233/500000)),((165779/200000),(426701/500000)),((39673/200000),(74441/250000)),((380707/1000000),(11919/25000)),((718561/1000000),(761011/1000000)),((49133/200000),(15771/50000)),((227019/1000000),(93987/250000)),((37879/62500),(779659/1000000)),((977651/1000000),1),((71343/250000),(347567/1000000)),((14193/50000),(99491/250000)),((973999/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpmmppmmppmp.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((20567/25000),(208273/250000)),((165779/200000),(167881/200000)),((828897/1000000),(84051/100000)),((165779/200000),(841053/1000000)),((13591/62500),(74441/250000)),((380707/1000000),(11919/25000)),((718561/1000000),(761011/1000000)),((49133/200000),(15771/50000)),((227019/1000000),(93987/250000)),((631067/1000000),(779659/1000000)),((992959/1000000),1),((71343/250000),(320941/1000000)),((14193/50000),(158289/500000)),((496551/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpmmppmmppmp.drop 96).take 12) (by decide +kernel)
  exact b3

theorem terminalRootpmmppmmppmp_checked : emptyBox polynomialsRootpmmppmmppmp[17]! boxRootpmmppmmppmp = true := by decide +kernel

theorem caseRootpmmppmmppmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmppmmppmp) : False :=
  by
  apply emptyBox_sound terminalRootpmmppmmppmp_checked (boxRootpmmppmmppmp_sound S hp)
  apply factorsRootpmmppmmppmp_sound S hp
  exact List.getElem_mem (l := polynomialsRootpmmppmmppmp) (n := 17) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
