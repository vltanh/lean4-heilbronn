module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmpm

/-! Exact signed and affine deductions for rootppppmpmm. -/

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

def pathRootppppmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false]

def inputRootppppmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(276637/500000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : inputRootppppmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp))) (boxRootppppmpm_sound S (scope_sound (earlier := pathRootppppmpm) (later := pathRootppppmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmpmm : List SignStep := [
   .box (0,7,9) true (11597223463/250000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (28550182143/500000000000),
   .box (3,5,9) false (-1619897097/500000000000),
   .box (4,5,8) true (6331949667/250000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (7614602079/12500000000) .box,
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨6,1,2,4,7⟩ (Bracket.fact (6,2,4) true),
   .plucker ⟨6,2,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,2,4) true),
   .plucker ⟨7,1,2,4,8⟩ (Bracket.fact (7,4,8) false)]

def tableRootppppmpmm : List SFact := conclusions (initial ++ pathRootppppmpmm) traceRootppppmpmm

theorem signsRootppppmpmm_checked :
    replaySigns inputRootppppmpmm (initial ++ pathRootppppmpmm) traceRootppppmpmm = some tableRootppppmpmm := by decide +kernel

theorem signsRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : AllHold (SFact.Holds V) tableRootppppmpmm :=
  S.stage_signs hp (inputRootppppmpmm_sound S hp) signsRootppppmpmm_checked

def seedsRootppppmpmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(390831989883/1000000000000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.ancestor ⟨135,true,(148193/1000000)⟩ 1,(148193/1000000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6],(279/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 3,(60101/500000)),
   (.cost (2,4,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.ancestor ⟨289,true,(18341/125000)⟩ 4,(18341/125000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.ancestor ⟨359,true,(189701/1000000)⟩ 5,(189701/1000000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (4,7,8) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [7],(279/1000)),
   (.cost (5,6,9) true [],(93/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 6,(12089/15625)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,7) true .box,(75861287579/100000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.ancestor ⟨123,false,(721/1000)⟩ 7,(721/1000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨125,false,(36731/62500)⟩ 8,(36731/62500)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,3,4) true .box,(7614602079/12500000000)),
   (.cap (1,4,8) false .box,(5270749661/6250000000)),
   (.cap (1,4,9) true .box,(36504349281/100000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,5) true .box,(773729599997/1000000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,7,8) false .box,(62998651359/125000000000)),
   (.cap (3,4,9) true .box,(3160709891/6250000000)),
   (.cap (4,8,9) false .box,(71171996879/100000000000))]

def ancestorsRootppppmpmm : Array Endpoint := #[
   ⟨29,true,(374863/1000000)⟩,
   ⟨135,true,(148193/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨248,true,(60101/500000)⟩,
   ⟨289,true,(18341/125000)⟩,
   ⟨359,true,(189701/1000000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨123,false,(721/1000)⟩,
   ⟨125,false,(36731/62500)⟩]

theorem seedsRootppppmpmm_checked :
    (seedsRootppppmpmm.all (fun (b,v) => b.check inputRootppppmpmm tableRootppppmpmm ancestorsRootppppmpmm v)) = true := by decide +kernel

private theorem ancestorRootppppmpmmValue0 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue1 :
    recordAt recordsGlobalFinal 128 = (⟨135,true,(148193/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue2 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue3 :
    recordAt recordsGlobalFinal 136 = (⟨248,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue4 :
    recordAt recordsGlobalFinal 127 = (⟨289,true,(18341/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue5 :
    recordAt recordsGlobalFinal 122 = (⟨359,true,(189701/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue6 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue7 :
    recordAt recordsRootppppmpm 10 = (⟨123,false,(721/1000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmpmmValue8 :
    recordAt recordsGlobalFinal 116 = (⟨125,false,(36731/62500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : RecordsHold A ancestorsRootppppmpmm := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 141)
  · change (⟨135,true,(148193/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 128)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 137)
  · change (⟨248,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 136)
  · change (⟨289,true,(18341/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 127)
  · change (⟨359,true,(189701/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 122)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 120)
  · change (⟨123,false,(721/1000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue7 ▸ (S.area_record (recordsRootppppmpm_sound S (scope_sound (earlier := pathRootppppmpm) (later := pathRootppppmpmm) (by decide +kernel) hp)) 10)
  · change (⟨125,false,(36731/62500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmpmmValue8 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmpmm) (by decide +kernel) hp)) 116)

def stepsRootppppmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [56,28,18],⟨127,false,(2167/3125)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,34,42],⟨246,false,(40173/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,27,34],⟨469,false,(58773/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,28,44],⟨279,false,(58773/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [11,4,19,0,49],⟨129,true,(29239/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,8⟩)) [29,0,11,7,51],⟨128,true,(111523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [28,13,32,11,68],⟨246,true,(105547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [74,72,34,11,64],⟨126,true,(99371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [28,34,30,32,71],⟨246,true,(124531/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [30,2,19,5,56],⟨49,true,(199801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,76,44,70],⟨247,true,(129521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [30,4,19,8,54],⟨129,true,(64237/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 4 9)) [5,21,30,3,77,12,53],⟨145,true,(138771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 9)) [1,30,17,5,4,23,56],⟨39,true,(48677/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 5 6 9)) [39,30,46,23,40,76,63],⟨369,true,(128439/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [76,56,75],⟨146,false,(327769/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [78,56,18],⟨127,false,(656919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [30,56,61],⟨129,false,(137621/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,75,22],⟨127,true,(285371/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,76,34],⟨469,false,(556199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [78,64,44],⟨279,false,(551209/1000000)⟩⟩,
   ⟨.support (.pentagon (9,2,8,3,4) true) [30,66],⟨239,true,(14037/40000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [11],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,3,true⟩) [48,12,6,3,50,55],⟨235,false,(674361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [48,12,6,3,81,17,89],⟨359,true,(191997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,1,false⟩) [56,78,18,86,48,49],⟨17,false,(659749/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,9,false⟩) [56,78,18,86,4,53,54],⟨79,false,(4387/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,1,9,false⟩) [56,78,18,86,85,61],⟨179,false,(409237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [84,32,22,75,48,93],⟨16,false,(646927/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,9,false⟩) [84,32,22,75,4,53,94],⟨69,false,(357459/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,1,9,false⟩) [84,32,22,75,85,95],⟨169,false,(225593/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [83,41,22,18,49,96],⟨17,false,(645949/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [83,41,22,18,4,54,97],⟨79,false,(321213/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,1,9,false⟩) [83,41,22,18,61,98],⟨179,false,(374957/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,86,16,20],⟨167,true,(119529/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [62,82,34,25,12,15,21],⟨156,true,(98991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,76,56,19],⟨146,false,(617221/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,5,false⟩) [64,44,35,78,12,80,21],⟨157,true,(1711/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [88,47,34,32,53,100],⟨69,false,(10798/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [88,47,34,32,85,101],⟨169,false,(53499/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [88,47,34,32,78,30],⟨246,true,(2171/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,9,false⟩) [87,47,44,41,54,106],⟨79,false,(630537/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [87,47,44,41,61,107],⟨179,false,(21619/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [87,47,44,41,108,30],⟨247,true,(139273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,108,34],⟨469,false,(270893/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,111,44],⟨279,false,(541457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [108,79,34,11,64],⟨126,true,(106487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [111,34,30,32,113],⟨246,true,(143121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [26,14,38,10,90],⟨138,true,(25447/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,115,44,112],⟨247,true,(28739/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 4)) [23,103,14,31,11,39,55],⟨456,true,(142057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 4 9)) [30,103,19,31,79,118,56],⟨569,true,(3397/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [117,56,18],⟨127,false,(128549/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,114,102],⟨127,true,(39877/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,115,34],⟨469,false,(537609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [117,64,44],⟨279,false,(107407/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,3,8,true⟩) [56,117,18,121,116,26,38],⟨378,true,(111067/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [120,32,102,114,48,99],⟨16,false,(80073/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [120,32,102,114,116,26,124],⟨368,true,(13999/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,3,4),7,5,6,false⟩) [59,37,18,16,103,39,118],⟨567,true,(25351/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [104,41,102,18,49,125],⟨17,false,(637063/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [104,41,102,18,116,38,126],⟨378,true,(56261/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,121,16,105],⟨167,true,(25289/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,115,56,19],⟨146,false,(593857/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [123,47,34,32,53,109],⟨69,false,(684041/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [123,47,34,32,85,110],⟨169,false,(26233/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [123,47,34,32,117,30],⟨246,true,(72533/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [122,47,44,41,61,133],⟨179,false,(337661/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [122,47,44,41,134,30],⟨247,true,(36287/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,134,34],⟨469,false,(33479/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,136,44],⟨279,false,(267791/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [134,79,34,11,64],⟨126,true,(6719/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [136,34,30,32,138],⟨246,true,(9107/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,140,44,137],⟨247,true,(145787/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [141,56,18],⟨127,false,(640653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,139,130],⟨127,true,(326949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,140,34],⟨469,false,(267509/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [141,64,44],⟨279,false,(534943/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [142,32,130,139,48,128],⟨16,false,(127691/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [142,32,130,139,116,26,129],⟨368,true,(112327/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [131,41,130,18,49,146],⟨17,false,(315677/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [131,41,130,18,4,54,132],⟨79,false,(38997/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [131,41,130,18,116,38,147],⟨378,true,(113343/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,143,16,105],⟨167,true,(127539/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,140,56,19],⟨146,false,(590601/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [145,47,34,32,53,149],⟨69,false,(170533/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [145,47,34,32,85,135],⟨169,false,(417783/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [145,47,34,32,141,30],⟨246,true,(145997/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [144,47,44,41,61,154],⟨179,false,(167997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [144,47,44,41,155,30],⟨247,true,(146013/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,155,34],⟨469,false,(534733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,157,44],⟨279,false,(534717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [155,79,34,11,64],⟨126,true,(53829/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [157,34,30,32,159],⟨246,true,(73049/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,161,44,158],⟨247,true,(36527/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [162,56,18],⟨127,false,(160083/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,160,151],⟨127,true,(328197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,161,34],⟨469,false,(66829/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [162,64,44],⟨279,false,(267311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [163,32,151,160,48,148],⟨16,false,(127479/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [163,32,151,160,116,26,150],⟨368,true,(112479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [152,41,151,18,49,167],⟨17,false,(315201/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [152,41,151,18,4,54,153],⟨79,false,(311413/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [152,41,151,18,116,38,168],⟨378,true,(113479/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,164,16,105],⟨167,true,(127711/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,161,56,19],⟨146,false,(118023/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [166,47,34,32,53,170],⟨69,false,(340909/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [166,47,34,32,85,156],⟨169,false,(208707/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [166,47,34,32,162,30],⟨246,true,(7307/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [165,47,44,41,61,175],⟨179,false,(67139/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [165,47,44,41,176,30],⟨247,true,(146143/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,176,34],⟨469,false,(53459/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,178,44],⟨279,false,(534587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [176,79,34,11,64],⟨126,true,(53841/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [178,34,30,32,180],⟨246,true,(36539/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,182,44,179],⟨247,true,(146157/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [183,56,18],⟨127,false,(640283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,181,172],⟨127,true,(328393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,182,34],⟨469,false,(267287/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [183,64,44],⟨279,false,(534573/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [184,32,172,181,48,169],⟨16,false,(637219/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [184,32,172,181,116,26,171],⟨368,true,(22501/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [173,41,172,18,49,188],⟨17,false,(630257/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [173,41,172,18,4,54,174],⟨79,false,(155663/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [173,41,172,18,116,38,189],⟨378,true,(227/2000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,185,16,105],⟨167,true,(63869/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,182,56,19],⟨146,false,(295021/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [187,47,34,32,53,191],⟨69,false,(68177/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [187,47,34,32,85,177],⟨169,false,(417349/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [187,47,34,32,183,30],⟨246,true,(73081/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [186,47,44,41,61,196],⟨179,false,(83911/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [186,47,44,41,197,30],⟨247,true,(146163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,197,34],⟨469,false,(66821/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,199,44],⟨279,false,(534567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [197,79,34,11,64],⟨126,true,(53843/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [199,34,30,32,201],⟨246,true,(29233/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [30,41,203,44,200],⟨247,true,(29233/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 5 6 9)) [39,30,119,23,92,203,63],⟨369,true,(8539/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [204,56,18],⟨127,false,(25611/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [32,202,193],⟨127,true,(41053/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [64,203,34],⟨469,false,(106913/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [204,64,44],⟨279,false,(106913/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,2,7,true⟩) [48,12,6,3,52,206],⟨257,false,(326601/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [206,32,193,202,48,190],⟨16,false,(79649/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,3,8,true⟩) [206,32,193,202,116,26,192],⟨368,true,(112509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,1,false⟩) [194,41,193,18,49,211],⟨17,false,(126047/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [194,41,193,18,4,54,195],⟨79,false,(311313/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,3,8,true⟩) [194,41,193,18,116,38,212],⟨378,true,(113503/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,207,16,105],⟨167,true,(63871/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,203,56,19],⟨146,false,(590031/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [209,47,34,32,53,214],⟨69,false,(340881/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [209,47,34,32,85,198],⟨169,false,(417339/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [209,47,34,32,204,30],⟨246,true,(73083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [208,47,44,41,61,219],⟨179,false,(83909/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [208,47,44,41,220,30],⟨247,true,(73083/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,6,false⟩) [208,47,44,41,69,34],⟨267,false,(24577/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,4) 7)) [56,222,18],⟨127,false,(320137/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [32,202,216],⟨127,true,(82107/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,5) 6)) [220,31,118],⟨245,true,(381223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [64,220,34],⟨469,false,(133641/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [64,222,44],⟨279,false,(133641/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 3 4 8)) [38,225,29,16,26,18,90],⟨178,true,(164613/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [43,18,229],⟨148,true,(350613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,1,7,false⟩) [48,12,6,3,213,224],⟨157,false,(112421/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,1,8,true⟩) [56,222,18,225,73,60],⟨178,false,(75273/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,2,9,false⟩) [224,32,216,202,79,228],⟨269,false,(165803/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [217,41,216,18,4,54,218],⟨79,false,(311311/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,3,false⟩) [217,41,216,18,10,23,25],⟨237,true,(14591/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,7,true⟩) [91,39,31,25,225,16,105],⟨167,true,(127743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,4,false⟩) [64,42,34,220,56,19],⟨146,false,(59003/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,8,9,false⟩) [64,44,35,222,36,67],⟨789,false,(237043/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [228,47,34,32,53,234],⟨69,false,(681761/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,9,false⟩) [228,47,34,32,85,221],⟨169,false,(417337/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,1,9,false⟩) [227,47,44,41,61,240],⟨179,false,(167817/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [32,202,236],⟨127,true,(328429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,6) 7)) [41,18,236],⟨146,true,(313743/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,true⟩) [56,220,243,202,48,51],⟨26,false,(274061/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [237,41,236,18,4,54,239],⟨79,false,(622621/1000000)⟩⟩]

def recordsRootppppmpmm : Array Endpoint := recordsThrough seedsRootppppmpmm stepsRootppppmpmm 178

private theorem areaRootppppmpmmSlice0 :
    runArea tableRootppppmpmm (seedRecords seedsRootppppmpmm) ((stepsRootppppmpmm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 20) := by decide +kernel

private theorem areaRootppppmpmmSlice1 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 20) ((stepsRootppppmpmm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 40) := by decide +kernel

private theorem areaRootppppmpmmSlice2 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 40) ((stepsRootppppmpmm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 60) := by decide +kernel

private theorem areaRootppppmpmmSlice3 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 60) ((stepsRootppppmpmm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 80) := by decide +kernel

private theorem areaRootppppmpmmSlice4 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 80) ((stepsRootppppmpmm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 100) := by decide +kernel

private theorem areaRootppppmpmmSlice5 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 100) ((stepsRootppppmpmm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 120) := by decide +kernel

private theorem areaRootppppmpmmSlice6 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 120) ((stepsRootppppmpmm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 140) := by decide +kernel

private theorem areaRootppppmpmmSlice7 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 140) ((stepsRootppppmpmm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 160) := by decide +kernel

private theorem areaRootppppmpmmSlice8 :
    runArea tableRootppppmpmm (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 160) ((stepsRootppppmpmm.drop 160).take 18) =
      some (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 178) := by decide +kernel

theorem recordsRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : RecordsHold A recordsRootppppmpmm := by
  have hsigns := signsRootppppmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmpmm_sound S hp) (ancestorsRootppppmpmm_sound S hp) seedsRootppppmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 20) :=
    S.run_area hsigns hbase areaRootppppmpmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 40) :=
    S.run_area hsigns h0 areaRootppppmpmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 60) :=
    S.run_area hsigns h1 areaRootppppmpmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 80) :=
    S.run_area hsigns h2 areaRootppppmpmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 100) :=
    S.run_area hsigns h3 areaRootppppmpmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 120) :=
    S.run_area hsigns h4 areaRootppppmpmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 140) :=
    S.run_area hsigns h5 areaRootppppmpmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 160) :=
    S.run_area hsigns h6 areaRootppppmpmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmpmm stepsRootppppmpmm 178) :=
    S.run_area hsigns h7 areaRootppppmpmmSlice8
  exact h8

def factorsRootppppmpmm : List PhysicalFactor := [
   ⟨.quadArea (1,2,8,4) true (.original (.scalar 56)) [6,7] 73 11 230 29,[((-21072191913/500000000000),[]),((-815473497/12500000000),[0,1]),((815473497/12500000000),[0,10]),((-407101/500000),[1]),((10992998497/12500000000),[1,11]),((-407101/500000),[3,11]),((407101/500000),[10])]⟩,
   ⟨.quadArea (4,1,2,8) false (.original (.contact 1)) [6,7] 11 230 29 73,[((-6702643823/500000000000),[]),(1,[0,1,3]),((-1),[0,1,10]),((-407101/500000),[0,3]),((407101/500000),[0,10]),((-407101/500000),[1]),((-1),[1,3,11]),(1,[1,10]),((407101/500000),[1,11])]⟩,
   ⟨.quadArea (1,2,4,9) false (.original (.scalar 56)) [6,7] 11 79 19 30,[((-32271/500000),[]),((-712073497/12500000000),[0,1]),((-411237/500000),[0,3]),((10992998497/12500000000),[0,12]),((712073497/12500000000),[1,13]),((411237/500000),[3,13]),((-411237/500000),[12])]⟩,
   ⟨.quadArea (4,1,8,3) true (.original (.contact 2)) [7] 230 14 38 116,[((-2366571/125000000),[]),((30161/62500),[0]),((-1),[0,2,3]),(1,[0,2,10]),((32339/62500),[0,3]),((-1),[0,10]),(1,[2,3,11]),((-32339/62500),[2,10]),((-32339/62500),[3,11]),((32339/62500),[10]),((-30161/62500),[11])]⟩,
   ⟨.quadArea (4,9,2,8) false (.original (.scalar 64)) [6,7] 30 45 29 36,[((-1102312441/62500000000),[]),((-407101/500000),[1]),((407101/500000),[1,11]),((-77373/100000),[3,11]),((-5059/125000),[3,13]),((77373/100000),[10]),((5059/125000),[10,13]),((-5059/125000),[11,12]),((5059/125000),[12])]⟩,
   ⟨.quadArea (9,2,8,4) true (.original (.scalar 64)) [6,7] 36 30 45 29,[((-16768179/500000000),[]),((-407101/500000),[1]),((77373/100000),[1,11]),((5059/125000),[1,13]),((-407101/500000),[3,11]),((407101/500000),[10]),((-5059/125000),[10,13]),((5059/125000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,6,9,true⟩,48,12,3,6,239,233,240⟩,[((4215799143732763/12500000000000000),[]),((-93/1000),[0,6]),((93/1000),[0,12]),((93/1000),[1,7]),((-93/1000),[1,13]),((-9671190683/12500000000),[4,7]),((9671190683/12500000000),[4,13]),((9671190683/12500000000),[5,6]),((-9671190683/12500000000),[5,12]),((-6183690683/12500000000),[6,13]),((6183690683/12500000000),[7,12])]⟩,
   ⟨.barycentric ⟨⟨(0,2,1),5,7,9,true⟩,48,12,3,6,245,228,241⟩,[((3850095676740143/12500000000000000),[]),((-93/1000),[0,8]),((93/1000),[0,12]),((93/1000),[1,9]),((-93/1000),[1,13]),((-9671190683/12500000000),[4,9]),((9671190683/12500000000),[4,13]),((9671190683/12500000000),[5,8]),((-9671190683/12500000000),[5,12]),((-6183690683/12500000000),[8,13]),((6183690683/12500000000),[9,12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,56,220,243,202,0,0,5⟩,[((-73083/500000),[0,1]),((-53843/500000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,1,4,true⟩,56,220,243,202,0,11,0⟩,[((313743/1000000),[0,1]),((7071210997/12500000000),[0,3]),((-10992998497/12500000000),[0,6]),((-313743/1000000),[1]),((-10992998497/12500000000),[3,7]),((10992998497/12500000000),[6])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),7,2,4,false⟩,56,222,18,242,11,0,0⟩,[((73083/500000),[0,1]),((-73083/500000),[0,3]),((9165923497/12500000000),[1]),((-10992998497/12500000000),[1,9]),((10992998497/12500000000),[3,9]),((-10992998497/12500000000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,2,7),6,2,4,false⟩,224,32,236,202,11,0,222⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((109897/250000),[1]),((-320137/500000),[1,7]),((53843/500000),[1,9]),((320137/500000),[3,7]),((-53843/500000),[3,9]),((-320137/500000),[6]),((53843/500000),[8])]⟩,
   ⟨.barycentric ⟨⟨(1,3,4),7,1,3,false⟩,59,37,18,16,0,0,14⟩,[((-93/1000),[]),((-6452102079/12500000000),[0]),((-93/1000),[0,3]),((7614602079/12500000000),[0,8]),((93/1000),[2,3]),((-7614602079/12500000000),[2,8]),((7614602079/12500000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(1,6,4),7,2,4,false⟩,237,41,18,236,11,220,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((40403/100000),[1]),((93/1000),[1,7]),((-59003/100000),[1,9]),((-93/1000),[3,7]),((59003/100000),[3,9]),((93/1000),[6]),((-59003/100000),[8])]⟩,
   ⟨.barycentric ⟨⟨(2,3,5),6,1,9,true⟩,91,39,31,25,79,17,21⟩,[((-36768573/1000000000),[]),((93/1000),[0]),((93/1000),[0,1]),((93/1000),[0,4]),((-674361/1000000),[0,6]),((395361/1000000),[0,12]),((-93/1000),[1,13]),((93/1000),[2,12]),((-93/1000),[4,13]),((93/1000),[5,12]),((674361/1000000),[6,13]),((-674361/1000000),[7,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,5),6,3,5,false⟩,91,39,31,25,24,0,0⟩,[((-93/1000),[1,2]),((93/1000),[1,5]),((-581361/1000000),[2,4]),((674361/1000000),[2,6]),((674361/1000000),[4,7]),((581361/1000000),[5]),((-674361/1000000),[5,6]),((-674361/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,2,9,true⟩,62,205,34,25,0,89,0⟩,[((-93/1000),[1,2]),((428341832661/500000000000),[1,7]),((-381841832661/500000000000),[1,13]),((93/1000),[2,12]),((428341832661/500000000000),[6,13]),((-428341832661/500000000000),[7,12]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),6,7,8,false⟩,62,205,34,25,65,215,238⟩,[((16822519330262450236299/62500000000000000000000),[]),((-8539/62500),[1,9]),((8539/62500),[1,11]),((93/1000),[2,8]),((-93/1000),[2,10]),((428341832661/500000000000),[6,9]),((-428341832661/500000000000),[6,11]),((-428341832661/500000000000),[7,8]),((428341832661/500000000000),[7,10]),((267029832661/500000000000),[8,11]),((93/1000),[8,13]),((-93/1000),[9]),((-267029832661/500000000000),[9,10]),((-93/1000),[9,12]),((-93/1000),[10,13]),((93/1000),[11]),((93/1000),[11,12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,0,1,true⟩,64,42,34,220,0,2,4⟩,[((-5941863/250000000),[]),((-279/1000),[0,1]),((-93/1000),[0,3]),((77373/100000),[0,6]),((-73083/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,0,2,false⟩,64,42,34,220,0,5,8⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-73083/500000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,1,5,false⟩,64,42,34,220,12,80,21⟩,[((-5941863/250000000),[]),((-279/1000),[0,1]),((-93/1000),[0,3]),((-63891/250000),[0,4]),((77373/100000),[0,6]),((-73083/500000),[0,12]),((279/1000),[1,5]),((93/1000),[3,5]),((-93/1000),[4]),((77373/100000),[4,7]),((-73083/500000),[4,13]),((-77373/100000),[5,6]),((73083/500000),[5,12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,2,9,true⟩,64,42,34,220,0,30,0⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-68073/100000),[1,13]),((-93/1000),[3,13]),((77373/100000),[6,13]),((-77373/100000),[7,12]),((93/1000),[12])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),7,0,1,true⟩,64,44,35,222,0,2,4⟩,[((-5941863/250000000),[]),((-93/1000),[0,1]),((-279/1000),[0,3]),((77373/100000),[0,8]),((-73083/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,7,5),6,1,5,true⟩,210,127,31,32,57,231,0⟩,[((6718063169/31250000000),[]),((25351/250000),[0,1]),((229399/500000),[0,4]),((-326601/500000),[0,6]),((93/1000),[0,8]),((-25351/250000),[1,5]),((-326601/500000),[4,7]),((93/1000),[4,9]),((326601/500000),[5,6]),((-93/1000),[5,8])]⟩,
   ⟨.endpoint (2,3,4) true 90,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,6,7) false 223,[((24577/100000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.relation (.anchorQuad false) true,[(1,[0,1]),((-1),[0,3]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 26,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 222,[((-73083/500000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,9) true 30,[((-347/500),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,4,5) true 226,[((-381223/1000000),[]),(1,[1]),((-1),[1,5]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (2,4,6) true 220,[((-73083/500000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,7,9) true 35,[((-279/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) false 32,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 33,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 34,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 38,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 39,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (4,6,7) false 41,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 42,[((-279/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,5) false 12,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 14,[((721/1000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) true 16,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,4,7) false 18,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 19,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,9) true 21,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (1,6,7) true 236,[((-127743/1000000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,6,7) true 9,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.pentagon (6,2,8,3,4) true false (.original (.scalar 69)),[((40173/100000),[]),((-1023/1000),[1]),((1023/1000),[1,2]),((-40173/100000),[2,3]),((-62127/100000),[2,6]),((-62127/100000),[3,7]),((62127/100000),[6]),((62127/100000),[7])]⟩,
   ⟨.relation (.quad (1,8,3,4) [7] false) true,[((551/1000),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,3,4,9) [7] false) true,[((551/1000),[]),((-1),[0]),(1,[0,12]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,5) [6] false) true,[((-449/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[2,4]),(1,[2,10]),(1,[5]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,7,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[8,11]),(1,[8,13]),(1,[9,10]),((-1),[9,12])]⟩,
   ⟨.relation (.quad (3,4,9,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,13]),((-1),[10,13]),((-1),[11]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.quadSupport (1,2,8,4) true (.original (.scalar 56)) [6,7] (.standard 1),[((-372398497/12500000000),[0,1]),((372398497/12500000000),[0,10]),((-53103/62500),[1]),((10992998497/12500000000),[1,11]),((-53103/62500),[3,11]),((53103/62500),[10])]⟩,
   ⟨.quadSupport (4,1,2,8) false (.original (.contact 1)) [6,7] (.standard 1),[(1,[0,1,3]),((-1),[0,1,10]),((-53103/62500),[0,3]),((53103/62500),[0,10]),((-53103/62500),[1]),((-1),[1,3,11]),(1,[1,10]),((53103/62500),[1,11])]⟩,
   ⟨.quadSupport (1,2,4,9) false (.original (.scalar 56)) [6,7] (.opposite [] [6,7] (139/10)),[((5165751503/12500000000),[0,1]),((-12927/10000),[0,3]),((10992998497/12500000000),[0,12]),((-5165751503/12500000000),[1,13]),((12927/10000),[3,13]),((-12927/10000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,3,7) [6] true (.standard 0),(1,2,7),(1,2,3),(1,3,7),true,true,true,(2697/5000),242,55⟩,[((-236797309/1000000000),[]),((-210971/1000000),[0]),((-510029/1000000),[0,1]),((721/1000),[0,8]),((328429/1000000),[1,2]),((227/1250),[1,9]),((-2697/5000),[2,8]),((2697/5000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,3,7,1) [6] true (.opposite [6] [] (149/20)),(1,2,3),(2,3,7),(1,2,7),true,true,true,(13857/20000),55,235⟩,[((-10520111/100000000),[]),((-27347/50000),[0]),((-14591/100000),[0,1]),((13857/20000),[0,8]),((8703/50000),[1,2]),((-563/20000),[1,9]),((-721/1000),[2,8]),((721/1000),[9])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,8,3) [6] true (.standard 0),(1,2,3),(1,2,8),(1,3,8),true,true,false,(2697/5000),55,73⟩,[((-80408083/1000000000),[]),((111523/1000000),[0]),((-293123/1000000),[0,1]),((227/1250),[0,10]),((-427877/1000000),[1,2]),((721/1000),[1,11]),((2697/5000),[2,10]),((-2697/5000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (7,1,2,8) [6] true (.standard 0),(1,7,8),(1,2,7),(2,7,8),false,true,false,(2697/5000),232,242⟩,[((-24721836117/125000000000),[]),((-75273/125000),[0,1]),((391213/1000000),[0,8]),((210971/1000000),[0,10]),((981/15625),[1,9]),((2697/5000),[1,11]),((-328429/1000000),[8,11]),((328429/1000000),[9,10])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,7,9) [6] true (.opposite [] [6] (149/20)),(1,2,9),(1,2,7),(1,7,9),true,true,true,(13857/20000),85,242⟩,[((-45198727409/250000000000),[]),((-186063/1000000),[0,1]),((-71183/500000),[0,8]),((328429/1000000),[0,12]),((137621/250000),[1,9]),((-364421/1000000),[1,13]),((13857/20000),[8,13]),((-13857/20000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (2,7,9,1) [6] true (.standard 0),(1,2,7),(2,7,9),(1,2,9),true,true,true,(2697/5000),224,35⟩,[((-89318223/500000000),[]),((-279/1000),[0,1]),((-651/2500),[0,8]),((2697/5000),[0,12]),((189937/500000),[1,9]),((-50437/500000),[1,13]),((320137/500000),[8,13]),((-320137/500000),[9,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,8,3,4) [7] true (.opposite [7] [] (149/20)),(1,4,8),(1,3,8),(1,3,4),false,false,true,(13857/20000),60,116⟩,[((407164295876533/781250000000000),[]),((940437161/6250000000),[0]),((25447/125000),[0,3]),((-2212787161/6250000000),[0,10]),((-13857/20000),[2,3]),((5270749661/6250000000),[2,10]),((244637/500000),[3,11]),((-244637/500000),[10]),((-5270749661/6250000000),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,2,8) [6,7] true (.standard 1),(4,8,9),(2,4,9),(2,4,8),false,true,false,(53103/62500),67,30⟩,[((-24696682917013/50000000000000),[]),((-13792803121/100000000000),[1]),((53103/62500),[1,11]),((-71171996879/100000000000),[1,13]),((-347/500),[3,11]),((55607196879/100000000000),[3,13]),((347/500),[10]),((2432/15625),[10,13]),((-2432/15625),[11,12]),((-55607196879/100000000000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,9,2,8) [6,7] true (.standard 1),(4,8,9),(2,4,9),(2,4,8),false,true,false,(53103/62500),45,64⟩,[((-21587067/100000000),[]),((-71331/125000),[1]),((53103/62500),[1,11]),((-279/1000),[1,13]),((-77373/100000),[3,11]),((101541/500000),[3,13]),((77373/100000),[10]),((37959/500000),[10,13]),((-37959/500000),[11,12]),((-101541/500000),[12])]⟩,
   ⟨.supportEnvelope ⟨.quad (7,9,2,8) [6] true (.standard 0),(7,8,9),(2,7,9),(2,7,8),false,true,false,(2697/5000),238,35⟩,[((-66134997/500000000),[]),((-32657/500000),[1,9]),((2697/5000),[1,11]),((-237043/500000),[1,13]),((-279/1000),[8,11]),((106843/500000),[8,13]),((279/1000),[9,10]),((-106843/500000),[9,12]),((651/2500),[10,13]),((-651/2500),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,6,9,1,0) true,(0,2,6),(0,1,2),(1,2,6),true,false,true,(1023/1000),244,0⟩,[((-76463019/500000000),[]),((-237439/500000),[0,1]),((1023/1000),[0,6]),((279/1000),[1,7])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (2,8,3,7,1) true,(1,2,8),(1,2,7),(2,7,8),true,true,false,(1023/1000),58,242⟩,[((-3943169624675331/15625000000000000),[]),((-288370891/3906250000),[0,1]),((12006155439/15625000000),[0,8]),((-694571/1000000),[0,10]),((-3978219561/15625000000),[1,9]),((328429/1000000),[1,11]),((-1023/1000),[8,11]),((1023/1000),[9,10])]⟩]

def polynomialsRootppppmpmm : List Polynomial := factorsRootppppmpmm.map PhysicalFactor.polynomial

theorem factorsRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : ∀ p ∈ polynomialsRootppppmpmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmpmm_sound S hp) (signsRootppppmpmm_sound S hp) (recordsRootppppmpmm_sound S hp)
  decide +kernel

def midRootppppmpmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(276637/500000)),((105749/1000000),(599997/1000000)),((134643/500000),(171459/200000)),((37733/200000),(182781/250000)),((51829/125000),(857179/1000000)),((487309/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootppppmpmm : Box := [((798101/1000000),(872529/1000000)),((798101/1000000),(83613/100000)),((571849/1000000),(135747/200000)),((798101/1000000),(83613/100000)),((5329/50000),(227461/500000)),((111223/1000000),(599997/1000000)),((49401/100000),(668519/1000000)),((61727/200000),(545503/1000000)),((57317/125000),(26733/40000)),((739739/1000000),(86261/100000)),((484101/500000),1),((111223/1000000),(218119/1000000)),((5329/50000),(71077/500000)),((935059/1000000),1)]

def cutsRootppppmpmm : List Cut := [
   ⟨24,3,true,(380947/1000000)⟩,
   ⟨30,3,true,(24501/31250)⟩,
   ⟨30,12,false,(1159/6250)⟩,
   ⟨42,2,false,(193527/250000)⟩,
   ⟨40,7,false,(63941/100000)⟩,
   ⟨36,6,true,(5809/20000)⟩,
   ⟨34,6,false,(200817/250000)⟩,
   ⟨39,8,false,(187979/250000)⟩,
   ⟨31,4,false,(498217/1000000)⟩,
   ⟨32,6,false,(366637/500000)⟩,
   ⟨29,8,false,(366637/500000)⟩,
   ⟨53,1,true,(24501/31250)⟩,
   ⟨54,0,true,(24501/31250)⟩,
   ⟨65,9,true,(129279/250000)⟩,
   ⟨66,9,true,(132807/250000)⟩,
   ⟨67,10,true,(741849/1000000)⟩,
   ⟨62,10,true,(767613/1000000)⟩,
   ⟨0,10,true,(398187/500000)⟩,
   ⟨63,10,true,(161529/200000)⟩,
   ⟨1,10,true,(162369/200000)⟩,
   ⟨64,13,true,(215619/250000)⟩,
   ⟨2,13,true,(110707/125000)⟩,
   ⟨69,8,true,(6574/15625)⟩,
   ⟨70,8,true,(84943/200000)⟩,
   ⟨56,11,false,(585323/1000000)⟩,
   ⟨3,11,false,(576267/1000000)⟩,
   ⟨71,11,false,(551133/1000000)⟩,
   ⟨57,2,false,(709063/1000000)⟩,
   ⟨59,2,true,(76543/200000)⟩,
   ⟨4,10,true,(819049/1000000)⟩,
   ⟨5,10,true,(830409/1000000)⟩,
   ⟨72,10,true,(16669/20000)⟩,
   ⟨73,10,true,(421283/500000)⟩,
   ⟨61,11,false,(523379/1000000)⟩,
   ⟨75,6,true,(189229/500000)⟩,
   ⟨76,9,true,(549741/1000000)⟩,
   ⟨8,7,true,(252757/1000000)⟩,
   ⟨9,7,false,(635463/1000000)⟩,
   ⟨11,6,false,(182259/250000)⟩,
   ⟨12,9,true,(570763/1000000)⟩,
   ⟨13,8,false,(359247/500000)⟩,
   ⟨15,7,false,(147969/250000)⟩,
   ⟨16,6,true,(385981/1000000)⟩,
   ⟨18,6,true,(431839/1000000)⟩,
   ⟨19,7,true,(287507/1000000)⟩,
   ⟨22,8,true,(431839/1000000)⟩,
   ⟨28,1,false,(211463/250000)⟩,
   ⟨28,2,true,(33523/62500)⟩,
   ⟨28,10,true,(4737/5000)⟩,
   ⟨28,11,false,(69611/250000)⟩,
   ⟨30,3,true,(99219/125000)⟩,
   ⟨37,3,false,(871217/1000000)⟩,
   ⟨45,0,false,(54907/62500)⟩,
   ⟨45,13,true,(916983/1000000)⟩,
   ⟨49,5,true,(27487/250000)⟩,
   ⟨51,4,true,(5293/50000)⟩,
   ⟨36,6,true,(447621/1000000)⟩,
   ⟨33,8,true,(45019/100000)⟩,
   ⟨38,7,false,(572001/1000000)⟩,
   ⟨43,9,true,(349543/500000)⟩,
   ⟨34,6,false,(86949/125000)⟩,
   ⟨39,8,false,(88353/125000)⟩,
   ⟨31,4,false,(59981/125000)⟩,
   ⟨53,1,true,(99219/125000)⟩,
   ⟨53,3,false,(211463/250000)⟩,
   ⟨54,0,true,(99219/125000)⟩,
   ⟨57,2,false,(343617/500000)⟩,
   ⟨10,8,false,(705269/1000000)⟩,
   ⟨13,8,false,(689233/1000000)⟩,
   ⟨15,7,false,(113107/200000)⟩,
   ⟨19,7,true,(11737/40000)⟩,
   ⟨21,6,true,(1149/2500)⟩,
   ⟨48,11,true,(27487/250000)⟩,
   ⟨50,12,true,(5293/50000)⟩,
   ⟨28,1,false,(419451/500000)⟩,
   ⟨28,2,true,(560861/1000000)⟩,
   ⟨28,10,true,(962073/1000000)⟩,
   ⟨28,11,false,(236321/1000000)⟩,
   ⟨30,3,true,(31853/40000)⟩,
   ⟨30,12,false,(37963/250000)⟩,
   ⟨45,0,false,(874323/1000000)⟩,
   ⟨45,13,true,(116189/125000)⟩,
   ⟨49,5,true,(110859/1000000)⟩,
   ⟨51,4,true,(1662/15625)⟩,
   ⟨36,6,true,(118819/250000)⟩,
   ⟨33,8,true,(56941/125000)⟩,
   ⟨38,7,false,(69181/125000)⟩,
   ⟨43,9,true,(145247/200000)⟩,
   ⟨34,6,false,(680179/1000000)⟩,
   ⟨39,8,false,(682017/1000000)⟩,
   ⟨31,4,false,(461849/1000000)⟩,
   ⟨53,1,true,(31853/40000)⟩,
   ⟨53,3,false,(419451/500000)⟩,
   ⟨54,0,true,(31853/40000)⟩,
   ⟨57,2,false,(681863/1000000)⟩,
   ⟨13,8,false,(681917/1000000)⟩,
   ⟨19,7,true,(295791/1000000)⟩,
   ⟨48,11,true,(110859/1000000)⟩,
   ⟨50,12,true,(1662/15625)⟩,
   ⟨28,1,false,(837129/1000000)⟩,
   ⟨28,2,true,(141867/250000)⟩,
   ⟨28,10,true,(96583/100000)⟩,
   ⟨28,11,false,(112627/500000)⟩,
   ⟨30,3,true,(39879/50000)⟩,
   ⟨30,12,false,(72451/500000)⟩,
   ⟨45,0,false,(218261/250000)⟩,
   ⟨45,13,true,(933009/1000000)⟩,
   ⟨49,5,true,(111093/1000000)⟩,
   ⟨51,4,true,(106523/1000000)⟩,
   ⟨36,6,true,(486729/1000000)⟩,
   ⟨33,8,true,(22873/50000)⟩,
   ⟨38,7,false,(68559/125000)⟩,
   ⟨43,9,true,(733263/1000000)⟩,
   ⟨34,6,false,(135219/200000)⟩,
   ⟨39,8,false,(168769/250000)⟩,
   ⟨31,4,false,(45697/100000)⟩,
   ⟨53,1,true,(39879/50000)⟩,
   ⟨53,3,false,(837129/1000000)⟩,
   ⟨54,0,true,(39879/50000)⟩,
   ⟨57,2,false,(339863/500000)⟩,
   ⟨19,7,true,(74113/250000)⟩,
   ⟨48,11,true,(111093/1000000)⟩,
   ⟨50,12,true,(106523/1000000)⟩,
   ⟨28,1,false,(16729/20000)⟩,
   ⟨28,2,true,(570533/1000000)⟩,
   ⟨28,10,true,(483741/500000)⟩,
   ⟨28,11,false,(110143/500000)⟩,
   ⟨30,3,true,(797943/1000000)⟩,
   ⟨30,12,false,(143129/1000000)⟩,
   ⟨45,0,false,(872709/1000000)⟩,
   ⟨45,13,true,(934431/1000000)⟩,
   ⟨49,5,true,(6949/62500)⟩,
   ⟨51,4,true,(26641/250000)⟩,
   ⟨36,6,true,(122871/250000)⟩,
   ⟨36,7,true,(59769/200000)⟩,
   ⟨33,8,true,(91643/200000)⟩,
   ⟨38,7,false,(546729/1000000)⟩,
   ⟨43,9,true,(368653/500000)⟩,
   ⟨34,6,false,(672731/1000000)⟩,
   ⟨39,8,false,(336139/500000)⟩,
   ⟨31,4,false,(91127/200000)⟩,
   ⟨53,1,true,(797943/1000000)⟩,
   ⟨53,3,false,(16729/20000)⟩,
   ⟨54,0,true,(797943/1000000)⟩,
   ⟨57,2,false,(679041/1000000)⟩,
   ⟨48,11,true,(6949/62500)⟩,
   ⟨50,12,true,(26641/250000)⟩,
   ⟨28,1,false,(836227/1000000)⟩,
   ⟨28,2,true,(11429/20000)⟩,
   ⟨28,10,true,(193597/200000)⟩,
   ⟨28,11,false,(8751/40000)⟩,
   ⟨30,3,true,(798061/1000000)⟩,
   ⟨30,12,false,(2849/20000)⟩,
   ⟨45,0,false,(872583/1000000)⟩,
   ⟨45,13,true,(934869/1000000)⟩,
   ⟨49,5,true,(111213/1000000)⟩,
   ⟨51,4,true,(5329/50000)⟩,
   ⟨36,6,true,(49309/100000)⟩,
   ⟨36,7,true,(151911/500000)⟩,
   ⟨33,8,true,(11461/25000)⟩,
   ⟨38,7,false,(68249/125000)⟩,
   ⟨43,9,true,(184669/250000)⟩,
   ⟨34,6,false,(67067/100000)⟩,
   ⟨39,8,false,(670147/1000000)⟩,
   ⟨31,4,false,(227569/500000)⟩,
   ⟨53,1,true,(798061/1000000)⟩,
   ⟨53,3,false,(836227/1000000)⟩,
   ⟨54,0,true,(798061/1000000)⟩,
   ⟨57,2,false,(678819/1000000)⟩,
   ⟨48,11,true,(111213/1000000)⟩,
   ⟨50,12,true,(5329/50000)⟩,
   ⟨28,1,false,(418077/500000)⟩,
   ⟨28,2,true,(142937/250000)⟩,
   ⟨28,10,true,(968147/1000000)⟩,
   ⟨28,11,false,(54571/250000)⟩,
   ⟨30,3,true,(798101/1000000)⟩,
   ⟨30,12,false,(142227/1000000)⟩,
   ⟨45,0,false,(436271/500000)⟩,
   ⟨45,13,true,(233753/250000)⟩,
   ⟨49,5,true,(111223/1000000)⟩,
   ⟨36,6,true,(24687/50000)⟩,
   ⟨36,7,true,(1227/4000)⟩,
   ⟨33,8,true,(114629/250000)⟩,
   ⟨38,7,false,(54567/100000)⟩,
   ⟨43,9,true,(369699/500000)⟩,
   ⟨34,6,false,(669309/1000000)⟩,
   ⟨39,8,false,(668997/1000000)⟩,
   ⟨31,4,false,(18199/40000)⟩,
   ⟨53,1,true,(798101/1000000)⟩,
   ⟨53,3,false,(418077/500000)⟩,
   ⟨54,0,true,(798101/1000000)⟩,
   ⟨57,2,false,(135749/200000)⟩,
   ⟨48,11,true,(111223/1000000)⟩,
   ⟨28,1,false,(83613/100000)⟩,
   ⟨28,2,true,(571849/1000000)⟩,
   ⟨28,10,true,(484101/500000)⟩,
   ⟨28,11,false,(218119/1000000)⟩,
   ⟨30,12,false,(71077/500000)⟩,
   ⟨45,0,false,(872529/1000000)⟩,
   ⟨45,13,true,(935059/1000000)⟩,
   ⟨36,6,true,(49401/100000)⟩,
   ⟨36,7,true,(61727/200000)⟩,
   ⟨33,8,true,(57317/125000)⟩,
   ⟨38,7,false,(545503/1000000)⟩,
   ⟨43,9,true,(739739/1000000)⟩,
   ⟨34,6,false,(668519/1000000)⟩,
   ⟨39,8,false,(26733/40000)⟩,
   ⟨31,4,false,(227461/500000)⟩,
   ⟨53,3,false,(83613/100000)⟩,
   ⟨57,2,false,(135747/200000)⟩]

theorem midRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : midRootppppmpmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmpmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmpmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmpmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : boxRootppppmpmm.Holds x := by
  have hb := midRootppppmpmm_sound S hp
  have hf := factorsRootppppmpmm_sound S hp
  have b0 : Box.Holds [((24501/31250),(10997/12500)),((24501/31250),(879439/1000000)),((76543/200000),(709063/1000000)),((24501/31250),(10993/12500)),((10571/100000),(498217/1000000)),((105749/1000000),(599997/1000000)),((5809/20000),(366637/500000)),((37733/200000),(63941/100000)),((84943/200000),(366637/500000)),((132807/250000),(86261/100000)),((16669/20000),1),((105749/1000000),(551133/1000000)),((10571/100000),(1159/6250)),((110707/125000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmpmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((24501/31250),(54907/62500)),((99219/125000),(211463/250000)),((33523/62500),(709063/1000000)),((99219/125000),(871217/1000000)),((5293/50000),(59981/125000)),((27487/250000),(599997/1000000)),((447621/1000000),(86949/125000)),((287507/1000000),(572001/1000000)),((45019/100000),(88353/125000)),((349543/500000),(86261/100000)),((4737/5000),1),((105749/1000000),(69611/250000)),((10571/100000),(1159/6250)),((916983/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppppmpmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((31853/40000),(874323/1000000)),((31853/40000),(419451/500000)),((560861/1000000),(681863/1000000)),((31853/40000),(419451/500000)),((1662/15625),(461849/1000000)),((110859/1000000),(599997/1000000)),((118819/250000),(680179/1000000)),((11737/40000),(69181/125000)),((56941/125000),(681917/1000000)),((145247/200000),(86261/100000)),((962073/1000000),1),((27487/250000),(236321/1000000)),((5293/50000),(37963/250000)),((116189/125000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppppmpmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((39879/50000),(218261/250000)),((39879/50000),(16729/20000)),((570533/1000000),(339863/500000)),((797943/1000000),(837129/1000000)),((106523/1000000),(45697/100000)),((111093/1000000),(599997/1000000)),((486729/1000000),(135219/200000)),((74113/250000),(68559/125000)),((22873/50000),(168769/250000)),((733263/1000000),(86261/100000)),((483741/500000),1),((111093/1000000),(110143/500000)),((106523/1000000),(72451/500000)),((933009/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppppmpmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((797943/1000000),(872583/1000000)),((797943/1000000),(836227/1000000)),((11429/20000),(679041/1000000)),((798061/1000000),(16729/20000)),((5329/50000),(91127/200000)),((111213/1000000),(599997/1000000)),((49309/100000),(672731/1000000)),((151911/500000),(546729/1000000)),((11461/25000),(336139/500000)),((368653/500000),(86261/100000)),((193597/200000),1),((6949/62500),(8751/40000)),((26641/250000),(2849/20000)),((934869/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppppmpmm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((798101/1000000),(436271/500000)),((798101/1000000),(418077/500000)),((142937/250000),(135749/200000)),((798101/1000000),(418077/500000)),((5329/50000),(18199/40000)),((111223/1000000),(599997/1000000)),((24687/50000),(669309/1000000)),((1227/4000),(54567/100000)),((114629/250000),(668997/1000000)),((369699/500000),(86261/100000)),((968147/1000000),1),((111213/1000000),(54571/250000)),((5329/50000),(142227/1000000)),((233753/250000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootppppmpmm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((798101/1000000),(872529/1000000)),((798101/1000000),(83613/100000)),((571849/1000000),(135747/200000)),((798101/1000000),(83613/100000)),((5329/50000),(227461/500000)),((111223/1000000),(599997/1000000)),((49401/100000),(668519/1000000)),((61727/200000),(545503/1000000)),((57317/125000),(26733/40000)),((739739/1000000),(86261/100000)),((484101/500000),1),((111223/1000000),(218119/1000000)),((5329/50000),(71077/500000)),((935059/1000000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootppppmpmm.drop 192).take 18) (by decide +kernel)
  exact b6

def combinationRootppppmpmm : Combination := ⟨[.coordinate 6 true,.coordinate 13 false,.coordinate 1 false,.coordinate 3 false,.physical 54,.coordinate 7 false,.coordinate 12 false,.coordinate 0 true,.coordinate 1 true,.coordinate 10 false,.coordinate 4 true,.physical 53,.coordinate 7 true,.coordinate 8 true,.coordinate 9 true,.coordinate 12 true,.coordinate 8 false,.coordinate 2 false,.coordinate 11 false,.coordinate 2 true,.coordinate 6 false,.coordinate 9 false,.coordinate 11 true,.coordinate 3 true,.coordinate 4 false,.coordinate 5 true,.coordinate 13 true,.coordinate 10 true,.coordinate 5 false,.coordinate 0 false,.physical 48,.physical 50,.physical 28,.physical 37,.physical 46,.physical 41,.physical 35,.physical 44,.physical 52,.physical 36,.physical 33,.physical 38,.physical 34,.physical 25,.physical 39,.physical 47,.physical 68,.physical 57,.physical 58,.physical 60,.physical 74,.physical 26,.physical 27,.physical 6,.physical 7,.physical 14,.physical 17,.physical 20,.physical 23,.physical 55],
   [(144,[0,1]),
    (12,[1,2]),
    (9,[3,4]),
    (23,[1,5]),
    (62,[4,5]),
    (46,[1,6]),
    (15,[4,4]),
    (109,[7,8,9]),
    (104,[1,7,10]),
    (37,[7,10,11]),
    (95,[4,7,10]),
    (5,[0,1,7]),
    (127,[0,4,7]),
    (26,[7,11,12]),
    (34,[4,7,13]),
    (92,[7,9,14]),
    (88,[7,9,15]),
    (3,[2,7,16]),
    (16,[2,4,7]),
    (1,[3,7,17]),
    (31,[3,7,16]),
    (20,[3,4,7]),
    (109,[7,9,16]),
    (56,[7,11,18]),
    (13,[1,6,7]),
    (43,[8,9,19]),
    (95,[0,8,11]),
    (95,[0,4,8]),
    (144,[8,12,20]),
    (171,[8,12,21]),
    (217,[8,9,14]),
    (315,[3,8,22]),
    (85,[8,15,20]),
    (143,[8,15,16]),
    (122,[8,15,21]),
    (58,[2,8,17]),
    (34,[2,8,21]),
    (438,[3,8,17]),
    (189,[8,17,21]),
    (29,[3,4,8]),
    (133,[8,20,20]),
    (51,[4,5,8]),
    (470,[9,19,23]),
    (18,[0,1,19]),
    (13,[0,4,19]),
    (93,[9,12,19]),
    (368,[9,14,19]),
    (133,[19,20,24]),
    (658,[9,19,20]),
    (160,[12,16,23]),
    (423,[12,21,23]),
    (48,[3,22,23]),
    (125,[15,21,23]),
    (272,[17,21,23]),
    (5,[3,4,23]),
    (136,[5,9,23]),
    (70,[0,1,10]),
    (12,[0,4,10]),
    (1000,[2,10,15]),
    (11,[10,15,17]),
    (12,[2,3,10]),
    (12,[2,10,20]),
    (18,[1,10,17]),
    (54,[1,3,10]),
    (328,[1,5,10]),
    (16,[5,10,11]),
    (304,[4,5,10]),
    (942,[1,6,10]),
    (1000,[4,6,10]),
    (3,[0,1,25]),
    (14,[0,4,25]),
    (4,[11,12,25]),
    (17,[3,15,25]),
    (5,[11,25,26]),
    (10,[2,17,25]),
    (23,[1,2,25]),
    (16,[2,4,25]),
    (9,[3,17,25]),
    (5,[3,11,25]),
    (4,[0,0,1]),
    (133,[0,0,4]),
    (60,[0,1,12]),
    (118,[0,1,27]),
    (106,[0,20,22]),
    (454,[0,2,3]),
    (8,[0,17,17]),
    (190,[0,1,3]),
    (35,[0,4,5]),
    (85,[0,4,6]),
    (216,[0,1,4]),
    (681,[12,12,16]),
    (60,[9,12,12]),
    (5,[2,12,22]),
    (196,[3,12,22]),
    (325,[12,15,28]),
    (241,[9,12,15]),
    (16,[11,12,26]),
    (2,[2,12,17]),
    (164,[2,9,12]),
    (136,[1,2,12]),
    (91,[3,12,17]),
    (35,[12,17,20]),
    (228,[3,4,12]),
    (681,[12,20,21]),
    (106,[9,12,20]),
    (393,[13,20,22]),
    (14,[1,13,22]),
    (67,[1,2,13]),
    (12,[11,13,17]),
    (12,[4,13,17]),
    (11,[1,3,13]),
    (143,[4,6,13]),
    (29,[1,1,13]),
    (70,[1,4,13]),
    (195,[2,14,22]),
    (166,[3,14,22]),
    (94,[11,14,26]),
    (23,[2,4,14]),
    (418,[9,14,20]),
    (96,[11,26,27]),
    (30,[1,2,27]),
    (31,[1,17,27]),
    (296,[11,17,27]),
    (14,[1,21,27]),
    (41,[11,21,27]),
    (296,[2,15,22]),
    (223,[3,15,22]),
    (45,[1,2,22]),
    (942,[15,15,28]),
    (43,[11,15,26]),
    (26,[2,15,17]),
    (256,[2,3,15]),
    (14,[1,2,15]),
    (274,[3,15,17]),
    (11,[15,17,20]),
    (17,[4,15,17]),
    (70,[15,20,28]),
    (4,[5,15,20]),
    (171,[5,15,21]),
    (215,[2,11,26]),
    (28,[3,11,26]),
    (62,[11,24,26]),
    (13,[1,11,26]),
    (385,[16,20,29]),
    (29,[2,2,3]),
    (118,[2,17,24]),
    (12,[2,16,17]),
    (5,[2,3,3]),
    (186,[1,2,3]),
    (215,[2,20,28]),
    (24,[2,11,28]),
    (160,[2,20,21]),
    (90,[2,6,11]),
    (16,[1,1,2]),
    (14,[1,2,4]),
    (8,[17,17,24]),
    (141,[3,17,24]),
    (481,[3,17,20]),
    (28,[1,3,17]),
    (35,[17,20,28]),
    (133,[17,20,20]),
    (81,[11,17,20]),
    (256,[6,9,17]),
    (12,[3,4,24]),
    (226,[3,20,21]),
    (359,[3,4,20]),
    (31,[3,5,11]),
    (11,[1,3,21]),
    (50,[3,4,6]),
    (142,[1,3,4]),
    (106,[4,6,28]),
    (25,[16,18,20]),
    (98,[18,20,21]),
    (57,[1,6,20]),
    (171,[1,5,16]),
    (258,[4,5,16]),
    (223,[5,6,11]),
    (224,[4,5,6]),
    (29,[1,6,21]),
    (44,[4,6,21]),
    (34,[4,11,21]),
    (32,[4,11,18]),
    (93,[4,6,6]),
    (116,[4,6,11]),
    (206,[4,4,6]),
    (110,[2,30]),
    (36,[3,30]),
    (51,[5,30]),
    (97,[6,30]),
    (248,[12,31]),
    (267,[15,31]),
    (27,[32]),
    (109,[8,32]),
    (105,[23,32]),
    (191,[14,32]),
    (26,[15,32]),
    (4,[29,32]),
    (80,[20,32]),
    (31,[1,32]),
    (33,[33]),
    (4,[7,33]),
    (338,[8,33]),
    (48,[23,33]),
    (93,[12,33]),
    (177,[14,33]),
    (231,[15,33]),
    (578,[20,33]),
    (92,[34]),
    (119,[7,34]),
    (56,[0,34]),
    (5,[17,34]),
    (339,[5,34]),
    (942,[6,34]),
    (9,[4,34]),
    (37,[12,35]),
    (7,[26,35]),
    (16,[29,35]),
    (1,[2,35]),
    (47,[3,35]),
    (156,[6,35]),
    (60,[12,36]),
    (359,[15,36]),
    (106,[20,36]),
    (418,[16,36]),
    (70,[37]),
    (34,[7,37]),
    (258,[12,37]),
    (109,[27,37]),
    (12,[17,37]),
    (385,[20,37]),
    (92,[18,37]),
    (143,[6,37]),
    (26,[11,38]),
    (183,[39]),
    (21,[25,39]),
    (4,[0,39]),
    (60,[12,39]),
    (171,[14,39]),
    (118,[27,39]),
    (57,[15,39]),
    (73,[2,39]),
    (206,[3,39]),
    (11,[24,39]),
    (15,[1,40]),
    (57,[4,40]),
    (59,[41]),
    (133,[0,41]),
    (18,[26,41]),
    (104,[2,41]),
    (8,[17,41]),
    (43,[3,41]),
    (35,[5,41]),
    (11,[6,41]),
    (14,[4,41]),
    (305,[42]),
    (2,[19,42]),
    (396,[27,42]),
    (5,[22,42]),
    (29,[15,42]),
    (92,[26,42]),
    (20,[11,43]),
    (167,[44]),
    (681,[12,44]),
    (22,[27,44]),
    (2,[17,44]),
    (103,[18,44]),
    (29,[6,44]),
    (78,[1,45]),
    (63,[11,46]),
    (32,[47]),
    (5,[25,47]),
    (4,[0,47]),
    (105,[14,47]),
    (88,[27,47]),
    (43,[15,47]),
    (3,[26,47]),
    (73,[2,47]),
    (28,[3,47]),
    (98,[24,47]),
    (3,[4,47]),
    (16,[1,48]),
    (14,[1,49]),
    (92,[4,49]),
    (16,[11,50]),
    (1,[7,51]),
    (114,[26,51]),
    (45,[52]),
    (13,[7,52]),
    (96,[27,52]),
    (31,[26,52]),
    (23,[11,53]),
    (9,[11,54]),
    (189,[4,55]),
    (133,[11,56]),
    (45,[12,57]),
    (118,[2,57]),
    (34,[17,57]),
    (54,[3,57]),
    (172,[20,57]),
    (77,[11,58]),
    (50,[11,59])]⟩

theorem terminalRootppppmpmm_checked : combinationRootppppmpmm.check polynomialsRootppppmpmm boxRootppppmpmm = true := by decide +kernel

theorem caseRootppppmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmpmm) : False :=
  Combination.false_of_check (boxRootppppmpmm_sound S hp) (factorsRootppppmpmm_sound S hp) terminalRootppppmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
