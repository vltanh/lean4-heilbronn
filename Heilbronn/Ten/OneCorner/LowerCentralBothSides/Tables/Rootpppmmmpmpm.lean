module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmmpmp

/-! Exact signed and affine deductions for rootpppmmmpmpm. -/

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

def pathRootpppmmmpmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) false,Bracket.fact (0,5,7) true,Bracket.fact (1,6,7) false,Bracket.fact (4,5,7) true,Bracket.fact (0,3,5) false]

def inputRootpppmmmpmpm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((27661/62500),(874923/1000000)),((46647/125000),(212451/250000)),((174173/1000000),(578843/1000000)),((106291/1000000),(235147/500000)),((486531/1000000),(171459/200000)),((256613/1000000),(173097/250000)),((56493/200000),(318509/500000)),((320199/1000000),(11036/15625)),((356243/500000),1),((106291/1000000),(121523/250000)),((106291/1000000),(144963/500000)),((417837/500000),1)]

theorem inputRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : inputRootpppmmmpmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmmpmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))) (boxRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmmpmpm : List SignStep := [
   .box (0,5,9) true (-4600694679/500000000000),
   .box (0,6,9) true (-102920011803/500000000000),
   .box (0,7,8) false (40756024471/500000000000),
   .box (0,7,9) true (-15636381453/500000000000),
   .box (1,3,5) false (-8344410439/1000000000000),
   .box (1,4,5) false (-20756909573/200000000000),
   .box (2,3,5) true (78504158313/1000000000000),
   .box (3,5,9) false (-35196037081/250000000000),
   .box (4,5,8) true (4071906043/1000000000000),
   .extreme 3 4 true ⟨(0,5,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[5],6,Bracket.fact (2,7,6) false⟩ true (2413912557/3906250000) .box,
   .capacity ⟨(2,3,5),[6],7,Bracket.fact (3,5,7) false⟩ true (83990656861/125000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨3,0,2,5,6⟩ (Bracket.fact (3,0,6) true),
   .plucker ⟨3,0,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,2,5,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,1,3,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,7,8⟩ (Bracket.fact (5,7,8) false),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨7,1,2,3,6⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,1,2,3,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(0,2,3),[5,6],7,Bracket.fact (3,0,7) false⟩ true (765490255929/1000000000000) .box]

def tableRootpppmmmpmpm : List SFact := conclusions (initial ++ pathRootpppmmmpmpm) traceRootpppmmmpmpm

theorem signsRootpppmmmpmpm_checked :
    replaySigns inputRootpppmmmpmpm (initial ++ pathRootpppmmmpmpm) traceRootpppmmmpmpm = some tableRootpppmmmpmpm := by decide +kernel

theorem signsRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : AllHold (SFact.Holds V) tableRootpppmmmpmpm :=
  S.stage_signs hp (inputRootpppmmmpmpm_sound S hp) signsRootpppmmmpmpm_checked

def seedsRootpppmmmpmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.ancestor ⟨17,true,(187409/1000000)⟩ 0,(187409/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,3) true [5,6],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 1,(374863/1000000)),
   (.cost (0,3,5) false [],(93/1000)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,3,7) true [],(93/1000)),
   (.floor (0,3,9) true,(291005537151/500000000000)),
   (.cost (0,4,5) false [],(93/1000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(94710246871/250000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(299851/1000000)⟩ 2,(299851/1000000)),
   (.ancestor ⟨127,true,(113851/1000000)⟩ 3,(113851/1000000)),
   (.floor (1,3,4) true,(125077/1000000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 4,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨156,true,(39387/125000)⟩ 5,(39387/125000)),
   (.ancestor ⟨157,true,(16137/125000)⟩ 6,(16137/125000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.ancestor ⟨179,true,(97503/1000000)⟩ 7,(97503/1000000)),
   (.ancestor ⟨235,true,(317873/1000000)⟩ 8,(317873/1000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.ancestor ⟨269,true,(56843/200000)⟩ 9,(56843/200000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.ancestor ⟨345,true,(39567/125000)⟩ 10,(39567/125000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,7) false [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [6],(279/1000)),
   (.ancestor ⟨379,true,(108617/500000)⟩ 11,(108617/500000)),
   (.cost (4,5,6) true [7],(279/1000)),
   (.cost (4,5,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(765490255929/1000000000000)),
   (.cap (0,1,3) false .box,(874923/1000000)),
   (.cap (0,1,6) false .box,(150013422657/200000000000)),
   (.cap (0,2,3) true .box,(765490255929/1000000000000)),
   (.cap (0,2,4) true .box,(874923/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(874923/1000000)),
   (.cap (0,3,8) false .box,(96079/125000)),
   (.cap (0,3,9) true .box,(59559884649/62500000000)),
   (.cap (0,8,9) true .box,(988702223319/1000000000000)),
   (.cap (1,2,3) true .box,(874923/1000000)),
   (.cap (2,3,4) true .box,(155289753129/250000000000)),
   (.cap (2,3,9) true .box,(854662837371/1000000000000)),
   (.cap (2,4,9) true .box,(373820352397/500000000000)),
   (.cap (3,4,5) true .box,(83890912311/125000000000)),
   (.cap (3,5,9) false .box,(790225299767/1000000000000))]

def ancestorsRootpppmmmpmpm : Array Endpoint := #[
   ⟨17,true,(187409/1000000)⟩,
   ⟨29,true,(374863/1000000)⟩,
   ⟨126,true,(299851/1000000)⟩,
   ⟨127,true,(113851/1000000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨156,true,(39387/125000)⟩,
   ⟨157,true,(16137/125000)⟩,
   ⟨179,true,(97503/1000000)⟩,
   ⟨235,true,(317873/1000000)⟩,
   ⟨269,true,(56843/200000)⟩,
   ⟨345,true,(39567/125000)⟩,
   ⟨379,true,(108617/500000)⟩]

theorem seedsRootpppmmmpmpm_checked :
    (seedsRootpppmmmpmpm.all (fun (b,v) => b.check inputRootpppmmmpmpm tableRootpppmmmpmpm ancestorsRootpppmmmpmpm v)) = true := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue0 :
    recordAt recordsRootpppmmmpmp 195 = (⟨17,true,(187409/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue1 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue2 :
    recordAt recordsRootpppmmmpmp 78 = (⟨126,true,(299851/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue3 :
    recordAt recordsRootpppmmmpmp 74 = (⟨127,true,(113851/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue4 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue5 :
    recordAt recordsRootpppmmmpmp 225 = (⟨156,true,(39387/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue6 :
    recordAt recordsRootpppmmmpmp 222 = (⟨157,true,(16137/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue7 :
    recordAt recordsRootpppmmmpmp 170 = (⟨179,true,(97503/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue8 :
    recordAt recordsRootpppmmmpmp 226 = (⟨235,true,(317873/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue9 :
    recordAt recordsRootpppmmmpmp 79 = (⟨269,true,(56843/200000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue10 :
    recordAt recordsRootpppmmmpmp 227 = (⟨345,true,(39567/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootpppmmmpmpmValue11 :
    recordAt recordsRootpppmmmpmp 239 = (⟨379,true,(108617/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : RecordsHold A ancestorsRootpppmmmpmpm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨17,true,(187409/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue0 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 195)
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 141)
  · change (⟨126,true,(299851/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue2 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 78)
  · change (⟨127,true,(113851/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue3 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 74)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 137)
  · change (⟨156,true,(39387/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue5 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 225)
  · change (⟨157,true,(16137/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue6 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 222)
  · change (⟨179,true,(97503/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue7 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 170)
  · change (⟨235,true,(317873/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue8 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 226)
  · change (⟨269,true,(56843/200000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue9 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 79)
  · change (⟨345,true,(39567/125000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue10 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 227)
  · change (⟨379,true,(108617/500000)⟩ : Endpoint).Holds A
    exact ancestorRootpppmmmpmpmValue11 ▸ (S.area_record (recordsRootpppmmmpmp_sound S (scope_sound (earlier := pathRootpppmmmpmp) (later := pathRootpppmmmpmpm) (by decide +kernel) hp)) 239)

def stepsRootpppmmmpmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [53,6,9],⟨235,false,(579491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [53,28,10],⟨26,false,(579491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,5⟩)) [6,1,9,0,53],⟨15,true,(98067/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [28,8,33,5,62],⟨26,true,(271577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,5,6⟩)) [28,9,38,5,66],⟨36,true,(63151/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,6,9⟩)) [30,70,28,12,53],⟨369,true,(37043/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [30,4,21,8,58],⟨129,true,(115011/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [18,11,25,5,19,70,51],⟨267,true,(30519/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,1,26,5,72,11,58],⟨127,true,(133779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,3,70,74,67],⟨137,true,(170611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 9 0 4 5 7)) [13,43,45,12,14,37,65],⟨47,true,(52503/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [30,25,21,73,72,40,60],⟨679,true,(20553/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [28,53,70],⟨26,false,(546189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,9))) [62,5,12],⟨29,true,(105337/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [73,74,25],⟨126,true,(69771/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,73,40],⟨237,true,(77019/250000)⟩⟩,
   ⟨.support (.quad (2,3,4,9) [6,7] true (.standard 1)) [30,61],⟨249,true,(186631/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [5],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,1,3,false⟩) [50,17,6,68,51,60],⟨135,false,(192157/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,1,true⟩) [53,27,9,6,83,1],⟨15,true,(74243/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,2,false⟩) [53,27,9,6,50,15],⟨125,false,(61897/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,1,9,true⟩) [53,27,9,6,4,72,21],⟨159,true,(49489/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,2,true⟩) [53,28,70,69,83,60],⟨126,false,(134989/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,3,true⟩) [53,28,70,69,1,15],⟨136,true,(89339/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [53,28,70,69,2,16,20],⟨146,true,(87849/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,5,true⟩) [53,28,70,69,85,86,84],⟨156,false,(612089/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,9,false⟩) [53,28,70,69,79,62],⟨269,false,(4469/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,89,80,83,5],⟨26,true,(87621/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,89,80,60],⟨136,false,(108267/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [60,28,89,80,17,27],⟨256,true,(136629/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,81,75,74,83,5],⟨27,true,(87621/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,73,25,74,50,78],⟨27,false,(36207/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,73,25,74,21,30,71],⟨379,true,(117569/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [91,47,25,24,20,35,36],⟨347,true,(131837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,95,28,96,11,14],⟨67,true,(67161/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [66,38,95,28,86,84],⟨156,false,(60139/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,98,34,81,83,1,4],⟨17,true,(61141/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [92,77,34,73,17,23,87],⟨157,true,(1641/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(3,4,5),7,1,9,true⟩) [64,45,39,99,21,22,87],⟨179,true,(97943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 7)) [75,11,102],⟨13,true,(142329/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,102,100],⟨16,true,(533027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [99,11,76],⟨34,true,(329843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [103,25,47],⟨156,true,(1983/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [99,39,45],⟨345,true,(317837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [15,4,21,83,51],⟨129,true,(84557/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [30,83,110,5,60],⟨29,true,(85579/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,3,9⟩)) [60,56,30,83,5],⟨129,false,(102253/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [34,83,110,96,56],⟨127,true,(141513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,108,38,80,94],⟨256,true,(2861/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [82,4,22,111,112],⟨49,true,(39621/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [30,115,37,111,58],⟨249,true,(42217/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [80,11,25,5,113,70,51],⟨267,true,(65639/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,105,104,5,110,11,58],⟨127,true,(143391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [13,25,45,106,14,90,101],⟨47,true,(6199/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,102,70,118,78],⟨137,true,(101689/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,118,70,102,28,97],⟨136,true,(767/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [83,45,16,14,2,31,54],⟨157,true,(134989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [30,25,21,117,110,40,60],⟨679,true,(5489/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [15,49,21,32,110,41,62],⟨168,true,(106999/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,98,5,104,105,34,60],⟨79,true,(324719/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [15,53,83],⟨13,true,(622509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [16,54,83],⟨14,true,(197917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,107],⟨234,true,(3723/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,8,9))) [55,111,59],⟨289,false,(724071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [98,11,125],⟨39,true,(652857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [117,118,25],⟨126,true,(367669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [122,25,47],⟨156,true,(320989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,114,38],⟨235,true,(6581/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,117,40],⟨237,true,(158639/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,133,9,6,54,128],⟨245,false,(644241/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [53,28,70,93,127,16,20],⟨146,true,(43949/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,2,9,false⟩) [53,28,70,93,111,62],⟨269,false,(263319/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [53,28,70,93,130,30],⟨369,true,(96911/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [97,31,14,6,4,110,104],⟨159,true,(26503/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,121,131,83,5],⟨26,true,(11419/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,121,131,60],⟨136,false,(207127/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [60,28,121,131,17,133],⟨256,true,(74081/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,134,120,118,83,5],⟨27,true,(11419/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,117,25,118,50,78],⟨27,false,(35963/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,117,25,118,21,30,138],⟨379,true,(238581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [101,47,25,122,20,109,36],⟨347,true,(132729/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,142,28,143,11,14],⟨67,true,(136717/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [66,38,142,28,110,21,139],⟨169,true,(119767/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,142,28,135,64],⟨456,false,(559107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,145,34,134,83,126,4],⟨17,true,(79597/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,6,9),7,1,5,false⟩) [137,123,34,117,17,132,139],⟨157,true,(17063/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,9,true⟩) [149,47,46,45,22,139,148],⟨179,true,(3113/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,150,147],⟨16,true,(109621/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [146,11,119],⟨34,true,(349709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,5,6) 7)) [151,25,47],⟨156,true,(40313/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [146,39,45],⟨345,true,(318729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,127,154,83,51],⟨24,true,(434383/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [157,9,6,154,53],⟨45,true,(95259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [16,4,22,83,112],⟨14,true,(243939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,7,9⟩)) [34,83,110,143,56],⟨127,true,(72199/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,155,38,131,141],⟨256,true,(154943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [116,4,22,111,112],⟨49,true,(40733/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [30,162,37,111,58],⟨249,true,(107567/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [131,11,25,5,160,70,51],⟨267,true,(26739/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,126,152,5,110,11,58],⟨127,true,(149801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [158,25,45,153,14,136,101],⟨47,true,(31669/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,150,70,165,78],⟨137,true,(10351/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,165,70,150,28,144],⟨136,true,(196507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [83,45,16,14,159,31,54],⟨157,true,(139967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [83,41,5,124,126,32,60],⟨68,true,(224811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,145,5,152,126,34,60],⟨79,true,(334431/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,154],⟨234,true,(84393/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,8))) [41,70,170],⟨38,true,(444113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [145,11,171],⟨39,true,(166503/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [164,165,25],⟨126,true,(23531/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [169,25,47],⟨156,true,(325967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,161,38],⟨235,true,(340943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,164,40],⟨237,true,(63939/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,177,9,6,54,172],⟨245,false,(641827/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,1,4,true⟩) [53,28,70,140,159,16,20],⟨146,true,(181387/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [53,28,70,140,174,30],⟨369,true,(9771/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [144,31,14,6,50,165],⟨125,false,(98767/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [144,31,14,6,4,110,152],⟨159,true,(106371/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,168,175,83,5],⟨26,true,(37241/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,168,175,60],⟨136,false,(405427/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,2,5,true⟩) [60,28,168,175,17,177],⟨256,true,(156599/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,178,167,165,83,5],⟨27,true,(37241/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,164,25,165,50,78],⟨27,false,(143201/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,164,25,165,21,30,181],⟨379,true,(119949/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [101,47,25,169,20,156,36],⟨347,true,(132867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,186,28,187,11,14],⟨67,true,(137841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [66,38,186,28,182,84],⟨156,false,(300587/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [66,38,186,28,110,21,183],⟨169,true,(120177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,186,28,179,64],⟨456,false,(558719/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,189,34,178,83,126,4],⟨17,true,(63863/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,9,true⟩) [194,47,46,45,22,183,193],⟨179,true,(99749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,195,191],⟨16,true,(137539/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [190,11,166],⟨34,true,(352543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [190,39,45],⟨345,true,(318867/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,159,198,83,51],⟨24,true,(473137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [200,9,6,198,53],⟨45,true,(12539/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,176,38,175,185],⟨256,true,(10071/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [163,4,22,111,112],⟨49,true,(102293/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [30,203,37,111,58],⟨249,true,(43161/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [175,11,25,5,165,70,51],⟨267,true,(135413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,126,196,5,110,11,58],⟨127,true,(74949/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [201,25,45,197,14,180,192],⟨47,true,(25737/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,195,70,206,78],⟨137,true,(259/1250)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,206,70,195,28,188],⟨136,true,(197573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,189,5,196,126,34,60],⟨79,true,(335581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,198],⟨234,true,(8581/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [189,11,210],⟨39,true,(668479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [205,206,25],⟨126,true,(378311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,202,38],⟨235,true,(5424/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,205,40],⟨237,true,(321413/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,214,9,6,54,211],⟨245,false,(641483/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [53,28,70,184,212,30],⟨369,true,(4893/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [188,31,14,6,50,206],⟨125,false,(98517/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [188,31,14,6,4,110,196],⟨159,true,(106453/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,209,213,83,5],⟨26,true,(373849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,209,213,60],⟨136,false,(100903/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,215,208,206,83,5],⟨27,true,(373849/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,5,true⟩) [60,215,208,206,17,214],⟨257,true,(46819/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,205,25,206,50,78],⟨27,false,(114553/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,205,25,206,21,30,217],⟨379,true,(47999/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [192,47,25,169,20,199,36],⟨347,true,(132903/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,202,28,222,11,14],⟨67,true,(17259/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [66,38,202,28,218,84],⟨156,false,(300487/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [66,38,202,28,110,21,219],⟨169,true,(30083/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,202,28,216,64],⟨456,false,(69833/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,225,34,215,83,126,4],⟨17,true,(319383/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,9,true⟩) [230,47,46,45,22,219,229],⟨179,true,(99789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,231,227],⟨16,true,(110091/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [226,11,207],⟨34,true,(88647/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [226,39,45],⟨345,true,(318903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,159,234,83,51],⟨24,true,(474759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [236,9,6,234,53],⟨45,true,(50379/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,176,38,213,221],⟨256,true,(162279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [204,4,22,111,112],⟨49,true,(102369/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [30,239,37,111,58],⟨249,true,(53979/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [213,11,25,5,206,70,51],⟨267,true,(6781/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,126,232,5,110,11,58],⟨127,true,(149927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [237,25,45,233,14,180,228],⟨47,true,(128843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,231,70,242,78],⟨137,true,(103609/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,242,70,231,28,224],⟨136,true,(49401/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [83,45,16,14,159,223,54],⟨157,true,(28029/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,225,5,232,126,34,60],⟨79,true,(33569/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,234],⟨234,true,(34733/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [225,11,247],⟨39,true,(133737/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [241,242,25],⟨126,true,(378547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [246,25,47],⟨156,true,(65229/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,238,38],⟨235,true,(348279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,241,40],⟨237,true,(16081/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,252,9,6,54,248],⟨245,false,(128247/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [53,28,70,220,249,30],⟨369,true,(39149/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [224,223,14,6,50,242],⟨125,false,(492561/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [224,223,14,6,4,110,232],⟨159,true,(5323/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,245,250,83,5],⟨26,true,(374037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,245,250,60],⟨136,false,(25211/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,253,244,242,83,5],⟨27,true,(374037/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,5,true⟩) [60,253,244,242,17,252],⟨257,true,(93867/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,241,25,242,50,78],⟨27,false,(572753/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,241,25,242,21,30,255],⟨379,true,(120003/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [228,47,25,246,20,235,36],⟨347,true,(66461/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,238,28,260,11,14],⟨67,true,(69051/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [66,38,238,28,256,84],⟨156,false,(60097/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [66,38,238,28,110,21,257],⟨169,true,(120363/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,238,28,254,64],⟨456,false,(17457/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,263,34,253,83,126,4],⟨17,true,(31939/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,9,true⟩) [268,47,46,45,22,257,267],⟨179,true,(24949/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,269,265],⟨16,true,(137623/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [264,11,243],⟨34,true,(70953/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [264,39,45],⟨345,true,(159461/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,159,272,83,51],⟨24,true,(474899/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [274,9,6,272,53],⟨45,true,(25199/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,251,38,250,259],⟨256,true,(162469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [240,4,22,111,112],⟨49,true,(51191/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,2,3,4⟩)) [30,277,37,111,58],⟨249,true,(107967/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [250,11,25,5,242,70,51],⟨267,true,(135649/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,126,270,5,110,11,58],⟨127,true,(37483/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [275,25,45,271,14,180,266],⟨47,true,(16107/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 3 6)) [5,25,28,269,70,280,78],⟨137,true,(207221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,280,70,269,28,262],⟨136,true,(19761/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [83,45,16,14,159,261,54],⟨157,true,(8763/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [30,25,21,279,110,40,60],⟨679,true,(110381/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,263,5,270,126,34,60],⟨79,true,(41963/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,272],⟨234,true,(86921/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [263,11,286],⟨39,true,(66871/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [279,280,25],⟨126,true,(378581/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [284,25,47],⟨156,true,(5097/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,276,38],⟨235,true,(348469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,279,40],⟨237,true,(321649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,291,9,6,54,287],⟨245,false,(641213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),6,3,9,false⟩) [53,28,70,258,288,30],⟨369,true,(48937/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,2,false⟩) [262,261,14,6,50,280],⟨125,false,(98511/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [262,261,14,6,4,110,270],⟨159,true,(53231/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,283,289,60],⟨136,false,(201671/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,292,282,280,83,5],⟨27,true,(23379/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,0,2,true⟩) [88,279,25,280,50,78],⟨27,false,(572751/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,6),7,3,9,false⟩) [88,279,25,280,21,30,294],⟨379,true,(30001/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,5,6),7,3,4,false⟩) [266,47,25,284,20,273,36],⟨347,true,(5317/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,276,28,298,11,14],⟨67,true,(69053/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,5,true⟩) [66,38,276,28,295,84],⟨156,false,(600969/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [66,38,276,28,110,21,296],⟨169,true,(7523/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,276,28,293,64],⟨456,false,(558621/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,0,1,true⟩) [62,300,34,292,83,126,4],⟨17,true,(9981/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,5,6),7,1,9,true⟩) [305,47,46,45,22,296,304],⟨179,true,(99797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,306,302],⟨16,true,(275249/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [301,11,281],⟨34,true,(354781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (3,4,5) 7)) [301,39,45],⟨345,true,(12757/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,3,4⟩)) [5,159,309,83,51],⟨24,true,(14841/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [6,306,83,14,299],⟨15,true,(41137/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,4,5⟩)) [311,9,6,309,53],⟨45,true,(63/625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,290,38,289,297],⟨256,true,(32501/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [278,4,22,111,112],⟨49,true,(6399/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [289,11,25,5,280,70,51],⟨267,true,(135653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 7 9)) [34,126,307,5,110,11,58],⟨127,true,(149933/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 4 5 7)) [313,25,45,308,14,180,303],⟨47,true,(64429/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 6 0 1 2 7)) [83,40,317,70,306,28,299],⟨136,true,(197611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 3)) [83,300,5,307,126,34,60],⟨79,true,(335707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,4))) [5,54,309],⟨234,true,(86929/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [301,11,318],⟨34,true,(354783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,7,9))) [300,11,320],⟨39,true,(133743/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [316,317,25],⟨126,true,(189293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [41,319,124],⟨138,true,(39761/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,314,38],⟨235,true,(69701/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,316,40],⟨237,true,(321653/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [53,326,9,6,54,321],⟨245,false,(641211/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,327,282,317,83,5],⟨27,true,(374067/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,5,true⟩) [60,327,282,317,17,326],⟨257,true,(11739/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,0,7,true⟩) [66,38,314,28,329,11,14],⟨67,true,(138107/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,4,5,true⟩) [66,38,314,28,328,64],⟨456,false,(27931/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [25,306,331],⟨16,true,(550499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 6 7)) [324,11,25,5,317,70,51],⟨267,true,(67827/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 2 4)) [83,45,16,14,159,330,54],⟨157,true,(140221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [334,317,25],⟨126,true,(378587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,5,6,7))) [335,25,47],⟨156,true,(326221/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [28,334,40],⟨237,true,(160827/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [34,334,285],⟨269,true,(67807/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,0,2,false⟩) [60,28,319,336,83,5],⟨26,true,(93517/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,1,3,false⟩) [60,28,319,336,60],⟨136,false,(50417/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,false⟩) [60,338,282,317,83,5],⟨27,true,(93517/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,5⟩)) [28,337,38,336,341],⟨256,true,(10157/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [28,343,38],⟨235,true,(10891/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,0,2,true⟩) [53,344,9,6,53],⟨25,false,(323979/1000000)⟩⟩]

def recordsRootpppmmmpmpm : Array Endpoint := recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 280

private theorem areaRootpppmmmpmpmSlice0 :
    runArea tableRootpppmmmpmpm (seedRecords seedsRootpppmmmpmpm) ((stepsRootpppmmmpmpm.drop 0).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 20) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice1 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 20) ((stepsRootpppmmmpmpm.drop 20).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 40) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice2 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 40) ((stepsRootpppmmmpmpm.drop 40).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 60) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice3 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 60) ((stepsRootpppmmmpmpm.drop 60).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 80) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice4 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 80) ((stepsRootpppmmmpmpm.drop 80).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 100) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice5 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 100) ((stepsRootpppmmmpmpm.drop 100).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 120) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice6 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 120) ((stepsRootpppmmmpmpm.drop 120).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 140) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice7 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 140) ((stepsRootpppmmmpmpm.drop 140).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 160) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice8 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 160) ((stepsRootpppmmmpmpm.drop 160).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 180) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice9 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 180) ((stepsRootpppmmmpmpm.drop 180).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 200) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice10 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 200) ((stepsRootpppmmmpmpm.drop 200).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 220) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice11 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 220) ((stepsRootpppmmmpmpm.drop 220).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 240) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice12 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 240) ((stepsRootpppmmmpmpm.drop 240).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 260) := by decide +kernel

private theorem areaRootpppmmmpmpmSlice13 :
    runArea tableRootpppmmmpmpm (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 260) ((stepsRootpppmmmpmpm.drop 260).take 20) =
      some (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 280) := by decide +kernel

theorem recordsRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : RecordsHold A recordsRootpppmmmpmpm := by
  have hsigns := signsRootpppmmmpmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmmpmpm_sound S hp) (ancestorsRootpppmmmpmpm_sound S hp) seedsRootpppmmmpmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 20) :=
    S.run_area hsigns hbase areaRootpppmmmpmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 40) :=
    S.run_area hsigns h0 areaRootpppmmmpmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 60) :=
    S.run_area hsigns h1 areaRootpppmmmpmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 80) :=
    S.run_area hsigns h2 areaRootpppmmmpmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 100) :=
    S.run_area hsigns h3 areaRootpppmmmpmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 120) :=
    S.run_area hsigns h4 areaRootpppmmmpmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 140) :=
    S.run_area hsigns h5 areaRootpppmmmpmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 160) :=
    S.run_area hsigns h6 areaRootpppmmmpmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 180) :=
    S.run_area hsigns h7 areaRootpppmmmpmpmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 200) :=
    S.run_area hsigns h8 areaRootpppmmmpmpmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 220) :=
    S.run_area hsigns h9 areaRootpppmmmpmpmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 240) :=
    S.run_area hsigns h10 areaRootpppmmmpmpmSlice11
  have h12 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 260) :=
    S.run_area hsigns h11 areaRootpppmmmpmpmSlice12
  have h13 : RecordsHold A (recordsThrough seedsRootpppmmmpmpm stepsRootpppmmmpmpm 280) :=
    S.run_area hsigns h12 areaRootpppmmmpmpmSlice13
  exact h13

def factorsRootpppmmmpmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,3,1),7,1,3,true⟩,51,282,306,11,126,0,0⟩,[((333851/500000),[0]),((-874923/1000000),[0,8]),((874923/1000000),[2,8]),((-874923/1000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,3,1),7,4,9,false⟩,51,282,306,11,315,37,22⟩,[((-34313583/100000000),[]),((93/1000),[0,3]),((-93/1000),[0,12]),((9981/31250),[2,3]),((-9981/31250),[2,12]),((-874923/1000000),[3,9]),((25531/100000),[3,13]),((874923/1000000),[8]),((-874923/1000000),[8,13]),((874923/1000000),[9,12]),((-25531/100000),[12]),((9981/31250),[13])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,0,1,false⟩,52,25,306,331,0,52,0⟩,[((5987579145416552339649/40000000000000000000000),[]),((9981/31250),[0,6]),((-150013422657/200000000000),[0,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,3,true⟩,52,25,306,331,126,319,0⟩,[((67535022657/200000000000),[0]),((9981/31250),[0,6]),((-150013422657/200000000000),[0,8]),((-9981/31250),[2,6]),((150013422657/200000000000),[2,8]),((9981/31250),[7]),((-150013422657/200000000000),[9])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,1,6,true⟩,52,25,306,331,333,0,0⟩,[((131413422657/200000000000),[0,6]),((-150013422657/200000000000),[0,8]),((-150013422657/200000000000),[6,9]),((150013422657/200000000000),[7,8])]⟩,
   ⟨.barycentric ⟨⟨(0,6,1),7,3,8,true⟩,52,25,306,331,173,41,325⟩,[((-3711966907101/200000000000000),[]),((-138107/1000000),[0]),((138107/1000000),[0,10]),((9981/31250),[2,6]),((-150013422657/200000000000),[2,8]),((39913622657/200000000000),[2,10]),((-9981/31250),[6,11]),((-9981/31250),[7]),((9981/31250),[7,10]),((150013422657/200000000000),[8,11]),((150013422657/200000000000),[9]),((-150013422657/200000000000),[9,10]),((-39913622657/200000000000),[11])]⟩,
   ⟨.barycentric ⟨⟨(0,2,3),6,1,3,true⟩,53,28,70,340,126,15,0⟩,[((546188255929/1000000000000),[0]),((63151/500000),[0,1]),((-765490255929/1000000000000),[0,6]),((-63151/500000),[1,2]),((765490255929/1000000000000),[2,6]),((-765490255929/1000000000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(0,3,9),7,0,3,false⟩,58,300,320,11,0,0,323⟩,[((-59559884649/62500000000),[2,8]),((93/1000),[2,12]),((59559884649/62500000000),[9]),((-93/1000),[13])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,0,2,false⟩,60,28,319,336,83,0,5⟩,[((-93/1000),[0,1]),((-378587/1000000),[1,2]),((874923/1000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),6,2,3,false⟩,60,28,319,336,15,0,0⟩,[((-93/1000),[0]),((93/1000),[0,1]),((781923/1000000),[1,2]),((-874923/1000000),[1,7]),((-874923/1000000),[2,6]),((874923/1000000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,3),7,0,2,false⟩,60,338,282,317,83,0,5⟩,[((-160827/500000),[0,1]),((-149933/1000000),[1,2]),((874923/1000000),[1,9])]⟩,
   ⟨.barycentric ⟨⟨(1,2,6),7,1,3,true⟩,88,334,25,317,0,15,319⟩,[((297023/1000000),[0]),((93/1000),[0,1]),((149933/1000000),[0,6]),((-134989/250000),[0,8]),((-93/1000),[1,2]),((-149933/1000000),[2,6]),((134989/250000),[2,8]),((149933/1000000),[7]),((-134989/250000),[9])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,0,1,true⟩,62,300,34,338,83,126,4⟩,[((-18600077875503/1000000000000000),[]),((-93/1000),[0]),((-30001/125000),[0,1]),((854662837371/1000000000000),[0,8]),((-160827/500000),[0,12])]⟩,
   ⟨.barycentric ⟨⟨(2,3,9),7,2,9,true⟩,62,300,34,338,0,30,0⟩,[((-93/1000),[1,2]),((854662837371/1000000000000),[1,9]),((-761662837371/1000000000000),[1,13]),((93/1000),[2,12]),((854662837371/1000000000000),[8,13]),((-854662837371/1000000000000),[9,12]),((-93/1000),[13])]⟩,
   ⟨.endpoint (0,2,5) true 345,[((323979/1000000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 78,[((546189/1000000),[]),((-1),[1,7])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,3,7) true 338,[((-160827/500000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 29,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 30,[((-347/500),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,3,6) true 28,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) true 34,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 334,[((-67827/500000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 339,[((-67807/200000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,5) true 310,[((27243/40000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,5]),((-1),[4]),((-1),[5])]⟩,
   ⟨.endpoint (3,7,8) true 42,[((-279/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) true 38,[((-93/1000),[]),((-1),[2,4]),(1,[2,6]),(1,[4,7]),(1,[5]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 40,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,5,7) true 45,[((-93/1000),[]),(1,[3,5]),((-1),[3,9]),((-1),[4]),(1,[4,9]),((-1),[5,8]),(1,[8])]⟩,
   ⟨.endpoint (4,5,6) true 44,[((-279/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (1,3,7) false 282,[((-207221/1000000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,9) true 21,[((-60101/500000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 25,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,3) true 5,[((-347/500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,7) true 342,[((-93517/250000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 6,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 340,[((-93517/250000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,4) true 322,[((645217/1000000),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,3,7) true 11,[((-93/1000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,8) false 173,[((-444113/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (0,3,6) false 70,[((-63151/500000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,2) false 83,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,7) false 306,[((-9981/31250),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 312,[((-41137/250000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 333,[((-550499/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,9) true 320,[((-335707/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) true 14,[((-93/1000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (6,7,8) true 48,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (2,8,3,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[2,8]),(1,[2,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,8,6,9) [7] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (3,4,5,6) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,5]),((-1),[4]),(1,[4,7]),((-1),[5,6]),((-1),[7])]⟩,
   ⟨.relation (.quad (3,4,5,8) [6,7] false) true,[((32/125),[]),((-1),[2,3]),(1,[2,10]),(1,[3,5]),((-1),[4]),(1,[4,11]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (3,0,2,8) [5,6] true (.standard 1),(0,3,8),(0,2,3),(2,3,8),false,true,false,(53103/62500),57,5⟩,[((-33339413/62500000),[]),((-10127/125000),[1,2]),((53103/62500),[1,11]),((347/500),[2,10]),((-347/500),[11])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,3,4) [6,7] true (.standard 1),(2,4,9),(2,3,9),(3,4,9),true,true,true,(53103/62500),63,30⟩,[((82696337718241/250000000000000),[]),((-2432/15625),[1]),((373820352397/500000000000),[1,2]),((-295996352397/500000000000),[1,13]),((-53103/62500),[2,3]),((51003647603/500000000000),[2,12]),((347/500),[3,13]),((-347/500),[12]),((-51003647603/500000000000),[13])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,8,6) [7] true (.standard 0),(2,6,9),(2,8,9),(6,8,9),true,true,false,(2697/5000),339,129⟩,[((-49097082297/200000000000),[]),((184671/1000000),[1,7]),((67807/200000),[1,11]),((-261853/500000),[1,13]),((-2697/5000),[6,11]),((724071/1000000),[6,13]),((2697/5000),[7,10]),((-724071/1000000),[7,12]),((-40073/200000),[10,13]),((40073/200000),[11,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (4,5,6,3) [7] true (.standard 0),(3,4,5),(4,5,6),(3,4,6),true,true,true,(2697/5000),310,332⟩,[((760924233/2000000000),[]),((-27931/50000),[2,3]),((961/50000),[2,4]),((2697/5000),[2,6]),((67629/200000),[3,5]),((8819/40000),[3,7]),((-67629/200000),[4]),((12757/40000),[4,7]),((-961/50000),[5]),((-12757/40000),[5,6]),((-8819/40000),[6]),((-2697/5000),[7])]⟩]

def polynomialsRootpppmmmpmpm : List Polynomial := factorsRootpppmmmpmpm.map PhysicalFactor.polynomial

theorem factorsRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : ∀ p ∈ polynomialsRootpppmmmpmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpppmmmpmpm_sound S hp) (signsRootpppmmmpmpm_sound S hp) (recordsRootpppmmmpmpm_sound S hp)
  decide +kernel

def midRootpppmmmpmpm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((27661/62500),(874923/1000000)),((46647/125000),(212451/250000)),((174173/1000000),(578843/1000000)),((106291/1000000),(235147/500000)),((486531/1000000),(171459/200000)),((256613/1000000),(173097/250000)),((56493/200000),(318509/500000)),((320199/1000000),(11036/15625)),((356243/500000),1),((106291/1000000),(121523/250000)),((106291/1000000),(144963/500000)),((417837/500000),1)]

def boxRootpppmmmpmpm : Box := [((210059/250000),(425321/500000)),((40759/50000),(170269/200000)),((210059/250000),(170269/200000)),((345673/500000),(726631/1000000)),((272913/1000000),(40233/125000)),((54619/500000),(80053/500000)),((204073/250000),(837997/1000000)),((53651/100000),(549163/1000000)),((533381/1000000),(277883/500000)),((13493/25000),(273887/500000)),((988249/1000000),1),((54619/500000),(253427/1000000)),((54619/500000),(74897/500000)),((991147/1000000),1)]

def cutsRootpppmmmpmpm : List Cut := [
   ⟨34,1,true,(198303/250000)⟩,
   ⟨34,2,true,(198303/250000)⟩,
   ⟨44,0,true,(198303/250000)⟩,
   ⟨41,11,false,(43081/100000)⟩,
   ⟨39,3,false,(50839/62500)⟩,
   ⟨18,10,true,(231157/250000)⟩,
   ⟨18,11,false,(106297/250000)⟩,
   ⟨19,12,false,(4727/20000)⟩,
   ⟨31,13,true,(456707/500000)⟩,
   ⟨32,0,false,(217121/250000)⟩,
   ⟨32,3,true,(278013/500000)⟩,
   ⟨32,13,true,(233641/250000)⟩,
   ⟨14,5,false,(10211/25000)⟩,
   ⟨24,3,false,(392161/500000)⟩,
   ⟨47,4,true,(37893/200000)⟩,
   ⟨38,7,true,(427543/1000000)⟩,
   ⟨15,7,false,(688579/1000000)⟩,
   ⟨48,6,true,(633861/1000000)⟩,
   ⟨35,9,true,(427543/1000000)⟩,
   ⟨45,8,true,(183879/500000)⟩,
   ⟨17,8,false,(304129/500000)⟩,
   ⟨23,6,true,(649867/1000000)⟩,
   ⟨21,8,true,(373577/1000000)⟩,
   ⟨26,7,false,(339027/500000)⟩,
   ⟨33,9,false,(338511/500000)⟩,
   ⟨28,4,false,(59389/125000)⟩,
   ⟨42,4,true,(227781/1000000)⟩,
   ⟨42,5,false,(322687/1000000)⟩,
   ⟨49,8,true,(7623/20000)⟩,
   ⟨43,7,false,(311883/500000)⟩,
   ⟨29,6,true,(657953/1000000)⟩,
   ⟨30,9,false,(33259/50000)⟩,
   ⟨53,2,false,(217121/250000)⟩,
   ⟨52,1,false,(217121/250000)⟩,
   ⟨58,2,true,(825417/1000000)⟩,
   ⟨58,10,true,(955439/1000000)⟩,
   ⟨59,12,false,(22881/100000)⟩,
   ⟨55,7,true,(438317/1000000)⟩,
   ⟨60,6,true,(662451/1000000)⟩,
   ⟨16,0,true,(825417/1000000)⟩,
   ⟨0,9,false,(662789/1000000)⟩,
   ⟨1,9,false,(165631/250000)⟩,
   ⟨2,8,false,(606831/1000000)⟩,
   ⟨3,9,false,(656597/1000000)⟩,
   ⟨4,9,false,(652001/1000000)⟩,
   ⟨5,8,false,(301733/500000)⟩,
   ⟨6,7,false,(77529/125000)⟩,
   ⟨8,7,true,(444903/1000000)⟩,
   ⟨10,9,true,(444903/1000000)⟩,
   ⟨11,9,false,(325123/500000)⟩,
   ⟨12,8,true,(396627/1000000)⟩,
   ⟨13,8,true,(100947/250000)⟩,
   ⟨36,11,true,(107083/1000000)⟩,
   ⟨34,1,true,(799093/1000000)⟩,
   ⟨41,11,false,(424371/1000000)⟩,
   ⟨39,3,false,(781687/1000000)⟩,
   ⟨46,12,true,(107083/1000000)⟩,
   ⟨18,11,false,(25349/62500)⟩,
   ⟨31,13,true,(945619/1000000)⟩,
   ⟨32,0,false,(431071/500000)⟩,
   ⟨32,3,true,(31989/50000)⟩,
   ⟨32,13,true,(484153/500000)⟩,
   ⟨37,5,true,(107083/1000000)⟩,
   ⟨24,3,false,(743701/1000000)⟩,
   ⟨24,5,false,(314317/1000000)⟩,
   ⟨20,6,false,(213831/250000)⟩,
   ⟨25,11,false,(40053/100000)⟩,
   ⟨17,8,false,(59659/100000)⟩,
   ⟨23,6,true,(705969/1000000)⟩,
   ⟨21,8,true,(430431/1000000)⟩,
   ⟨33,9,false,(315837/500000)⟩,
   ⟨28,4,false,(104723/250000)⟩,
   ⟨28,8,true,(707/1600)⟩,
   ⟨42,4,true,(230381/1000000)⟩,
   ⟨42,5,false,(270801/1000000)⟩,
   ⟨43,7,false,(308267/500000)⟩,
   ⟨40,9,true,(457731/1000000)⟩,
   ⟨53,2,false,(431071/500000)⟩,
   ⟨52,1,false,(431071/500000)⟩,
   ⟨58,2,true,(82993/100000)⟩,
   ⟨58,10,true,(483199/500000)⟩,
   ⟨59,12,false,(25973/125000)⟩,
   ⟨55,7,true,(89323/200000)⟩,
   ⟨61,7,false,(76697/125000)⟩,
   ⟨57,11,false,(193347/500000)⟩,
   ⟨16,0,true,(82993/100000)⟩,
   ⟨4,9,false,(626833/1000000)⟩,
   ⟨8,7,true,(89467/200000)⟩,
   ⟨36,11,true,(10787/100000)⟩,
   ⟨34,1,true,(804971/1000000)⟩,
   ⟨46,12,true,(10787/100000)⟩,
   ⟨18,11,false,(38529/100000)⟩,
   ⟨32,0,false,(170747/200000)⟩,
   ⟨32,3,true,(654703/1000000)⟩,
   ⟨32,12,false,(49217/250000)⟩,
   ⟨32,13,true,(15307/15625)⟩,
   ⟨37,5,true,(10787/100000)⟩,
   ⟨24,3,false,(147917/200000)⟩,
   ⟨20,6,false,(26637/31250)⟩,
   ⟨25,11,false,(181127/500000)⟩,
   ⟨17,8,false,(589287/1000000)⟩,
   ⟨23,6,true,(714439/1000000)⟩,
   ⟨21,8,true,(453859/1000000)⟩,
   ⟨33,9,false,(123351/200000)⟩,
   ⟨28,4,false,(98809/250000)⟩,
   ⟨28,8,true,(466693/1000000)⟩,
   ⟨42,4,true,(232989/1000000)⟩,
   ⟨42,5,false,(991/4000)⟩,
   ⟨43,7,false,(24343/40000)⟩,
   ⟨40,9,true,(240161/500000)⟩,
   ⟨53,2,false,(170747/200000)⟩,
   ⟨52,1,false,(170747/200000)⟩,
   ⟨58,2,true,(417763/500000)⟩,
   ⟨58,10,true,(980797/1000000)⟩,
   ⟨55,7,true,(113969/250000)⟩,
   ⟨56,7,false,(303421/500000)⟩,
   ⟨61,7,false,(296721/500000)⟩,
   ⟨16,0,true,(417763/500000)⟩,
   ⟨4,9,false,(75671/125000)⟩,
   ⟨9,6,false,(851327/1000000)⟩,
   ⟨36,11,true,(108933/1000000)⟩,
   ⟨34,1,true,(406449/500000)⟩,
   ⟨46,12,true,(108933/1000000)⟩,
   ⟨18,11,false,(8917/25000)⟩,
   ⟨32,0,false,(426267/500000)⟩,
   ⟨32,3,true,(674371/1000000)⟩,
   ⟨32,12,false,(174147/1000000)⟩,
   ⟨32,13,true,(985497/1000000)⟩,
   ⟨37,5,true,(108933/1000000)⟩,
   ⟨24,3,false,(183673/250000)⟩,
   ⟨24,5,false,(243529/1000000)⟩,
   ⟨20,6,false,(846473/1000000)⟩,
   ⟨25,11,false,(66117/200000)⟩,
   ⟨17,8,false,(36293/62500)⟩,
   ⟨23,6,true,(183253/250000)⟩,
   ⟨21,8,true,(474837/1000000)⟩,
   ⟨50,4,true,(23907/100000)⟩,
   ⟨33,9,false,(597327/1000000)⟩,
   ⟨28,4,false,(71809/200000)⟩,
   ⟨28,8,true,(124567/250000)⟩,
   ⟨42,5,false,(21353/100000)⟩,
   ⟨27,7,false,(294959/500000)⟩,
   ⟨40,9,true,(101863/200000)⟩,
   ⟨53,2,false,(426267/500000)⟩,
   ⟨52,1,false,(426267/500000)⟩,
   ⟨58,2,true,(418763/500000)⟩,
   ⟨58,10,true,(246037/250000)⟩,
   ⟨54,8,false,(580521/1000000)⟩,
   ⟨55,7,true,(94063/200000)⟩,
   ⟨56,6,true,(4601/6250)⟩,
   ⟨56,7,false,(144529/250000)⟩,
   ⟨61,7,false,(567123/1000000)⟩,
   ⟨16,0,true,(418763/500000)⟩,
   ⟨4,9,false,(23153/40000)⟩,
   ⟨9,6,false,(169219/200000)⟩,
   ⟨36,11,true,(54543/500000)⟩,
   ⟨34,1,true,(814043/1000000)⟩,
   ⟨46,12,true,(54543/500000)⟩,
   ⟨32,0,false,(170269/200000)⟩,
   ⟨32,3,true,(136297/200000)⟩,
   ⟨32,12,false,(162293/1000000)⟩,
   ⟨32,13,true,(988233/1000000)⟩,
   ⟨37,5,true,(54543/500000)⟩,
   ⟨24,3,false,(365951/500000)⟩,
   ⟨20,6,false,(168309/200000)⟩,
   ⟨25,11,false,(296461/1000000)⟩,
   ⟨17,8,false,(143841/250000)⟩,
   ⟨23,6,true,(752557/1000000)⟩,
   ⟨50,4,true,(127287/500000)⟩,
   ⟨33,9,false,(11451/20000)⟩,
   ⟨28,4,false,(40233/125000)⟩,
   ⟨28,8,true,(533381/1000000)⟩,
   ⟨42,5,false,(181401/1000000)⟩,
   ⟨22,6,true,(381751/500000)⟩,
   ⟨27,7,false,(558151/1000000)⟩,
   ⟨51,11,false,(11259/40000)⟩,
   ⟨40,8,false,(28629/50000)⟩,
   ⟨40,9,true,(13493/25000)⟩,
   ⟨53,2,false,(170269/200000)⟩,
   ⟨52,1,false,(170269/200000)⟩,
   ⟨58,2,true,(210059/250000)⟩,
   ⟨58,10,true,(988249/1000000)⟩,
   ⟨55,7,true,(238237/500000)⟩,
   ⟨56,7,false,(6963/12500)⟩,
   ⟨61,7,false,(549163/1000000)⟩,
   ⟨16,0,true,(210059/250000)⟩,
   ⟨4,6,true,(782161/1000000)⟩,
   ⟨4,7,true,(26311/50000)⟩,
   ⟨4,9,false,(277131/500000)⟩,
   ⟨7,8,false,(560709/1000000)⟩,
   ⟨36,11,true,(54619/500000)⟩,
   ⟨34,1,true,(40759/50000)⟩,
   ⟨46,12,true,(54619/500000)⟩,
   ⟨32,0,false,(425321/500000)⟩,
   ⟨32,3,true,(345673/500000)⟩,
   ⟨32,12,false,(74897/500000)⟩,
   ⟨32,13,true,(991147/1000000)⟩,
   ⟨37,5,true,(54619/500000)⟩,
   ⟨24,3,false,(726631/1000000)⟩,
   ⟨20,6,false,(837997/1000000)⟩,
   ⟨25,11,false,(253427/1000000)⟩,
   ⟨50,4,true,(272913/1000000)⟩,
   ⟨50,5,false,(80053/500000)⟩,
   ⟨33,6,true,(204073/250000)⟩,
   ⟨33,7,true,(53651/100000)⟩,
   ⟨33,8,false,(277883/500000)⟩,
   ⟨33,9,false,(273887/500000)⟩]

theorem midRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : midRootpppmmmpmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpppmmmpmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpppmmmpmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpppmmmpmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpppmmmpmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : boxRootpppmmmpmpm.Holds x := by
  have hb := midRootpppmmmpmpm_sound S hp
  have hf := factorsRootpppmmmpmpm_sound S hp
  have b0 : Box.Holds [((198303/250000),(217121/250000)),((198303/250000),(874923/1000000)),((198303/250000),(874923/1000000)),((278013/500000),(392161/500000)),((227781/1000000),(59389/125000)),((106291/1000000),(322687/1000000)),((657953/1000000),(171459/200000)),((427543/1000000),(311883/500000)),((7623/20000),(304129/500000)),((427543/1000000),(33259/50000)),((231157/250000),1),((106291/1000000),(106297/250000)),((106291/1000000),(4727/20000)),((233641/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpppmmmpmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((825417/1000000),(431071/500000)),((799093/1000000),(217121/250000)),((825417/1000000),(217121/250000)),((31989/50000),(743701/1000000)),((227781/1000000),(59389/125000)),((107083/1000000),(322687/1000000)),((662451/1000000),(171459/200000)),((444903/1000000),(77529/125000)),((100947/250000),(301733/500000)),((444903/1000000),(325123/500000)),((955439/1000000),1),((107083/1000000),(25349/62500)),((107083/1000000),(22881/100000)),((484153/500000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootpppmmmpmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((82993/100000),(170747/200000)),((804971/1000000),(431071/500000)),((82993/100000),(431071/500000)),((654703/1000000),(743701/1000000)),((230381/1000000),(104723/250000)),((107083/1000000),(270801/1000000)),((705969/1000000),(213831/250000)),((89467/200000),(76697/125000)),((707/1600),(59659/100000)),((457731/1000000),(626833/1000000)),((483199/500000),1),((10787/100000),(38529/100000)),((10787/100000),(49217/250000)),((15307/15625),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootpppmmmpmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((417763/500000),(426267/500000)),((406449/500000),(170747/200000)),((417763/500000),(170747/200000)),((674371/1000000),(147917/200000)),((232989/1000000),(98809/250000)),((10787/100000),(991/4000)),((714439/1000000),(851327/1000000)),((113969/250000),(296721/500000)),((466693/1000000),(589287/1000000)),((240161/500000),(75671/125000)),((980797/1000000),1),((108933/1000000),(8917/25000)),((108933/1000000),(174147/1000000)),((985497/1000000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootpppmmmpmpm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((418763/500000),(170269/200000)),((814043/1000000),(426267/500000)),((418763/500000),(426267/500000)),((136297/200000),(183673/250000)),((23907/100000),(71809/200000)),((108933/1000000),(21353/100000)),((4601/6250),(169219/200000)),((94063/200000),(567123/1000000)),((124567/250000),(580521/1000000)),((101863/200000),(23153/40000)),((246037/250000),1),((54543/500000),(66117/200000)),((54543/500000),(174147/1000000)),((985497/1000000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootpppmmmpmpm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((210059/250000),(170269/200000)),((40759/50000),(170269/200000)),((210059/250000),(170269/200000)),((136297/200000),(365951/500000)),((127287/500000),(40233/125000)),((54543/500000),(181401/1000000)),((782161/1000000),(168309/200000)),((26311/50000),(549163/1000000)),((533381/1000000),(560709/1000000)),((13493/25000),(277131/500000)),((988249/1000000),1),((54619/500000),(11259/40000)),((54543/500000),(162293/1000000)),((988233/1000000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootpppmmmpmpm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((210059/250000),(425321/500000)),((40759/50000),(170269/200000)),((210059/250000),(170269/200000)),((345673/500000),(726631/1000000)),((272913/1000000),(40233/125000)),((54619/500000),(80053/500000)),((204073/250000),(837997/1000000)),((53651/100000),(549163/1000000)),((533381/1000000),(277883/500000)),((13493/25000),(273887/500000)),((988249/1000000),1),((54619/500000),(253427/1000000)),((54619/500000),(74897/500000)),((991147/1000000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootpppmmmpmpm.drop 192).take 15) (by decide +kernel)
  exact b6

theorem terminalRootpppmmmpmpm_checked : emptyBox polynomialsRootpppmmmpmpm[28]! boxRootpppmmmpmpm = true := by decide +kernel

theorem caseRootpppmmmpmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmmpmpm) : False :=
  by
  apply emptyBox_sound terminalRootpppmmmpmpm_checked (boxRootpppmmmpmpm_sound S hp)
  apply factorsRootpppmmmpmpm_sound S hp
  exact List.getElem_mem (l := polynomialsRootpppmmmpmpm) (n := 28) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
