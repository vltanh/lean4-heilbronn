module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmmmp

/-! Exact signed and affine deductions for rootppppmmmmpm. -/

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

def pathRootppppmmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) false,Bracket.fact (0,3,5) true,Bracket.fact (0,3,6) false]

def inputRootppppmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((410281/1000000),(10993/12500)),((109453/1000000),(520417/1000000)),((155707/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(283433/500000)),((252513/500000),(857179/1000000)),((369739/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590007/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : inputRootppppmmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpm) (by decide +kernel) hp))) (boxRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmmpm : List SignStep := [
   .box (0,5,9) true (82909501791/1000000000000),
   .box (0,6,9) true (-27456800111/250000000000),
   .box (0,7,9) true (-48345456371/250000000000),
   .box (1,4,5) false (11498918319/1000000000000),
   .box (2,3,5) true (-858052833/1000000000000),
   .box (2,5,7) false (91902241503/1000000000000),
   .box (3,5,9) false (-44955846297/1000000000000),
   .box (3,6,9) false (4324615609/200000000000),
   .box (4,5,8) true (-6238823317/1000000000000),
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (1,6,3) true⟩,
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 3 4 true ⟨(2,5,7),[],4,Bracket.fact (5,7,4) true⟩,
   .extreme 4 9 true ⟨(2,5,7),[],9,Bracket.fact (5,7,9) true⟩,
   .extreme 9 1 true ⟨(2,5,7),[],1,Bracket.fact (5,7,1) true⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,6),[],0,Bracket.fact (4,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,6),[],0,Bracket.fact (5,6,0) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 2 8 true ⟨(5,7,9),[],8,Bracket.fact (5,7,8) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,1,6),[5],7,Bracket.fact (1,6,7) true⟩ false (1673842373/2500000000) .box,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (588734586933/1000000000000) .box,
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box]

def tableRootppppmmmmpm : List SFact := conclusions (initial ++ pathRootppppmmmmpm) traceRootppppmmmmpm

theorem signsRootppppmmmmpm_checked :
    replaySigns inputRootppppmmmmpm (initial ++ pathRootppppmmmmpm) traceRootppppmmmmpm = some tableRootppppmmmmpm := by decide +kernel

theorem signsRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : AllHold (SFact.Holds V) tableRootppppmmmmpm :=
  S.stage_signs hp (inputRootppppmmmmpm_sound S hp) signsRootppppmmmmpm_checked

def seedsRootppppmmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.ancestor ⟨26,true,(607/6250)⟩ 0,(607/6250)),
   (.cost (0,3,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(5140817561/12500000000)),
   (.ancestor ⟨126,true,(93481/1000000)⟩ 1,(93481/1000000)),
   (.floor (1,3,4) true,(120240410281/1000000000000)),
   (.ancestor ⟨136,true,(156447/500000)⟩ 2,(156447/500000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 3,(60101/500000)),
   (.ancestor ⟨146,true,(18987/100000)⟩ 4,(18987/100000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 5,(121583/1000000)),
   (.ancestor ⟨234,true,(154599/500000)⟩ 6,(154599/500000)),
   (.ancestor ⟨236,true,(135271/1000000)⟩ 7,(135271/1000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) false [],(93/1000)),
   (.ancestor ⟨249,true,(190833/500000)⟩ 8,(190833/500000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.ancestor ⟨369,true,(77123/250000)⟩ 9,(77123/250000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨124,false,(345401/500000)⟩ 10,(345401/500000)),
   (.ancestor ⟨134,false,(153/500)⟩ 11,(153/500)),
   (.cap (2,3,4) true .box,(588734586933/1000000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000))]

def ancestorsRootppppmmmmpm : Array Endpoint := #[
   ⟨26,true,(607/6250)⟩,
   ⟨126,true,(93481/1000000)⟩,
   ⟨136,true,(156447/500000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨146,true,(18987/100000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨234,true,(154599/500000)⟩,
   ⟨236,true,(135271/1000000)⟩,
   ⟨249,true,(190833/500000)⟩,
   ⟨369,true,(77123/250000)⟩,
   ⟨124,false,(345401/500000)⟩,
   ⟨134,false,(153/500)⟩]

theorem seedsRootppppmmmmpm_checked :
    (seedsRootppppmmmmpm.all (fun (b,v) => b.check inputRootppppmmmmpm tableRootppppmmmmpm ancestorsRootppppmmmmpm v)) = true := by decide +kernel

private theorem ancestorRootppppmmmmpmValue0 :
    recordAt recordsRootppppmmmmp 5 = (⟨26,true,(607/6250)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue1 :
    recordAt recordsRootppppmmmmp 13 = (⟨126,true,(93481/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue2 :
    recordAt recordsRootppppmmmmp 109 = (⟨136,true,(156447/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue3 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue4 :
    recordAt recordsRootppppmmmmp 139 = (⟨146,true,(18987/100000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue5 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue6 :
    recordAt recordsRootppppmmmmp 26 = (⟨234,true,(154599/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue7 :
    recordAt recordsRootppppmmmmp 27 = (⟨236,true,(135271/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue8 :
    recordAt recordsRootppppmmmmp 138 = (⟨249,true,(190833/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue9 :
    recordAt recordsRootppppmmmmp 133 = (⟨369,true,(77123/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue10 :
    recordAt recordsRootppppmmmmp 51 = (⟨124,false,(345401/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmpmValue11 :
    recordAt recordsRootppppmmmmp 52 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : RecordsHold A ancestorsRootppppmmmmpm := by
  intro i hi
  have h : i < 12 := hi
  interval_cases i
  · change (⟨26,true,(607/6250)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue0 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 5)
  · change (⟨126,true,(93481/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue1 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 13)
  · change (⟨136,true,(156447/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue2 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 109)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue3 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 137)
  · change (⟨146,true,(18987/100000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue4 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 139)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 134)
  · change (⟨234,true,(154599/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue6 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 26)
  · change (⟨236,true,(135271/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue7 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 27)
  · change (⟨249,true,(190833/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue8 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 138)
  · change (⟨369,true,(77123/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue9 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 133)
  · change (⟨124,false,(345401/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue10 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 51)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmpmValue11 ▸ (S.area_record (recordsRootppppmmmmp_sound S (scope_sound (earlier := pathRootppppmmmmp) (later := pathRootppppmmmmpm) (by decide +kernel) hp)) 52)

def stepsRootppppmmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [17,2,3],⟨23,true,(325391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [10,20,28,7,11,19,38],⟨167,true,(129083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [28,21,31,19,29,20,38],⟨679,true,(1933/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [28,11,41],⟨136,true,(315083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [31,28,42],⟨369,true,(19357/62500)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [40],⟨12,true,(325391/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,17,43,8,14,21,27],⟨469,true,(6137/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [36,19,13,8,45,1],⟨26,true,(50217/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [17,47,3],⟨23,true,(65741/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,46],⟨249,true,(23899/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,45,34],⟨129,true,(117821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [17,50,24,6,39],⟨126,true,(93943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [43,20,28,7,11,19,38],⟨167,true,(129429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [28,49,31,19,44,20,38],⟨679,true,(62009/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,50,43,49,39],⟨146,true,(96031/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [28,11,52],⟨136,true,(315429/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [31,28,53],⟨369,true,(155009/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [48],⟨12,true,(65741/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,17,55,51,14,49,27],⟨469,true,(39351/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [36,19,54,51,35,9],⟨136,false,(62533/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [36,19,54,51,6,16],⟨236,true,(67739/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [59,28,52,11,6,60],⟨237,true,(123361/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [39,56,24,60,6,50],⟨126,true,(93971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [61,20,26],⟨234,true,(309361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,58],⟨249,true,(76551/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,57,34],⟨129,true,(59137/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [19,57,62,1,36],⟨26,true,(101177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [63,62,19,6,36],⟨236,true,(135513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [67,65,24,6,39],⟨126,true,(2939/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [67,11,28,6,59],⟨237,true,(61683/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [55,20,28,7,11,19,38],⟨167,true,(129483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [28,64,31,19,56,20,38],⟨679,true,(993/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,65,55,64,39],⟨146,true,(192501/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [67,66,3],⟨23,true,(32969/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [28,11,70],⟨136,true,(315483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [69,20,26],⟨234,true,(154683/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [31,28,71],⟨369,true,(2481/8000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [73],⟨12,true,(32969/100000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [75],⟨124,false,(345317/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,67,74,68,14,64,27],⟨469,true,(98453/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [78,19,72,68,35,9],⟨136,false,(156279/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [78,19,72,68,6,75],⟨236,true,(135581/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [80,28,70,11,6,81],⟨237,true,(61709/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [39,76,24,81,6,65],⟨126,true,(94057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [82,20,26],⟨234,true,(154709/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,79],⟨249,true,(191453/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,77,34],⟨129,true,(14801/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [19,77,83,1,78],⟨26,true,(50693/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [84,83,19,6,78],⟨236,true,(16949/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [88,86,24,6,39],⟨126,true,(294/3125)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [88,11,28,6,80],⟨237,true,(6171/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [74,20,28,7,11,19,38],⟨167,true,(32373/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [28,85,31,19,76,20,38],⟨679,true,(62083/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,86,74,85,39],⟨146,true,(12039/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [88,87,3],⟨23,true,(164989/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [28,11,91],⟨136,true,(78873/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [90,20,26],⟨234,true,(15471/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [31,28,92],⟨369,true,(155083/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [94],⟨12,true,(164989/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [96],⟨124,false,(34529/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,88,95,89,14,85,27],⟨469,true,(196963/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [99,19,93,89,35,9],⟨136,false,(12501/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [99,19,93,89,6,96],⟨236,true,(135613/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [101,28,91,11,6,102],⟨237,true,(30859/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [39,97,24,102,6,86],⟨126,true,(94083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [103,20,26],⟨234,true,(77359/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,100],⟨249,true,(382963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,98,34],⟨129,true,(7403/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [19,98,104,1,99],⟨26,true,(101449/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [105,104,19,6,99],⟨236,true,(135617/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [109,107,24,6,39],⟨126,true,(9409/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [109,11,28,6,101],⟨237,true,(123437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [95,20,28,7,11,19,38],⟨167,true,(129493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [28,106,31,19,97,20,38],⟨679,true,(124181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,107,95,106,39],⟨146,true,(96331/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [109,108,3],⟨23,true,(165033/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [28,11,112],⟨136,true,(315493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [111,20,26],⟨234,true,(309437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [31,28,113],⟨369,true,(310181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [115],⟨12,true,(165033/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [117],⟨124,false,(690563/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,109,116,110,14,106,27],⟨469,true,(24623/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [120,19,114,110,35,9],⟨136,false,(625029/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [120,19,114,110,6,117],⟨236,true,(16953/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [122,28,112,11,6,123],⟨237,true,(61721/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,1,9,true⟩) [38,26,20,124,107,12,14],⟨179,true,(25329/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [39,118,24,123,6,107],⟨126,true,(94091/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [124,20,26],⟨234,true,(154721/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,121],⟨249,true,(47873/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,119,34],⟨129,true,(5923/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [19,119,126,1,120],⟨26,true,(25367/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [127,126,19,6,120],⟨236,true,(217/1600)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [131,129,24,6,39],⟨126,true,(94093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [33,6,15,124,125,18,39],⟨178,true,(103857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,129,116,128,39],⟨146,true,(96337/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,6))) [131,130,3],⟨23,true,(330093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,132,112],⟨127,true,(158293/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [30,11,133],⟨138,true,(289857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [135],⟨12,true,(330093/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [127],⟨124,false,(345279/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,131,116,132,14,128,27],⟨469,true,(196991/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [139,19,134,132,138,1],⟨26,true,(101473/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [139,19,134,132,35,9],⟨136,false,(625023/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [139,19,134,132,6,127],⟨236,true,(135627/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [142,28,112,11,6,143],⟨237,true,(123443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [143,141,3],⟨23,true,(3301/10000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [144,20,26],⟨234,true,(309443/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,140],⟨249,true,(382991/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,138,34],⟨129,true,(118463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,148,116,147,39],⟨146,true,(96339/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [145],⟨12,true,(3301/10000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [146],⟨124,false,(690557/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,143,116,132,14,147,27],⟨469,true,(98497/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,4,9,false⟩) [35,144,11,136,14,147,27],⟨479,true,(24731/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [151,19,149,132,150,1],⟨26,true,(50737/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,1,9,true⟩) [38,26,20,144,148,12,14],⟨179,true,(101319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [143,154,3],⟨23,true,(330101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,152],⟨249,true,(191497/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,150,34],⟨129,true,(1851/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [143,158,24,6,39],⟨126,true,(47047/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,158,116,157,39],⟨146,true,(192679/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [156],⟨12,true,(330101/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [35,143,116,159,14,157,27],⟨469,true,(39399/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [151,19,160,159,161,1],⟨26,true,(4059/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [151,19,160,159,35,9],⟨136,false,(625021/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,4,true⟩) [151,19,160,159,37,38],⟨346,false,(235219/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [164,28,112,11,6,143],⟨237,true,(30861/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [166,20,26],⟨234,true,(77361/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [19,24,162],⟨249,true,(76599/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,9⟩)) [6,0,12,161,34],⟨129,true,(23693/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [9,24,25,169,116,168,39],⟨146,true,(4817/25000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [167],⟨124,false,(172639/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [171,19,170,159,6,167],⟨236,true,(33907/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [172,163,3],⟨23,true,(330103/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 1)) [173],⟨12,true,(330103/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,0,2,false⟩) [171,19,170,159,174,1],⟨26,true,(25369/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 6)) [172,175,3],⟨23,true,(41263/125000)⟩⟩]

def recordsRootppppmmmmpm : Array Endpoint := recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 137

theorem recordsRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : RecordsHold A recordsRootppppmmmmpm := by
  have hsigns := signsRootppppmmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmmpm_sound S hp) (ancestorsRootppppmmmmpm_sound S hp) seedsRootppppmmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmmmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmmmpm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmmmmpm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmmmpm stepsRootppppmmmmpm 137) :=
    S.run_area hsigns h4 (ss := (stepsRootppppmmmmpm.drop 120).take 17) (by decide +kernel)
  exact h5

def factorsRootppppmmmmpm : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(1,2,4),6,2,4,false⟩,171,19,170,159,7,0,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((149389/250000),[1]),((-172639/250000),[1,7]),((172639/250000),[3,7]),((-172639/250000),[6])]⟩,
   ⟨.barycentric ⟨⟨(3,4,6),7,0,2,false⟩,165,32,28,26,176,1,175⟩,[((-2428295311/125000000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((-93/1000),[1,7]),((235219/500000),[1,9])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (2,4,7) false 20,[((-93/1000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (2,4,9) true 168,[((-76599/200000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,4,6) true 19,[((-93/1000),[]),(1,[1]),((-1),[1,7]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (2,5,7) false 22,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) false 23,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) true 24,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 26,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,4,9) true 27,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 25,[((721/1000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) false 28,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 153,[((-24731/200000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) true 32,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,3,7) false 11,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 137,[((-289857/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 116,[((-315493/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 14,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 155,[((-101319/1000000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,3,6) false 3,[((-93/1000),[]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,1,9) false 0,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,5,7) false 4,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 5,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,3) [6] false) true,[((-449/1000),[]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (2,3,4,6) [7] false) true,[((551/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,3]),(1,[3,7]),((-1),[6])]⟩]

def polynomialsRootppppmmmmpm : List Polynomial := factorsRootppppmmmmpm.map PhysicalFactor.polynomial

theorem factorsRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : ∀ p ∈ polynomialsRootppppmmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmmmpm_sound S hp) (signsRootppppmmmmpm_sound S hp) (recordsRootppppmmmmpm_sound S hp)
  decide +kernel

def midRootppppmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((410281/1000000),(10993/12500)),((109453/1000000),(520417/1000000)),((155707/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(283433/500000)),((252513/500000),(857179/1000000)),((369739/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590007/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((411871/1000000),(10993/12500)),((13699/125000),(26019/50000)),((7851/50000),(599997/1000000)),((89127/250000),(380501/500000)),((110321/500000),(564267/1000000)),((506277/1000000),(857179/1000000)),((379543/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(589903/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmmmpm : List Cut := [
   ⟨4,3,true,(411871/1000000)⟩,
   ⟨16,11,false,(589903/1000000)⟩,
   ⟨3,8,true,(506277/1000000)⟩,
   ⟨20,6,true,(89127/250000)⟩,
   ⟨17,7,false,(564267/1000000)⟩,
   ⟨27,2,true,(461749/1000000)⟩,
   ⟨0,6,false,(380501/500000)⟩,
   ⟨1,9,true,(379543/1000000)⟩,
   ⟨22,5,true,(156959/1000000)⟩,
   ⟨23,4,true,(13699/125000)⟩,
   ⟨6,4,false,(26019/50000)⟩,
   ⟨22,5,true,(7851/50000)⟩]

theorem midRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : midRootppppmmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : boxRootppppmmmmpm.Holds x := by
  have hb := midRootppppmmmmpm_sound S hp
  have hf := factorsRootppppmmmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((461749/1000000),(879759/1000000)),((411871/1000000),(10993/12500)),((13699/125000),(26019/50000)),((7851/50000),(599997/1000000)),((89127/250000),(380501/500000)),((110321/500000),(564267/1000000)),((506277/1000000),(857179/1000000)),((379543/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(589903/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmmmpm.drop 0).take 12) (by decide +kernel)
  exact b0

def combinationRootppppmmmmpm : Combination := ⟨[.physical 26,.coordinate 0 true,.coordinate 12 true,.coordinate 1 true,.coordinate 6 true,.coordinate 3 false,.coordinate 7 false,.coordinate 2 true,.coordinate 0 false,.physical 25,.coordinate 3 true,.coordinate 13 false,.coordinate 7 true,.coordinate 1 false,.physical 24,.coordinate 2 false,.coordinate 12 false,.coordinate 13 true,.coordinate 6 false,.coordinate 9 false,.physical 21,.physical 10,.physical 18,.physical 11,.physical 9,.physical 13,.physical 19,.physical 8,.physical 15,.physical 3,.physical 12,.physical 20,.physical 5,.physical 7,.physical 14,.physical 28,.physical 2],
   [(3,[0,0]),
    (3,[0,1,2]),
    (43,[0,3,4]),
    (39,[0,2,3]),
    (26,[0,3,5]),
    (19,[0,3,6]),
    (2,[2,7,8]),
    (1,[7,9,9]),
    (10,[4,10,11]),
    (23,[0,4,10]),
    (46,[10,11,12]),
    (7,[10,11,13]),
    (13,[5,10,11]),
    (31,[6,9,10]),
    (32,[10,11,11]),
    (6,[0,10,14]),
    (2,[4,12,15]),
    (22,[2,4,8]),
    (2,[4,8,14]),
    (7,[0,4,15]),
    (23,[4,6,11]),
    (39,[0,4,16]),
    (7,[0,4,11]),
    (36,[2,8,12]),
    (9,[2,5,12]),
    (23,[2,6,12]),
    (10,[8,8,12]),
    (24,[11,12,13]),
    (1,[12,13,14]),
    (9,[12,14,15]),
    (20,[6,12,14]),
    (60,[2,8,8]),
    (24,[2,5,8]),
    (23,[2,8,11]),
    (50,[2,8,14]),
    (13,[2,11,15]),
    (7,[0,14,17]),
    (50,[14,14,17]),
    (1,[8,8,15]),
    (3,[8,14,15]),
    (55,[5,8,14]),
    (1,[8,14,14]),
    (35,[11,13,13]),
    (4,[11,13,15]),
    (8,[9,11,13]),
    (7,[9,11,18]),
    (40,[0,14,18]),
    (41,[6,11,14]),
    (8,[6,14,14]),
    (10,[6,9,9]),
    (4,[0,14,19]),
    (39,[0,14,16]),
    (15,[20]),
    (13,[3,20]),
    (75,[12,20]),
    (63,[8,20]),
    (50,[5,20]),
    (4,[18,20]),
    (4,[11,20]),
    (13,[11,21]),
    (5,[7,22]),
    (65,[4,22]),
    (26,[5,22]),
    (38,[6,22]),
    (7,[11,22]),
    (37,[14,22]),
    (44,[23]),
    (21,[3,23]),
    (6,[10,23]),
    (23,[12,23]),
    (25,[17,23]),
    (8,[8,23]),
    (15,[19,23]),
    (39,[16,23]),
    (15,[12,24]),
    (12,[11,25]),
    (12,[11,26]),
    (77,[27]),
    (7,[3,27]),
    (4,[7,27]),
    (55,[5,27]),
    (23,[6,27]),
    (2,[28]),
    (12,[17,28]),
    (3,[0,29]),
    (10,[30]),
    (12,[17,30]),
    (57,[10,31]),
    (11,[13,31]),
    (20,[6,31]),
    (48,[11,31]),
    (8,[0,31]),
    (8,[9,31]),
    (29,[32]),
    (71,[7,32]),
    (2,[10,32]),
    (88,[17,32]),
    (12,[13,32]),
    (100,[6,32]),
    (7,[16,32]),
    (1,[0,33]),
    (2,[34]),
    (1,[1,34]),
    (15,[7,34]),
    (12,[17,34]),
    (57,[12,35]),
    (15,[11,36]),
    (1,[14,36])]⟩

theorem terminalRootppppmmmmpm_checked : combinationRootppppmmmmpm.check polynomialsRootppppmmmmpm boxRootppppmmmmpm = true := by decide +kernel

theorem caseRootppppmmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmmmpm) : False :=
  Combination.false_of_check (boxRootppppmmmmpm_sound S hp) (factorsRootppppmmmmpm_sound S hp) terminalRootppppmmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
