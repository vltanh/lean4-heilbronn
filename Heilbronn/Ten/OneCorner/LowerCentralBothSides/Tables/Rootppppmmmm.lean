module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmm

/-! Exact signed and affine deductions for rootppppmmmm. -/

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

def pathRootppppmmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) false,Bracket.fact (3,6,7) false]

def inputRootppppmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((54359/500000),(260307/500000)),((37183/250000),(599997/1000000)),((317131/1000000),(19661/25000)),((37733/200000),(702983/1000000)),((237917/500000),(857179/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(74387/125000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

theorem inputRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : inputRootppppmmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp))) (boxRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmmm : List SignStep := [
   .box (0,5,9) true (83523722181/1000000000000),
   .box (0,6,9) true (-60710884987/1000000000000),
   .box (0,7,9) true (-42246707519/250000000000),
   .box (1,4,5) false (5922844557/500000000000),
   .box (2,3,5) true (337144539/100000000000),
   .box (3,5,9) false (-22438540977/500000000000),
   .box (4,5,8) true (-395935629/125000000000),
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (7,0,4) false⟩,
   .extreme 2 8 true ⟨(0,7,9),[],8,Bracket.fact (0,7,8) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(2,3,4),[7],6,Bracket.fact (4,2,6) false⟩ true (155344511157/250000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,6,7⟩ (Bracket.fact (4,6,7) true),
   .plucker ⟨4,0,2,6,8⟩ (Bracket.fact (4,6,8) true),
   .plucker ⟨5,1,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,3,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,2,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) false)]

def tableRootppppmmmm : List SFact := conclusions (initial ++ pathRootppppmmmm) traceRootppppmmmm

theorem signsRootppppmmmm_checked :
    replaySigns inputRootppppmmmm (initial ++ pathRootppppmmmm) traceRootppppmmmm = some tableRootppppmmmm := by decide +kernel

theorem signsRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : AllHold (SFact.Holds V) tableRootppppmmmm :=
  S.stage_signs hp (inputRootppppmmmm_sound S hp) signsRootppppmmmm_checked

def seedsRootppppmmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9119568507/50000000000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨29,true,(374863/1000000)⟩ 0,(374863/1000000)),
   (.floor (0,3,9) true,(579990521589/1000000000000)),
   (.ancestor ⟨49,true,(7339/40000)⟩ 1,(7339/40000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 2,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.ancestor ⟨167,true,(99047/1000000)⟩ 3,(99047/1000000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.ancestor ⟨189,true,(121583/1000000)⟩ 4,(121583/1000000)),
   (.ancestor ⟨236,true,(1961/15625)⟩ 5,(1961/15625)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,4,6) true [],(93/1000)),
   (.cost (2,4,7) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.ancestor ⟨259,true,(123477/1000000)⟩ 6,(123477/1000000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (3,7,9) false [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (7,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(19078515359/20000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.ancestor ⟨134,false,(153/500)⟩ 7,(153/500)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,5) true .box,(187596243639/250000000000)),
   (.cap (2,3,9) true .box,(428341832661/500000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨369,false,(31909/50000)⟩ 8,(31909/50000))]

def ancestorsRootppppmmmm : Array Endpoint := #[
   ⟨29,true,(374863/1000000)⟩,
   ⟨49,true,(7339/40000)⟩,
   ⟨139,true,(60101/500000)⟩,
   ⟨167,true,(99047/1000000)⟩,
   ⟨189,true,(121583/1000000)⟩,
   ⟨236,true,(1961/15625)⟩,
   ⟨259,true,(123477/1000000)⟩,
   ⟨134,false,(153/500)⟩,
   ⟨369,false,(31909/50000)⟩]

theorem seedsRootppppmmmm_checked :
    (seedsRootppppmmmm.all (fun (b,v) => b.check inputRootppppmmmm tableRootppppmmmm ancestorsRootppppmmmm v)) = true := by decide +kernel

private theorem ancestorRootppppmmmmValue0 :
    recordAt recordsGlobalFinal 141 = (⟨29,true,(374863/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue1 :
    recordAt recordsGlobalFinal 123 = (⟨49,true,(7339/40000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue2 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue3 :
    recordAt recordsRootppppmmm 42 = (⟨167,true,(99047/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue4 :
    recordAt recordsGlobalFinal 134 = (⟨189,true,(121583/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue5 :
    recordAt recordsRootppppmmm 47 = (⟨236,true,(1961/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue6 :
    recordAt recordsGlobalFinal 132 = (⟨259,true,(123477/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue7 :
    recordAt recordsRootppppmmm 43 = (⟨134,false,(153/500)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmmmValue8 :
    recordAt recordsRootppppmmm 48 = (⟨369,false,(31909/50000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : RecordsHold A ancestorsRootppppmmmm := by
  intro i hi
  have h : i < 9 := hi
  interval_cases i
  · change (⟨29,true,(374863/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp)) 141)
  · change (⟨49,true,(7339/40000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue1 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp)) 123)
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue2 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp)) 137)
  · change (⟨167,true,(99047/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue3 ▸ (S.area_record (recordsRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmm) (by decide +kernel) hp)) 42)
  · change (⟨189,true,(121583/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue4 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp)) 134)
  · change (⟨236,true,(1961/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue5 ▸ (S.area_record (recordsRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmm) (by decide +kernel) hp)) 47)
  · change (⟨259,true,(123477/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue6 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmmm) (by decide +kernel) hp)) 132)
  · change (⟨134,false,(153/500)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue7 ▸ (S.area_record (recordsRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmm) (by decide +kernel) hp)) 43)
  · change (⟨369,false,(31909/50000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmmmValue8 ▸ (S.area_record (recordsRootppppmmm_sound S (scope_sound (earlier := pathRootppppmmm) (later := pathRootppppmmmm) (by decide +kernel) hp)) 48)

def stepsRootppppmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,3,6) 7)) [41,19,24],⟨136,true,(285047/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,6⟩)) [15,59,17,18,52],⟨146,true,(67693/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [30,7,36,5,57],⟨26,true,(19071/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,6,7,9⟩)) [29,41,27,43,58],⟨237,true,(119423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,6,9⟩)) [39,60,37,21,53],⟨469,true,(6297/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,3⟩)) [29,3,20,7,51],⟨129,true,(57447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [59,31,41,15,19,30,54],⟨167,true,(3539/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 1 2 3 9)) [14,45,20,31,64,38,56],⟨147,true,(5043/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 9)) [29,22,20,32,64,40,52],⟨569,true,(19643/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 3 4 9)) [39,65,21,41,20,44,53],⟨679,true,(19843/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [35,61,13],⟨27,true,(56271/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [12,10,67],⟨69,true,(56843/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [62,52,19],⟨127,false,(667337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,17,65],⟨127,true,(18703/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,65],⟨136,true,(18703/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [62,31,38],⟨234,true,(305423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [30,36,63],⟨249,true,(15597/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,68],⟨369,true,(57043/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [74],⟨124,false,(694577/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,3,9,false⟩) [47,16,6,2,8,20,29],⟨359,true,(244441/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,9,false⟩) [47,16,6,2,9,21,75],⟨459,true,(8137/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,70,25,36],⟨569,true,(7249/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,1,4,true⟩) [49,35,13,61,1,15,66],⟨146,true,(151131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,27,73,17,21,75,39],⟨469,true,(167471/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,1,false⟩) [52,62,19,72,47,48],⟨17,false,(5993/8000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,62,19,72,64,56],⟨279,false,(634237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [77,30,81,17,52,18],⟨136,false,(628071/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [77,30,81,17,14,74],⟨236,true,(133817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [71,35,65,17,47,83],⟨16,false,(13249/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,0,1,false⟩) [85,41,65,19,48,87],⟨17,false,(143463/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [85,41,65,19,14,86],⟨237,true,(7661/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,1,9,true⟩) [54,38,31,89,64,20,21],⟨179,true,(25087/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,4),7,5,9,true⟩) [54,38,31,89,34,78,79],⟨579,true,(28581/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,5),6,1,9,true⟩) [55,40,32,86,64,20,23],⟨169,true,(24771/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [56,76,36,86,14,64],⟨126,true,(46643/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,3,false⟩) [56,76,36,86,52,20],⟨136,false,(628057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [84,68,36,35,69,7],⟨26,true,(96223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,95,13],⟨27,true,(282223/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,80],⟨69,true,(9437/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,91],⟨79,true,(65781/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [89,31,38],⟨234,true,(9643/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,82],⟨249,true,(353471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [35,7,36,96,84],⟨26,true,(1927/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [99,93,30,14,77],⟨236,true,(67183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [102,64,36,14,56],⟨126,true,(93359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [102,19,41,14,94],⟨237,true,(6133/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [73,31,41,15,19,30,54],⟨167,true,(57687/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,100,43,30,76,31,54],⟨679,true,(109509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,73,100,56],⟨146,true,(86971/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [35,101,13],⟨27,true,(5647/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [104,52,19],⟨127,false,(6641/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,103,105],⟨127,true,(301733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,105],⟨136,true,(150687/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [104,31,38],⟨234,true,(15433/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,106],⟨279,true,(295509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,106],⟨369,true,(295509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [112],⟨124,false,(34567/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,97,92,36],⟨569,true,(118851/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,98,90,113],⟨579,true,(151279/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,102,111,103,21,100,39],⟨469,true,(182227/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,104,19,110,64,56],⟨279,false,(315331/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [115,30,107,103,52,18],⟨136,false,(626373/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [115,30,107,103,14,112],⟨236,true,(135039/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [109,35,105,103,47,88],⟨16,false,(328711/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,0,1,false⟩) [120,41,105,19,48,122],⟨17,false,(22379/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [120,41,105,19,14,121],⟨237,true,(12309/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [56,114,36,121,14,64],⟨126,true,(1869/20000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [119,106,36,35,108,7],⟨26,true,(19383/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,126,13],⟨27,true,(56583/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,116],⟨69,true,(304851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,117],⟨79,true,(337279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [124,31,38],⟨234,true,(30909/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,118],⟨249,true,(368227/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [35,7,36,127,119],⟨26,true,(48499/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [130,125,30,14,115],⟨236,true,(67569/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [133,64,36,14,56],⟨126,true,(93463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [133,19,41,14,120],⟨237,true,(24621/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [111,31,41,15,19,30,54],⟨167,true,(28923/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,131,43,30,114,31,54],⟨679,true,(56629/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,111,131,56],⟨146,true,(18001/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [35,132,13],⟨27,true,(141499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [135,52,19],⟨127,false,(132731/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,134,136],⟨127,true,(60431/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,136],⟨136,true,(75423/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [135,31,38],⟨234,true,(61821/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,137],⟨279,true,(149629/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,137],⟨369,true,(149629/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [143],⟨124,false,(138179/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,128,92,36],⟨569,true,(29799/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,129,90,144],⟨579,true,(152737/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,133,142,134,21,131,39],⟨469,true,(93691/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,135,19,141,64,56],⟨279,false,(63017/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [146,30,138,134,52,18],⟨136,false,(626059/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [146,30,138,134,14,143],⟨236,true,(135233/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [140,35,136,134,47,123],⟨16,false,(41073/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,0,1,false⟩) [151,41,136,19,48,153],⟨17,false,(89501/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [151,41,136,19,14,152],⟨237,true,(123181/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [56,145,36,152,14,64],⟨126,true,(23369/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [150,137,36,35,139,7],⟨26,true,(48543/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,157,13],⟨27,true,(141543/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,147],⟨69,true,(76299/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,148],⟨79,true,(338737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [155,31,38],⟨234,true,(309181/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [152,32,40],⟨235,true,(321233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,149],⟨249,true,(186691/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [35,7,36,158,150],⟨26,true,(97099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [161,156,30,14,146],⟨236,true,(135249/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [165,64,36,14,56],⟨126,true,(46739/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [165,19,41,14,151],⟨237,true,(123183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [14,12,162,3,16,8,50],⟨135,true,(168693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [142,31,41,15,19,30,54],⟨167,true,(115739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,163,43,30,145,31,54],⟨679,true,(114591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,142,163,56],⟨146,true,(90981/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [35,164,13],⟨27,true,(283099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [167,52,19],⟨127,false,(663577/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,166,169],⟨127,true,(302217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,169],⟨136,true,(301739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [167,31,38],⟨234,true,(309183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,170],⟨279,true,(300591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,170],⟨369,true,(300591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [176],⟨124,false,(690817/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,159,92,36],⟨569,true,(119237/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,160,90,177],⟨579,true,(9567/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,165,175,166,21,163,39],⟨469,true,(37833/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,167,19,174,64,56],⟨279,false,(157521/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [179,30,171,166,52,18],⟨136,false,(626009/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [179,30,171,166,14,176],⟨236,true,(27053/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [173,35,169,166,47,154],⟨16,false,(41071/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,0,1,false⟩) [184,41,169,19,48,186],⟨17,false,(71599/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [184,41,169,19,14,185],⟨237,true,(24639/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [56,178,36,185,14,64],⟨126,true,(2337/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,5,false⟩) [56,178,36,185,16,168,23],⟨156,true,(101217/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [183,170,36,35,172,7],⟨26,true,(48557/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [190,2,10],⟨16,true,(287217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,191,13],⟨27,true,(141557/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,180],⟨69,true,(305237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,181],⟨79,true,(5298/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [188,31,38],⟨234,true,(61839/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,5) 6)) [185,32,40],⟨235,true,(64253/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,182],⟨249,true,(75033/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,6,7,9⟩)) [35,7,36,193,183],⟨26,true,(24279/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [196,189,30,14,179],⟨236,true,(33817/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,7⟩)) [200,19,41,14,184],⟨237,true,(30799/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [14,12,197,3,16,8,50],⟨135,true,(168697/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 7 8 9)) [46,14,26,201,90,28,56],⟨178,true,(103717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [175,31,41,15,19,30,54],⟨167,true,(57873/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,198,43,30,178,31,54],⟨679,true,(115057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,175,198,56],⟨146,true,(18261/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [35,199,13],⟨27,true,(70779/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [201,52,19],⟨127,false,(165891/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,189,204],⟨127,true,(151113/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,204],⟨136,true,(150873/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [42,19,203],⟨138,true,(289717/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,4,7))) [201,31,38],⟨234,true,(77299/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,205],⟨279,true,(301057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,205],⟨369,true,(301057/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [212],⟨124,false,(172701/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,194,92,36],⟨569,true,(59621/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,195,90,213],⟨579,true,(9573/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,200,210,189,21,198,39],⟨469,true,(94889/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,201,19,209,64,56],⟨279,false,(63007/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,3,false⟩) [215,30,206,189,52,18],⟨136,false,(626001/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,2,3,false⟩) [215,30,206,189,14,212],⟨236,true,(13527/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,1,false⟩) [208,35,204,189,47,187],⟨16,false,(657131/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,3),7,2,3,false⟩) [220,41,204,19,14,221],⟨237,true,(61599/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),6,1,2,false⟩) [56,214,36,221,14,64],⟨126,true,(93481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [219,205,36,35,207,7],⟨26,true,(97119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,225,13],⟨27,true,(283119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,216],⟨69,true,(152621/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,217],⟨79,true,(10599/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,4) 7)) [223,31,38],⟨234,true,(154599/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,218],⟨249,true,(187889/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,6⟩)) [229,224,30,14,215],⟨236,true,(135271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,9⟩)) [229,8,39,4,56],⟨34,true,(57283/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [210,31,41,15,19,30,54],⟨167,true,(115747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,230,43,30,214,31,54],⟨679,true,(115219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,210,230,56],⟨146,true,(182829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [35,224,233],⟨127,true,(75557/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,233],⟨136,true,(301747/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,234],⟨279,true,(301219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,234],⟨369,true,(301219/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [229],⟨124,false,(345401/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,9,false⟩) [47,16,6,2,227,92,36],⟨569,true,(119243/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,228,90,238],⟨579,true,(153199/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,6,1),5,3,4,false⟩) [222,190,10,2,232,18,37],⟨345,true,(159481/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,237,224,21,230,39],⟨469,true,(189989/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,2,9,false⟩) [52,223,19,236,64,56],⟨279,false,(157517/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,4,true⟩) [240,30,235,224,53,54],⟨346,false,(247417/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,2,false⟩) [245,234,36,35,226,7],⟨26,true,(607/6250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,7) 6)) [35,247,13],⟨27,true,(3539/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [12,10,241],⟨69,true,(305243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,242],⟨79,true,(339199/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,244],⟨249,true,(375989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 6 7)) [237,31,41,15,19,30,54],⟨167,true,(28937/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,251,43,30,239,31,54],⟨679,true,(57637/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [41,19,252],⟨136,true,(75437/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,253],⟨279,true,(150637/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,253],⟨369,true,(150637/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,250,90,255],⟨579,true,(15321/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,254,224,21,251,39],⟨469,true,(95031/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,257],⟨79,true,(33921/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,258],⟨249,true,(188031/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,260,43,30,256,31,54],⟨679,true,(57647/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,261],⟨279,true,(150647/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,261],⟨369,true,(150647/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,259,90,262],⟨579,true,(153213/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,254,224,21,260,39],⟨469,true,(190087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,264],⟨79,true,(339213/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,265],⟨249,true,(376087/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,267,43,30,263,31,54],⟨679,true,(1153/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,268],⟨279,true,(3013/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,268],⟨369,true,(3013/10000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,7,9,false⟩) [47,16,6,2,266,90,269],⟨579,true,(30643/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,254,224,21,267,39],⟨469,true,(38019/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,7,9) 5)) [11,12,271],⟨79,true,(67843/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,272],⟨249,true,(75219/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,274,43,30,270,31,54],⟨679,true,(57651/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,275],⟨369,true,(150651/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,254,224,21,274,39],⟨469,true,(95049/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,277],⟨249,true,(188049/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,278,43,30,276,31,54],⟨679,true,(115303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 6)) [18,36,37,64,254,278,56],⟨146,true,(182943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,279],⟨369,true,(301303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),6,4,9,false⟩) [52,231,254,224,21,278,39],⟨469,true,(190099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [30,36,282],⟨249,true,(376099/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 3 6 7 9)) [41,283,43,30,281,31,54],⟨679,true,(14413/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [35,36,284],⟨279,true,(37663/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [43,41,284],⟨369,true,(37663/125000)⟩⟩]

def recordsRootppppmmmm : Array Endpoint := recordsThrough seedsRootppppmmmm stepsRootppppmmmm 228

private theorem areaRootppppmmmmSlice0 :
    runArea tableRootppppmmmm (seedRecords seedsRootppppmmmm) ((stepsRootppppmmmm.drop 0).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 20) := by decide +kernel

private theorem areaRootppppmmmmSlice1 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 20) ((stepsRootppppmmmm.drop 20).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 40) := by decide +kernel

private theorem areaRootppppmmmmSlice2 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 40) ((stepsRootppppmmmm.drop 40).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 60) := by decide +kernel

private theorem areaRootppppmmmmSlice3 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 60) ((stepsRootppppmmmm.drop 60).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 80) := by decide +kernel

private theorem areaRootppppmmmmSlice4 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 80) ((stepsRootppppmmmm.drop 80).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 100) := by decide +kernel

private theorem areaRootppppmmmmSlice5 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 100) ((stepsRootppppmmmm.drop 100).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 120) := by decide +kernel

private theorem areaRootppppmmmmSlice6 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 120) ((stepsRootppppmmmm.drop 120).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 140) := by decide +kernel

private theorem areaRootppppmmmmSlice7 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 140) ((stepsRootppppmmmm.drop 140).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 160) := by decide +kernel

private theorem areaRootppppmmmmSlice8 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 160) ((stepsRootppppmmmm.drop 160).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 180) := by decide +kernel

private theorem areaRootppppmmmmSlice9 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 180) ((stepsRootppppmmmm.drop 180).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 200) := by decide +kernel

private theorem areaRootppppmmmmSlice10 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 200) ((stepsRootppppmmmm.drop 200).take 20) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 220) := by decide +kernel

private theorem areaRootppppmmmmSlice11 :
    runArea tableRootppppmmmm (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 220) ((stepsRootppppmmmm.drop 220).take 8) =
      some (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 228) := by decide +kernel

theorem recordsRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : RecordsHold A recordsRootppppmmmm := by
  have hsigns := signsRootppppmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmmm_sound S hp) (ancestorsRootppppmmmm_sound S hp) seedsRootppppmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 20) :=
    S.run_area hsigns hbase areaRootppppmmmmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 40) :=
    S.run_area hsigns h0 areaRootppppmmmmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 60) :=
    S.run_area hsigns h1 areaRootppppmmmmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 80) :=
    S.run_area hsigns h2 areaRootppppmmmmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 100) :=
    S.run_area hsigns h3 areaRootppppmmmmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 120) :=
    S.run_area hsigns h4 areaRootppppmmmmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 140) :=
    S.run_area hsigns h5 areaRootppppmmmmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 160) :=
    S.run_area hsigns h6 areaRootppppmmmmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 180) :=
    S.run_area hsigns h7 areaRootppppmmmmSlice8
  have h9 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 200) :=
    S.run_area hsigns h8 areaRootppppmmmmSlice9
  have h10 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 220) :=
    S.run_area hsigns h9 areaRootppppmmmmSlice10
  have h11 : RecordsHold A (recordsThrough seedsRootppppmmmm stepsRootppppmmmm 228) :=
    S.run_area hsigns h10 areaRootppppmmmmSlice11
  exact h11

def factorsRootppppmmmm : List PhysicalFactor := [
   ⟨.quadArea (2,3,4,6) false (.original (.contact 3)) [7] 229 231 30 37,[((-25947/1000000),[]),((449/1000),[1]),((551/1000),[1,2]),((-1),[1,2,3]),(1,[1,3,7]),((-1),[1,7]),(1,[2,3,6]),((-551/1000),[2,6]),((-551/1000),[3,7]),((-449/1000),[6]),((551/1000),[7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,240,30,280,224,0,0,5⟩,[((-93/1000),[0,1]),((-93481/1000000),[1]),((345401/500000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,2,4,false⟩,240,30,280,224,15,0,0⟩,[((93/1000),[0,1]),((-93/1000),[0,3]),((298901/500000),[1]),((-345401/500000),[1,7]),((345401/500000),[3,7]),((-345401/500000),[6])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,0,2,false⟩,57,282,36,30,0,5,7⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(3,4,6),7,0,2,false⟩,246,44,41,38,4,5,247⟩,[((-65505619/3125000000),[]),((-93/1000),[1]),((-93/1000),[1,2]),((-93/1000),[1,7]),((247417/500000),[1,9])]⟩,
   ⟨.endpoint (2,4,7) false 31,[((-93/1000),[]),((-1),[1]),(1,[1,9]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (2,4,9) true 283,[((-376099/1000000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,5,7) false 33,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (1,3,8) false 211,[((-289717/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 254,[((-75437/250000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (0,2,7) true 248,[((-3539/12500),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,1,6) false 192,[((-287217/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,7) false 11,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,5,9) true 12,[((-93/1000),[]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,6,9) true 249,[((-305243/1000000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (9,2,7,4) [6] true (.standard 0),(2,4,9),(2,7,9),(4,7,9),true,true,false,(2697/5000),57,285⟩,[((-2914099299/12500000000),[]),((-14881/62500),[1]),((77373/100000),[1,9]),((-267817/500000),[1,13]),((-2697/5000),[3,9]),((37663/125000),[3,13]),((2697/5000),[8]),((23433/100000),[8,13]),((-23433/100000),[9,12]),((-37663/125000),[12])]⟩]

def polynomialsRootppppmmmm : List Polynomial := factorsRootppppmmmm.map PhysicalFactor.polynomial

theorem factorsRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : ∀ p ∈ polynomialsRootppppmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppppmmmm_sound S hp) (signsRootppppmmmm_sound S hp) (recordsRootppppmmmm_sound S hp)
  decide +kernel

def midRootppppmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((54359/500000),(260307/500000)),((37183/250000),(599997/1000000)),((317131/1000000),(19661/25000)),((37733/200000),(702983/1000000)),((237917/500000),(857179/1000000)),((317247/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(74387/125000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def boxRootppppmmmm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((403619/1000000),(10993/12500)),((54657/500000),(26023/50000)),((154331/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(144503/250000)),((62493/125000),(857179/1000000)),((359493/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590043/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)]

def cutsRootppppmmmm : List Cut := [
   ⟨6,3,true,(403619/1000000)⟩,
   ⟨8,11,false,(590043/1000000)⟩,
   ⟨11,6,true,(326471/1000000)⟩,
   ⟨10,9,true,(80483/250000)⟩,
   ⟨5,8,true,(99957/200000)⟩,
   ⟨9,7,false,(144503/250000)⟩,
   ⟨12,5,true,(74663/500000)⟩,
   ⟨0,6,false,(770737/1000000)⟩,
   ⟨1,7,true,(6451/31250)⟩,
   ⟨2,6,false,(152209/200000)⟩,
   ⟨3,7,true,(110321/500000)⟩,
   ⟨4,9,true,(359493/1000000)⟩,
   ⟨13,4,true,(21757/200000)⟩,
   ⟨14,6,true,(328567/1000000)⟩,
   ⟨7,4,false,(130149/250000)⟩,
   ⟨12,5,true,(77059/500000)⟩,
   ⟨15,8,true,(62493/125000)⟩,
   ⟨13,4,true,(109291/1000000)⟩,
   ⟨7,4,false,(26023/50000)⟩,
   ⟨12,5,true,(154331/1000000)⟩,
   ⟨13,4,true,(54657/500000)⟩]

theorem midRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : midRootppppmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppppmmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppppmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppppmmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppppmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmmm) : boxRootppppmmmm.Holds x := by
  have hb := midRootppppmmmm_sound S hp
  have hf := factorsRootppppmmmm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((403619/1000000),(10993/12500)),((54657/500000),(26023/50000)),((154331/1000000),(599997/1000000)),((328567/1000000),(152209/200000)),((110321/500000),(144503/250000)),((62493/125000),(857179/1000000)),((359493/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(590043/1000000)),((10571/100000),(290629/1000000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppppmmmm.drop 0).take 21) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
