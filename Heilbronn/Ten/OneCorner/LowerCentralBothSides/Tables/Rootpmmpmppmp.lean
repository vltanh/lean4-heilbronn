module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmpmppm

/-! Exact signed and affine deductions for rootpmmpmppmp. -/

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

def pathRootpmmpmppmp : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) true,Bracket.fact (0,3,5) false,Bracket.fact (5,7,9) true,Bracket.fact (2,4,6) true,Bracket.fact (1,7,8) false,Bracket.fact (1,6,7) true]

def inputRootpmmpmppmp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((189703/1000000),(19669/25000)),((27259/125000),(126829/200000)),((14369/40000),(430359/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

theorem inputRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : inputRootpmmpmppmp.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmpmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmp) (by decide +kernel) hp))) (boxRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  exact b₀

def traceRootpmmpmppmp : List SignStep := [
   .box (0,5,9) true (-4356026607/500000000000),
   .box (0,6,9) true (-752963343/50000000000),
   .box (0,7,8) false (6467594981/100000000000),
   .box (1,3,5) false (-42290603849/250000000000),
   .box (1,4,5) false (-25169907947/100000000000),
   .box (1,5,8) true (3869551061/50000000000),
   .box (2,3,5) true (-24065852151/250000000000),
   .box (2,4,5) true (-10603357653/100000000000),
   .box (2,4,7) true (1052160727/100000000000),
   .box (3,5,9) false (-101232001457/500000000000),
   .box (4,5,8) true (-24738158371/250000000000),
   .box (4,7,8) true (-363810127/31250000000),
   .box (5,8,9) true (669497479/100000000000),
   .extreme 4 9 true ⟨(0,5,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 3 4 true ⟨(2,6,8),[],4,Bracket.fact (6,8,4) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (4,5,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,2,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,1,2,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmpmppmp : List SFact := conclusions (initial ++ pathRootpmmpmppmp) traceRootpmmpmppmp

theorem signsRootpmmpmppmp_checked :
    replaySigns inputRootpmmpmppmp (initial ++ pathRootpmmpmppmp) traceRootpmmpmppmp = some tableRootpmmpmppmp := by decide +kernel

theorem signsRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : AllHold (SFact.Holds V) tableRootpmmpmppmp :=
  S.stage_signs hp (inputRootpmmpmppmp_sound S hp) signsRootpmmpmppmp_checked

def seedsRootpmmpmppmp : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(120409/250000)),
   (.floor (0,1,4) false,(42489109/100000000)),
   (.floor (0,1,5) false,(78391811/500000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(160226903/500000000)),
   (.floor (0,2,4) true,(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.ancestor ⟨26,true,(166833/1000000)⟩ 0,(166833/1000000)),
   (.cost (0,2,9) true [5,7],(347/500)),
   (.cost (0,3,5) false [],(93/1000)),
   (.ancestor ⟨39,true,(444837/1000000)⟩ 1,(444837/1000000)),
   (.ancestor ⟨45,true,(55311/500000)⟩ 2,(55311/500000)),
   (.cost (0,5,7) true [],(93/1000)),
   (.ancestor ⟨79,true,(25547/200000)⟩ 3,(25547/200000)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.ancestor ⟨126,true,(1829/15625)⟩ 4,(1829/15625)),
   (.ancestor ⟨138,true,(185389/1000000)⟩ 5,(185389/1000000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨235,true,(13303/100000)⟩ 6,(13303/100000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.floor (2,3,9) true,(296623849103/1000000000000)),
   (.cost (2,4,6) true [],(93/1000)),
   (.ancestor ⟨248,true,(60101/500000)⟩ 7,(60101/500000)),
   (.cost (2,4,9) true [6],(279/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,9) false [7],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,6) false .box,(216212017/312500000)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.ancestor ⟨127,false,(399199/1000000)⟩ 8,(399199/1000000)),
   (.cap (1,2,9) true .box,(292599481/500000000)),
   (.cap (1,6,9) true .box,(235169380107/500000000000)),
   (.ancestor ⟨234,false,(153/500)⟩ 9,(153/500)),
   (.ancestor ⟨235,false,(117539/200000)⟩ 10,(117539/200000)),
   (.cap (2,3,7) true .box,(685612593351/1000000000000)),
   (.cap (2,3,9) true .box,(82355342211/100000000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,9) false .box,(608690856227/1000000000000))]

def ancestorsRootpmmpmppmp : Array Endpoint := #[
   recordAt recordsRootpmmpmppm 35,
   recordAt recordsGlobalFinal 143,
   recordAt recordsRootpmmpmppm 32,
   recordAt recordsRootpmmpmppm 37,
   recordAt recordsRootpmmpmppm 40,
   recordAt recordsRootpmmpmppm 41,
   recordAt recordsRootpmmpmppm 34,
   recordAt recordsGlobalFinal 136,
   recordAt recordsRootpmmpmppm 31,
   recordAt recordsRootpmmpmppm 39,
   recordAt recordsRootpmmpmppm 30]

theorem seedsRootpmmpmppmp_checked :
    (seedsRootpmmpmppmp.all (fun (b,v) => b.check inputRootpmmpmppmp tableRootpmmpmppmp ancestorsRootpmmpmppmp v)) = true := by decide +kernel

theorem ancestorsRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : RecordsHold A ancestorsRootpmmpmppmp := by
  intro i hi
  have h : i < 11 := hi
  interval_cases i
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 35
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 143
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 32
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 37
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 40
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 41
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 34
  · exact S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 136
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 31
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 39
  · exact S.area_record (recordsRootpmmpmppm_sound S (scope_sound (earlier := pathRootpmmpmppm) (later := pathRootpmmpmppmp) (by decide +kernel) hp)) 30

def stepsRootpmmpmppmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨0,2,3,5,9⟩)) [8,9,6,10,48],⟨59,true,(136891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,33,39,57],⟨489,true,(60663/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 2 5 7 9)) [43,16,38,21,35,22,56],⟨257,true,(967/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 2 4 6 9)) [31,25,37,19,33,22,54],⟨469,true,(108329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [18,38,22,33,19,37,55],⟨467,true,(103457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [0,44,8,22,3,36,55],⟨67,true,(50403/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [65,6,12],⟨27,true,(2827/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [67,19,22],⟨146,true,(289457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [31,37,66],⟨249,true,(294329/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,9))) [38,65,43],⟨259,true,(2827/10000)⟩⟩,
   ⟨.support (.pentagon (0,4,3,8,2) false) [5,50],⟨48,true,(409073/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,6,7,false⟩) [45,15,6,2,68,22,36],⟨567,true,(21211/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,3),5,2,4,true⟩) [48,27,9,6,49,26],⟨245,false,(326763/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),7,4,8,true⟩) [51,38,13,69,73,32,64],⟨478,true,(151111/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,3,8,true⟩) [53,31,70,16,17,29,39],⟨368,true,(10277/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,1,false⟩) [56,44,25,22,46,47],⟨17,false,(497499/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,0,2,false⟩) [56,44,25,22,0,7,8],⟨27,true,(66663/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,72],⟨257,true,(130509/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [59,41,36,28,71,40,42],⟨469,true,(120309/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,0,9,false⟩) [61,81,37,31,51,52],⟨69,false,(190257/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,0,1,true⟩) [62,43,38,80,0,2,3],⟨17,true,(162123/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,9,5),7,2,3,true⟩) [62,43,38,80,58,60],⟨237,false,(66169/100000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [76,19,24],⟨148,true,(337111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,81],⟨249,true,(306309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,80,43],⟨259,true,(316509/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (5,6,9) 7)) [43,74,44],⟨569,true,(58411/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,87,4,51],⟨235,true,(73349/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,86,39,57],⟨489,true,(1037/8000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 6 9)) [7,25,37,83,8,22,82],⟨127,true,(7813/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [70,38,22,86,19,37,55],⟨467,true,(54729/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 2 4 5)) [5,43,11,38,6,42,75],⟨79,true,(15967/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [89,6,9],⟨23,true,(166349/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,7,9))) [38,51,93],⟨27,false,(658703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [93,68,44],⟨69,true,(105587/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [38,91,25],⟨129,true,(9719/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [92,19,22],⟨146,true,(147729/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),5,1,9,true⟩) [95,80,12,6,3,97,25],⟨159,true,(123779/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,87,63,6,94,30],⟨235,true,(30221/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,85,32,90],⟨478,true,(78343/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,87],⟨257,true,(68597/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,86,40,42],⟨469,true,(6149/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [61,103,37,31,14,97],⟨126,true,(60399/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [100,6,9],⟨23,true,(67421/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [101,19,24],⟨148,true,(171343/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,103],⟨249,true,(15449/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,102,43],⟨259,true,(161597/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,108,105,51],⟨235,true,(155253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,107,39,57],⟨489,true,(130437/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [98,38,22,107,19,37,55],⟨467,true,(110837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [109,6,9],⟨23,true,(341253/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [111,19,22],⟨146,true,(296837/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,108,63,6,112,30],⟨235,true,(78389/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,106,32,110],⟨478,true,(31549/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,108],⟨257,true,(34629/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,107,40,42],⟨469,true,(24671/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [114,6,9],⟨23,true,(171389/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [115,19,24],⟨148,true,(68749/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,117],⟨249,true,(61871/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,116,43],⟨259,true,(81129/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,121,118,51],⟨235,true,(157853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,120,39,57],⟨489,true,(130551/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [113,38,22,120,19,37,55],⟨467,true,(22223/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [122,6,9],⟨23,true,(343853/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [124,19,22],⟨146,true,(59423/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,121,63,6,125,30],⟨235,true,(633/4000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,119,32,123],⟨478,true,(78969/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,121],⟨257,true,(138777/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,120,40,42],⟨469,true,(7713/62500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [127,6,9],⟨23,true,(1377/4000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [128,19,24],⟨148,true,(171969/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,130],⟨249,true,(9669/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,129,43],⟨259,true,(324777/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,134,131,51],⟨235,true,(158499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,133,39,57],⟨489,true,(130567/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [126,38,22,133,19,37,55],⟨467,true,(1737/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [135,6,9],⟨23,true,(344499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [137,19,22],⟨146,true,(18573/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,134,63,6,138,30],⟨235,true,(158591/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,132,32,136],⟨478,true,(39493/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,134],⟨257,true,(138829/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,133,40,42],⟨469,true,(24683/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [140,6,9],⟨23,true,(344591/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [141,19,24],⟨148,true,(85993/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,143],⟨249,true,(61883/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,142,43],⟨259,true,(324829/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,147,144,51],⟨235,true,(31729/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,146,39,57],⟨489,true,(130569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [139,38,22,146,19,37,55],⟨467,true,(111177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [148,6,9],⟨23,true,(68929/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [150,19,22],⟨146,true,(297177/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,147,63,6,151,30],⟨235,true,(31733/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,145,32,149],⟨478,true,(78989/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,147],⟨257,true,(138839/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,146,40,42],⟨469,true,(15427/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [153,6,9],⟨23,true,(68933/200000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [154,19,24],⟨148,true,(171989/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,156],⟨249,true,(38677/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,155,43],⟨259,true,(324839/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,160,157,51],⟨235,true,(39669/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,3,8,9⟩)) [32,40,159,39,57],⟨489,true,(13057/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [152,38,22,159,19,37,55],⟨467,true,(111179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [161,6,9],⟨23,true,(86169/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [163,19,22],⟨146,true,(297179/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,160,63,6,164,30],⟨235,true,(3967/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,9),7,4,8,true⟩) [55,38,25,91,158,32,162],⟨478,true,(157979/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,9),7,2,5,true⟩) [56,44,25,22,15,34,160],⟨257,true,(138841/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,7),6,4,9,false⟩) [84,41,36,28,159,40,42],⟨469,true,(123417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [166,6,9],⟨23,true,(8617/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,4,8) 7)) [167,19,24],⟨148,true,(343979/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [31,37,169],⟨249,true,(309417/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,5,9) 7)) [38,168,43],⟨259,true,(324841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,5,9⟩)) [30,6,173,170,51],⟨235,true,(158683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,9⟩)) [172,1,20,5,53],⟨49,true,(222881/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 6 7)) [165,38,22,172,19,37,55],⟨467,true,(5559/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [174,6,9],⟨23,true,(344683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [173,51,6],⟨59,false,(230799/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [176,19,22],⟨146,true,(14859/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,7))) [31,36,176],⟨247,true,(14859/50000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,1),5,4,9,false⟩) [45,15,6,2,175,20,172],⟨459,true,(152467/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,9),5,2,3,false⟩) [51,173,63,6,177,30],⟨235,true,(39671/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,2,true⟩) [53,31,179,104,53],⟨126,false,(24463/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,3) 5)) [182,6,9],⟨23,true,(86171/250000)⟩⟩]

def recordsRootpmmpmppmp : Array Endpoint := recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 122

theorem recordsRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : RecordsHold A recordsRootpmmpmppmp := by
  have hsigns := signsRootpmmpmppmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmpmppmp_sound S hp) (ancestorsRootpmmpmppmp_sound S hp) seedsRootpmmpmppmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpmmpmppmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpmmpmppmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpmmpmppmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpmmpmppmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpmmpmppmp.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpmmpmppmp stepsRootpmmpmppmp 122) :=
    S.run_area hsigns h4 (ss := (stepsRootpmmpmppmp.drop 120).take 2) (by decide +kernel)
  exact h5

def factorsRootpmmpmppmp : List PhysicalFactor := [
   ⟨.barycentric ⟨⟨(0,2,3),5,0,3,true⟩,48,182,9,6,0,184,0⟩,[((-93/1000),[1,2]),((773694375201/1000000000000),[2,4]),((-773694375201/1000000000000),[5])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,0,2,true⟩,51,38,93,79,0,0,51⟩,[((71539724333/250000000000),[]),((-879439/1000000),[1,9]),((66663/200000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(0,2,9),7,4,9,false⟩,51,38,93,79,175,172,0⟩,[((-15967/125000),[1]),((15967/125000),[1,13]),((-879439/1000000),[3,9]),((658703/1000000),[3,13]),((879439/1000000),[8]),((-879439/1000000),[8,13]),((879439/1000000),[9,12]),((-658703/1000000),[12])]⟩,
   ⟨.barycentric ⟨⟨(1,2,4),6,0,2,false⟩,53,31,179,104,0,0,5⟩,[((-93/1000),[0,1]),((-60399/500000),[1]),((10992998497/12500000000),[1,7])]⟩,
   ⟨.barycentric ⟨⟨(1,6,9),7,0,2,false⟩,56,44,25,22,0,7,8⟩,[((-15960809691391131/500000000000000000),[]),((-93/1000),[0,1]),((-93/1000),[1,7]),((235169380107/500000000000),[1,9]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,4,9),6,0,2,false⟩,61,169,37,31,0,5,8⟩,[((-93/1000),[1]),((77373/100000),[1,7]),((-93/1000),[1,13])]⟩,
   ⟨.barycentric ⟨⟨(2,9,5),7,4,9,false⟩,62,43,168,38,172,0,181⟩,[((-93/1000),[1]),((93/1000),[1,13]),((93/1000),[3,5]),((-608690856227/1000000000000),[3,9]),((422690856227/1000000000000),[3,13]),((-93/1000),[4]),((93/1000),[4,13]),((-93/1000),[5,12]),((608690856227/1000000000000),[8]),((-608690856227/1000000000000),[8,13]),((608690856227/1000000000000),[9,12]),((-422690856227/1000000000000),[12])]⟩,
   ⟨.endpoint (2,4,7) true 180,[((-14859/50000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,7,9) false 38,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,5,9) false 173,[((-324841/1000000),[]),((-1),[1,5]),(1,[1,13]),((-1),[4,13]),(1,[5,12])]⟩,
   ⟨.endpoint (1,6,9) true 23,[((-279/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (0,2,7) true 79,[((-66663/200000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,3,5) false 9,[((-93/1000),[]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (5,7,9) true 43,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (5,6,9) true 88,[((-58411/200000),[]),(1,[4,7]),((-1),[4,13]),((-1),[5,6]),(1,[5,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.quad (1,2,6,9) [7] true (.opposite [7] [] (149/20)),(1,2,9),(1,2,6),(1,6,9),true,true,true,(13857/20000),97,183⟩,[((-237755897/1562500000),[]),((-53709/500000),[0,1]),((-190921/500000),[0,6]),((24463/50000),[0,12]),((9719/31250),[1,7]),((-20359/100000),[1,13]),((13857/20000),[6,13]),((-13857/20000),[7,12])]⟩,
   ⟨.supportEnvelope ⟨.pentagon (0,2,6,7,1) true,(0,1,2),(0,1,7),(0,2,7),false,false,true,(1023/1000),0,78⟩,[((-59903357091/250000000000),[]),((-525501/1000000),[0,1]),((120409/250000),[0,8]),((1023/1000),[1,9])]⟩]

def polynomialsRootpmmpmppmp : List Polynomial := factorsRootpmmpmppmp.map PhysicalFactor.polynomial

theorem factorsRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : ∀ p ∈ polynomialsRootpmmpmppmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmpmppmp_sound S hp) (signsRootpmmpmppmp_sound S hp) (recordsRootpmmpmppmp_sound S hp)
  decide +kernel

def midRootpmmpmppmp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(138901/250000)),((105749/1000000),(197899/500000)),((223183/500000),(19661/25000)),((189703/1000000),(19669/25000)),((27259/125000),(126829/200000)),((14369/40000),(430359/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def boxRootpmmpmppmp : Box := [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(509763/1000000)),((105749/1000000),(355469/1000000)),((124199/250000),(19661/25000)),((44149/200000),(304901/500000)),((241161/1000000),(29113/50000)),((105863/250000),(383001/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)]

def cutsRootpmmpmppmp : List Cut := [
   ⟨10,7,false,(304901/500000)⟩,
   ⟨11,9,true,(5922/15625)⟩,
   ⟨8,8,false,(625749/1000000)⟩,
   ⟨7,8,false,(29113/50000)⟩,
   ⟨9,4,false,(509763/1000000)⟩,
   ⟨14,6,true,(484751/1000000)⟩,
   ⟨15,6,true,(489561/1000000)⟩,
   ⟨16,9,true,(81301/200000)⟩,
   ⟨0,5,false,(375079/1000000)⟩,
   ⟨1,9,false,(211967/250000)⟩,
   ⟨2,9,false,(386437/500000)⟩,
   ⟨3,7,true,(210747/1000000)⟩,
   ⟨4,9,true,(16859/40000)⟩,
   ⟨5,7,true,(44149/200000)⟩,
   ⟨6,9,false,(384499/500000)⟩,
   ⟨12,5,false,(355469/1000000)⟩,
   ⟨13,8,true,(120379/500000)⟩,
   ⟨15,6,true,(124199/250000)⟩,
   ⟨4,9,true,(105863/250000)⟩,
   ⟨6,9,false,(383001/500000)⟩,
   ⟨13,8,true,(241161/1000000)⟩]

theorem midRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : midRootpmmpmppmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmpmppmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmpmppmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmpmppmp) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmpmppmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmpmppmp) : boxRootpmmpmppmp.Holds x := by
  have hb := midRootpmmpmppmp_sound S hp
  have hf := factorsRootpmmpmppmp_sound S hp
  have b0 : Box.Holds [((347/500),(10997/12500)),((347/500),(879439/1000000)),((461749/1000000),(879759/1000000)),((122447/200000),(10993/12500)),((225913/1000000),(509763/1000000)),((105749/1000000),(355469/1000000)),((124199/250000),(19661/25000)),((44149/200000),(304901/500000)),((241161/1000000),(29113/50000)),((105863/250000),(383001/500000)),((209123/250000),1),((105749/1000000),(287919/500000)),((10571/100000),(227731/500000)),((83653/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmpmppmp.drop 0).take 21) (by decide +kernel)
  exact b0

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
