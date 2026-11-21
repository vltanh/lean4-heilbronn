module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppppmmpm

/-! Exact signed and affine deductions for rootppppmmpmm. -/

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

def pathRootppppmmpmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) true,Bracket.fact (7,8,9) false,Bracket.fact (1,3,7) false,Bracket.fact (2,4,7) true,Bracket.fact (2,6,7) false,Bracket.fact (3,6,7) false]

def inputRootppppmmpmm : Box := [((793123/1000000),(10997/12500)),((793123/1000000),(879439/1000000)),((708623/1000000),(879759/1000000)),((793123/1000000),(10993/12500)),((22637/200000),(502239/1000000)),((95519/500000),(599997/1000000)),((465711/1000000),(363661/500000)),((286881/1000000),(287631/500000)),((509669/1000000),(19661/25000)),((505761/1000000),(19669/25000)),((9237/10000),1),((105749/1000000),(430217/1000000)),((10571/100000),(90071/500000)),((923739/1000000),1)]

theorem inputRootppppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmm) : inputRootppppmmpmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppppmmpm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpmm) (by decide +kernel) hp))) (boxRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp))
  exact b₀

def traceRootppppmmpmm : List SignStep := [
   .box (0,4,6) false (251233833/6250000000),
   .box (0,5,8) false (39609955263/1000000000000),
   .box (0,5,9) true (3531260859/1000000000000),
   .box (0,6,8) false (23957154587/500000000000),
   .box (0,6,9) true (-13062662649/40000000000),
   .box (0,7,8) false (-6441578911/50000000000),
   .box (0,7,9) true (-329072612471/1000000000000),
   .box (1,3,5) false (-301373609/2000000000),
   .box (1,3,6) false (-156402291/1000000000),
   .box (1,4,5) false (-176588045743/1000000000000),
   .box (1,5,7) true (22409213/488281250),
   .box (2,3,5) true (-122824230529/500000000000),
   .box (2,4,5) true (-72721/250000),
   .box (2,4,6) true (-65801/1000000),
   .box (2,5,7) false (3108784149/100000000000),
   .box (3,5,9) false (-12258390649/62500000000),
   .box (3,6,9) false (-83997241693/500000000000),
   .box (3,7,9) false (2393696477/100000000000),
   .box (4,5,8) true (-217971949903/1000000000000),
   .box (4,6,8) true (-92953305009/1000000000000),
   .box (4,7,8) true (-31652099269/1000000000000),
   .box (5,7,8) false (11411385049/250000000000),
   .box (5,7,9) true (4370237973/125000000000),
   .box (5,8,9) true (5953903813/100000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (1,7,8) false⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(1,7,9),[],6,Bracket.fact (1,7,6) false⟩ true (53615578321/250000000000) .box,
   .capacity ⟨(2,6,8),[],7,Bracket.fact (6,8,7) true⟩ false (129933342589/500000000000) .box,
   .capacity ⟨(3,4,6),[],5,Bracket.fact (4,6,5) false⟩ true (242928245687/1000000000000) .box,
   .capacity ⟨(3,4,6),[],7,Bracket.fact (4,6,7) false⟩ true (242928245687/1000000000000) .box,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppppmmpmm : List SFact := conclusions (initial ++ pathRootppppmmpmm) traceRootppppmmpmm

theorem signsRootppppmmpmm_checked :
    replaySigns inputRootppppmmpmm (initial ++ pathRootppppmmpmm) traceRootppppmmpmm = some tableRootppppmmpmm := by decide +kernel

theorem signsRootppppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmm) : AllHold (SFact.Holds V) tableRootppppmmpmm :=
  S.stage_signs hp (inputRootppppmmpmm_sound S hp) signsRootppppmmpmm_checked

def seedsRootppppmmpmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(629044093129/1000000000000)),
   (.floor (0,1,3) false,(793123/1000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(793123/1000000)),
   (.floor (0,2,9) true,(732638646897/1000000000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,3) true,(1437620809/2000000000)),
   (.floor (1,2,4) true,(793123/1000000)),
   (.floor (1,3,4) true,(120240793123/1000000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.ancestor ⟨139,true,(60101/500000)⟩ 0,(60101/500000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.ancestor ⟨236,true,(145637/1000000)⟩ 1,(145637/1000000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.ancestor ⟨246,true,(17453/125000)⟩ 2,(17453/125000)),
   (.cost (2,4,9) true [6,7],(347/500)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) true [6],(279/1000)),
   (.ancestor ⟨346,true,(57311/500000)⟩ 3,(57311/500000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.ancestor ⟨479,true,(39133/250000)⟩ 4,(39133/250000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.ancestor ⟨14,false,(12089/15625)⟩ 5,(12089/15625)),
   (.cap (0,2,3) true .box,(773694375201/1000000000000)),
   (.cap (0,2,7) true .box,(17297685691/25000000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,9) true .box,(92509146267/100000000000)),
   (.cap (0,4,9) true .box,(77373/100000)),
   (.cap (1,2,3) true .box,(879759206877/1000000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (2,3,9) true .box,(811634773467/1000000000000)),
   (.ancestor ⟨247,false,(169099/500000)⟩ 6,(169099/500000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.ancestor ⟨469,false,(270553/500000)⟩ 7,(270553/500000))]

def ancestorsRootppppmmpmm : Array Endpoint := #[
   ⟨139,true,(60101/500000)⟩,
   ⟨236,true,(145637/1000000)⟩,
   ⟨246,true,(17453/125000)⟩,
   ⟨346,true,(57311/500000)⟩,
   ⟨479,true,(39133/250000)⟩,
   ⟨14,false,(12089/15625)⟩,
   ⟨247,false,(169099/500000)⟩,
   ⟨469,false,(270553/500000)⟩]

theorem seedsRootppppmmpmm_checked :
    (seedsRootppppmmpmm.all (fun (b,v) => b.check inputRootppppmmpmm tableRootppppmmpmm ancestorsRootppppmmpmm v)) = true := by decide +kernel

private theorem ancestorRootppppmmpmmValue0 :
    recordAt recordsGlobalFinal 137 = (⟨139,true,(60101/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue1 :
    recordAt recordsRootppppmmpm 102 = (⟨236,true,(145637/1000000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue2 :
    recordAt recordsRootppppmmpm 103 = (⟨246,true,(17453/125000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue3 :
    recordAt recordsRootppppmmpm 93 = (⟨346,true,(57311/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue4 :
    recordAt recordsRootppppmmpm 96 = (⟨479,true,(39133/250000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue5 :
    recordAt recordsGlobalFinal 120 = (⟨14,false,(12089/15625)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue6 :
    recordAt recordsRootppppmmpm 98 = (⟨247,false,(169099/500000)⟩ : Endpoint) := by decide +kernel

private theorem ancestorRootppppmmpmmValue7 :
    recordAt recordsRootppppmmpm 107 = (⟨469,false,(270553/500000)⟩ : Endpoint) := by decide +kernel

theorem ancestorsRootppppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmm) : RecordsHold A ancestorsRootppppmmpmm := by
  intro i hi
  have h : i < 8 := hi
  interval_cases i
  · change (⟨139,true,(60101/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue0 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 137)
  · change (⟨236,true,(145637/1000000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue1 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 102)
  · change (⟨246,true,(17453/125000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue2 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 103)
  · change (⟨346,true,(57311/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue3 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 93)
  · change (⟨479,true,(39133/250000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue4 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 96)
  · change (⟨14,false,(12089/15625)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue5 ▸ (S.area_record (recordsGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 120)
  · change (⟨247,false,(169099/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue6 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 98)
  · change (⟨469,false,(270553/500000)⟩ : Endpoint).Holds A
    exact ancestorRootppppmmpmmValue7 ▸ (S.area_record (recordsRootppppmmpm_sound S (scope_sound (earlier := pathRootppppmmpm) (later := pathRootppppmmpmm) (by decide +kernel) hp)) 107)

def stepsRootppppmmpmm : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,9⟩)) [8,2,12,0,28],⟨129,true,(170947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [17,4,20,3,38],⟨26,true,(227539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [17,40,20,8,38],⟨126,true,(126179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [18,25,17,26,39],⟨247,true,(39917/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,4,6,9⟩)) [21,25,19,26,37],⟨679,true,(23953/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [18,2,12,4,33],⟨129,true,(171477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 4 6 7 9)) [25,16,44,14,26,15,39],⟨237,true,(47023/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 7)) [9,21,23,45,10,18,36],⟨147,true,(70251/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [18,10,12,46,45,23,35],⟨379,true,(55707/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 7 9)) [48,17,21,22,16,25,39],⟨237,true,(103563/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 9)) [1,44,11,6,2,24,32],⟨167,true,(124113/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [43,35,47],⟨127,false,(57927/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [19,42,50],⟨127,true,(85823/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [25,47,50],⟨146,true,(71523/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [19,20,44],⟨279,true,(61153/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [26,25,44],⟨469,true,(369297/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,2,4,false⟩) [30,19,6,41,3,43],⟨246,true,(19889/125000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),6,1,4,false⟩) [35,56,53,42,35],⟨146,false,(594149/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,4),7,0,9,false⟩) [35,43,47,52,2,31,33],⟨79,false,(661623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,9,false⟩) [51,19,50,42,2,31,58],⟨69,false,(21121/31250)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,2,3,false⟩) [51,19,50,42,7,49],⟨236,true,(160519/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,2,4,false⟩) [51,19,50,42,8,43],⟨246,true,(2533/15625)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [57,25,50,47,2,33,59],⟨79,false,(614923/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,3,false⟩) [57,25,50,47,7,14,60],⟨237,true,(223651/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,4,false⟩) [57,25,50,47,8,61],⟨247,true,(2031/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [38,55,20,61,8,45],⟨126,true,(65629/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,2,4,true⟩) [38,55,20,61,38],⟨246,false,(311433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,4,9,true⟩) [38,55,20,61,38],⟨469,false,(259309/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,4,true⟩) [38,26,54,64,38],⟨247,false,(311433/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,9,false⟩) [38,26,54,64,38],⟨279,false,(227359/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [69,44,20,19,31,62],⟨69,false,(25819/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [69,44,20,19,63,16],⟨236,true,(1173/6250)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [69,44,20,19,64,18],⟨246,true,(175169/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,9,false⟩) [67,44,26,25,33,70],⟨79,false,(596273/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,3,false⟩) [67,44,26,25,14,71,16],⟨237,true,(243649/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [67,44,26,25,72,18],⟨247,true,(4433/25000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [34,74,10],⟨127,false,(543111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [38,72,20],⟨469,false,(505561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [38,75,26],⟨279,false,(219939/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,7⟩)) [75,65,19,8,76],⟨246,true,(35733/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [79,45,20,8,38],⟨126,true,(134927/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,7,9⟩)) [75,45,54,8,38],⟨127,true,(352727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [75,20,18,19,78],⟨246,true,(23027/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [18,25,82,26,77],⟨247,true,(184701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,4,7,9⟩)) [19,55,20,25,66],⟨679,true,(2761/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,4,6⟩)) [19,47,25,81,68],⟨167,true,(147287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 4 7)) [9,54,23,45,10,18,36],⟨147,true,(144467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [82,35,80],⟨146,false,(560297/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [19,80,85],⟨127,true,(187607/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [25,86,85],⟨146,true,(192377/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,6,9))) [38,82,20],⟨469,false,(248257/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [83,38,26],⟨279,false,(432497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [19,20,84],⟨279,true,(6481/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [26,25,84],⟨469,true,(193791/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,3),7,0,2,true⟩) [34,74,10,88,27,29],⟨27,false,(691907/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,0,9,false⟩) [76,19,85,80,2,31,73],⟨69,false,(25703/40000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,0,9,false⟩) [87,25,85,86,2,33,95],⟨79,false,(596051/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,0,4,true⟩) [38,93,20,82,3,33],⟨46,true,(26037/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,2,4,true⟩) [38,93,20,82,38],⟨246,false,(73287/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [91,84,20,19,31,96],⟨69,false,(157349/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [91,84,20,19,74,16],⟨236,true,(201623/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [91,84,20,19,83,18],⟨246,true,(188947/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,9,false⟩) [90,84,26,25,33,99],⟨79,false,(583303/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,3,false⟩) [90,84,26,25,14,100,16],⟨237,true,(63381/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [90,84,26,25,101,18],⟨247,true,(94779/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [38,101,20],⟨469,false,(491783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [38,104,26],⟨279,false,(10691/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,6,9⟩)) [101,4,20,3,38],⟨26,true,(274243/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [101,45,20,8,38],⟨126,true,(68603/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [104,20,18,19,106],⟨246,true,(192149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [18,25,109,26,105],⟨247,true,(481/2500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,4,7⟩)) [19,97,25,107,98],⟨67,true,(60021/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,4,7⟩)) [19,89,25,108,98],⟨167,true,(165589/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,4,7,9⟩)) [19,93,20,25,98],⟨679,true,(76231/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [18,10,12,103,45,23,35],⟨379,true,(118333/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [103,92,114],⟨239,true,(695907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [110,38,26],⟨279,false,(212399/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [19,20,113],⟨279,true,(169231/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [26,25,113],⟨469,true,(200997/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(0,2,7),6,3,4,false⟩) [94,19,111,107,5,14,23],⟨346,true,(115699/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [36,114,117,103,36],⟨237,false,(8871/25000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [38,118,20,109,8,45],⟨126,true,(27583/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,2,4,true⟩) [38,118,20,109,38],⟨246,false,(17421/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,1,4,false⟩) [38,26,117,110,35,12],⟨147,false,(63231/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,4,true⟩) [38,26,117,110,38],⟨247,false,(17421/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,4,9,true⟩) [38,26,117,110,38],⟨479,false,(60717/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,0,9,false⟩) [116,113,20,19,31,102],⟨69,false,(311037/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,1,4,false⟩) [116,113,20,19,35,123,12],⟨146,false,(105877/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [116,113,20,19,103,115],⟨236,true,(12991/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [116,113,20,19,110,18],⟨246,true,(194057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,4,9,true⟩) [116,113,20,19,38,125],⟨469,false,(488119/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,0,9,false⟩) [130,113,26,25,33,126],⟨79,false,(7221/12500)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,3,false⟩) [130,113,26,25,14,128,115],⟨237,true,(258173/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [130,113,26,25,129,18],⟨247,true,(24307/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [19,121,112],⟨127,true,(49563/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,9) 7)) [132,117,114],⟨239,true,(89371/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 6)) [38,129,20],⟨469,false,(486673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [38,133,26],⟨279,false,(211371/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [133,20,18,19,137],⟨246,true,(195453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [18,25,138,26,136],⟨247,true,(195483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,2,4,7,9⟩)) [19,118,20,25,122],⟨679,true,(82577/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,4⟩)) [139,10,23,134,120],⟨147,true,(155153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,4,6⟩)) [19,141,25,134,124],⟨167,true,(184059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,7⟩)) [117,2,13,4,131],⟨129,true,(34487/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [18,10,12,132,143,23,35],⟨379,true,(59463/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 2 3 7 9)) [144,138,117,119,135,25,136],⟨237,true,(264851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [145,117,144],⟨239,true,(722239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [19,20,140],⟨279,true,(175577/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [26,25,140],⟨469,true,(207343/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,6,4),7,2,4,false⟩) [127,25,142,141,8,138],⟨247,true,(39323/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,3,9),7,2,3,true⟩) [36,144,147,145,36],⟨237,false,(68311/200000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),6,1,2,false⟩) [38,148,20,138,8,143],⟨126,true,(13889/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,4,true⟩) [38,26,147,149,38],⟨247,false,(66511/250000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,2,9,false⟩) [38,26,147,149,38],⟨279,false,(420583/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,4,9),7,4,9,true⟩) [38,26,147,149,38],⟨479,false,(225961/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,3,false⟩) [153,140,20,19,145,146],⟨236,true,(109133/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,2,4,false⟩) [153,140,20,19,149,18],⟨246,true,(98467/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,3,7,true⟩) [153,140,20,19,150,144],⟨367,false,(10263/62500)⟩⟩,
   ⟨.ordinary (.bary ⟨(2,7,9),6,4,9,true⟩) [153,140,20,19,38,154],⟨469,false,(240759/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,3,false⟩) [158,140,26,25,14,155,146],⟨237,true,(26853/100000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,2,4,false⟩) [158,140,26,25,156,18],⟨247,true,(198057/1000000)⟩⟩,
   ⟨.ordinary (.bary ⟨(4,9,6),7,6,9,false⟩) [158,140,26,25,158],⟨679,false,(115993/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,7) 6)) [19,151,142],⟨127,true,(415949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [160,147,26],⟨249,true,(705743/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,4,9) 7)) [38,160,26],⟨279,false,(419141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [156,143,20,8,38],⟨126,true,(6961/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,4,6,7,9⟩)) [160,20,163,19,164],⟨246,true,(200537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,2,6,7,9⟩)) [163,25,166,26,158],⟨247,true,(201497/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,3,4⟩)) [167,10,23,162,150],⟨147,true,(4203/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,2,4,6⟩)) [19,168,25,162,152],⟨167,true,(20417/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,1,3,4,6⟩)) [23,169,25,10,157],⟨147,true,(168303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,4,6⟩)) [159,25,19,23,157],⟨247,true,(102377/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,3,4,9⟩)) [171,144,147,23,150],⟨479,true,(83453/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,4,6,9⟩)) [147,25,19,172,161],⟨247,true,(207683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,2,4,6,9⟩)) [147,25,19,172,152],⟨679,true,(22637/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,3,4,6,9⟩)) [23,174,144,25,157],⟨479,true,(84959/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,7))) [173,35,170],⟨127,false,(251727/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [173,38,175],⟨279,false,(396129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [177,19,20],⟨679,false,(210129/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [175,25,174],⟨469,true,(222007/500000)⟩⟩,
   ⟨.ordinary (.bary ⟨(1,2,7),6,2,4,false⟩) [176,19,169,165,8,173],⟨246,true,(203939/1000000)⟩⟩]

def recordsRootppppmmpmm : Array Endpoint := recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 141

theorem recordsRootppppmmpmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppppmmpmm) : RecordsHold A recordsRootppppmmpmm := by
  have hsigns := signsRootppppmmpmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppppmmpmm_sound S hp) (ancestorsRootppppmmpmm_sound S hp) seedsRootppppmmpmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppppmmpmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppppmmpmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppppmmpmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppppmmpmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppppmmpmm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppppmmpmm stepsRootppppmmpmm 141) :=
    S.run_area hsigns h4 (ss := (stepsRootppppmmpmm.drop 120).take 21) (by decide +kernel)
  exact h5

def endRootppppmmpmm : ScalarEnd := .baryZero ⟨(2,4,9),6,6,7,true⟩ [38,179,20,180,19,25,178]

theorem terminalRootppppmmpmm_checked : endRootppppmmpmm.check tableRootppppmmpmm recordsRootppppmmpmm = true := by decide +kernel

theorem caseRootppppmmpmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppppmmpmm) : False :=
  S.scalar_end (signsRootppppmmpmm_sound S hp) (recordsRootppppmmpmm_sound S hp) terminalRootppppmmpmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
