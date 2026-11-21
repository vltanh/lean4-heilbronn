module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmmmm. -/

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

def pathRootmmmm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) false,Bracket.fact (3,6,7) false,Bracket.fact (1,6,7) false]

def inputRootmmmm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : inputRootmmmm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmmmm : List SignStep := [
   .extreme 2 8 true ⟨(0,1,6),[],8,Bracket.fact (6,0,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,6,8),[],9,Bracket.fact (6,8,9) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,1,2,3,7⟩ (Bracket.fact (6,1,3) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,1,3,7,9⟩ (Bracket.fact (6,7,9) false),
   .plucker ⟨7,1,2,3,6⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,1,3,4,9⟩ (Bracket.fact (7,3,9) true),
   .plucker ⟨8,0,4,6,7⟩ (Bracket.fact (8,4,7) true),
   .plucker ⟨8,0,6,7,9⟩ (Bracket.fact (8,7,9) false),
   .plucker ⟨9,1,2,6,7⟩ (Bracket.fact (9,2,7) false),
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩]

def tableRootmmmm : List SFact := conclusions (initial ++ pathRootmmmm) traceRootmmmm

theorem signsRootmmmm_checked :
    replaySigns inputRootmmmm (initial ++ pathRootmmmm) traceRootmmmm = some tableRootmmmm := by decide +kernel

theorem signsRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : AllHold (SFact.Holds V) tableRootmmmm :=
  S.stage_signs hp (inputRootmmmm_sound S hp) signsRootmmmm_checked

def seedsRootmmmm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [7],(279/1000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,8) false [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,9) true [6,7],(347/500)),
   (.cost (1,3,4) true [],(93/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,4) true [],(93/1000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,7) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,4,9) true [],(93/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,8) true [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cap (0,1,9) false .sideBase,(21/50)),
   (.cap (0,2,9) true .box,(897/1000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000)),
   (.cap (1,2,9) true .box,(897/1000)),
   (.cap (1,3,8) false .box,(237203/299000)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,4,9) true .box,(37240871/74750000))]

def ancestorsRootmmmm : Array Endpoint := #[
   ]

theorem seedsRootmmmm_checked :
    (seedsRootmmmm.all (fun (b,v) => b.check inputRootmmmm tableRootmmmm ancestorsRootmmmm v)) = true := by decide +kernel

def stepsRootmmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [38,20,13],⟨126,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [38,10,14],⟨237,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [40,10,18],⟨279,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [6,15,11,12,39],⟨139,true,(71953/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,13,44],⟨137,true,(5147/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,9⟩)) [11,13,9,47,38],⟨169,true,(116713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,49,11,16,44],⟨179,true,(53021/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,9⟩)) [19,11,24,6,39],⟨239,true,(71953/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [51,9,26,6,40],⟨236,true,(116713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [24,9,26,7,40],⟨246,true,(100879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [51,15,29,11,42],⟨249,true,(31021/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,51,48,26,46],⟨136,true,(15383/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,53,48,9,27,45],⟨146,true,(227/1600)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [54,48,15,21,11,27,39],⟨379,true,(115119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,57,26,48,11,30,45],⟨169,true,(74707/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [11,37,36],⟨12,false,(623/1000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [38,10,48],⟨237,false,(35053/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [53,39,56],⟨126,false,(327123/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,9))) [39,11,43],⟨249,false,(350603/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,50],⟨279,false,(348979/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [52,25,30],⟨237,true,(302713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [36],⟨29,true,(300989/500000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,9,1) [5,6,7] false)) [37],⟨19,true,(62489/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [6],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [7],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,2) 5)) [59,8,1],⟨25,false,(437/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,55,61],⟨137,true,(7259/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,58,11,16,61],⟨179,true,(119889/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [26,0,9,65,40],⟨26,true,(216163/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,9⟩)) [19,11,54,6,39],⟨239,true,(33591/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [73,9,26,6,40],⟨236,true,(124193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [19,47,29,6,67],⟨239,true,(254657/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [19,15,29,7,67],⟨249,true,(119593/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [19,15,29,7,62],⟨134,true,(52189/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,75,70,26,63],⟨136,true,(3547/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 1 2 9)) [37,67,36,68,0,29,11],⟨34,false,(543307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [76,70,15,64,11,27,39],⟨379,true,(33577/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,80,26,70,11,30,60],⟨169,true,(160921/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,71],⟨279,false,(684111/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [31,78,17],⟨138,true,(8197/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [74,25,30],⟨237,true,(310193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [77],⟨123,false,(447811/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [85,74,78],⟨126,false,(629549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [85,10,70],⟨237,false,(343239/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [6,15,11,77,39],⟨139,true,(152709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,78,86],⟨137,true,(3087/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,81,11,16,86],⟨179,true,(126293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,9⟩)) [19,11,76,6,39],⟨239,true,(257009/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [91,9,26,6,40],⟨236,true,(37973/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [76,9,26,7,40],⟨246,true,(36587/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [22,77,28,6,41],⟨234,true,(11699/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [94,88,29,6,67],⟨239,true,(64407/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [94,15,29,7,67],⟨249,true,(119683/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [94,15,29,7,62],⟨134,true,(104457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,1,2,4⟩)) [96,66,15,65,40],⟨49,true,(95763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,95,89,26,82],⟨136,true,(146153/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,93,89,9,27,87],⟨146,true,(7907/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [96,89,15,84,11,27,39],⟨379,true,(17133/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,101,26,89,11,30,87],⟨169,true,(166453/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [93,83,100,22,9,28,39],⟨368,true,(1544/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [93,39,100],⟨126,false,(9258/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,90],⟨279,false,(677707/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [103,99,17],⟨138,true,(337969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [32,100,17],⟨148,true,(17207/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [92,25,30],⟨237,true,(84473/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [97],⟨123,false,(895543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [109,10,89],⟨237,false,(679063/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [6,15,11,97,39],⟨139,true,(15277/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,99,104],⟨137,true,(131869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,102,11,16,104],⟨179,true,(27011/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [95,9,26,6,40],⟨236,true,(38021/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [96,9,26,7,40],⟨246,true,(36601/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [22,97,28,6,41],⟨234,true,(46801/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,9⟩)) [116,111,29,6,67],⟨239,true,(64413/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [116,15,29,7,67],⟨249,true,(239369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [116,15,29,7,62],⟨134,true,(52229/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,107,67],⟨489,true,(16607/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,112,26,105],⟨136,true,(9293/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,115,112,9,27,110],⟨146,true,(80843/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,112,15,108,11,27,39],⟨379,true,(5687/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,123,26,112,11,30,110],⟨169,true,(171519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [115,106,122,22,9,28,39],⟨368,true,(100851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,120,26,107,124,23,40],⟨468,true,(47393/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 9)) [117,16,111,25,11,30,109],⟨679,true,(114691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [115,39,122],⟨126,false,(58891/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,113],⟨279,false,(133789/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [125,121,17],⟨138,true,(342539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [126,122,17],⟨148,true,(10921/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [114,25,30],⟨237,true,(84521/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [25,26,127],⟨279,true,(300691/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [119],⟨123,false,(447771/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 7)) [134,10,112],⟨237,false,(670673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [6,15,11,119,39],⟨139,true,(152771/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,121,128],⟨137,true,(33269/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,124,11,16,128],⟨179,true,(136681/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,9⟩)) [117,9,26,6,40],⟨236,true,(38023/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,6,9⟩)) [118,9,26,7,40],⟨246,true,(29281/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,131,67],⟨489,true,(33619/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,137,26,129],⟨136,true,(37701/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,137,9,27,135],⟨146,true,(40993/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,137,15,132,11,27,39],⟨379,true,(142517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,144,26,137,11,30,135],⟨169,true,(86987/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,130,143,22,9,28,39],⟨368,true,(50917/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,141,26,131,145,23,40],⟨468,true,(96097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,137],⟨237,false,(334733/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,143],⟨126,false,(586623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,138],⟨279,false,(667319/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [146,142,17],⟨138,true,(172819/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [147,143,17],⟨148,true,(353069/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,7))) [139,25,30],⟨237,true,(84523/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,142,149],⟨137,true,(13393/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,145,11,16,149],⟨179,true,(137603/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,152,67],⟨489,true,(135569/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,154,26,150],⟨136,true,(15129/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,154,9,27,148],⟨146,true,(82227/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,154,15,153,11,27,39],⟨379,true,(71373/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,159,26,154,11,30,148],⟨169,true,(87251/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,151,158,22,9,28,39],⟨368,true,(10239/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,156,26,152,160,23,40],⟨468,true,(3027/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,154],⟨237,false,(167153/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,158],⟨126,false,(586141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,155],⟨279,false,(666397/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [161,157,17],⟨138,true,(8667/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [162,158,17],⟨148,true,(177159/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,157,164],⟨137,true,(134117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,160,11,16,164],⟨179,true,(689/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,167,67],⟨489,true,(135949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,168,26,165],⟨136,true,(75763/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,168,9,27,163],⟨146,true,(32941/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,168,15,153,11,27,39],⟨379,true,(28559/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,173,26,168,11,30,163],⟨169,true,(43693/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,166,172,22,9,28,39],⟨368,true,(51293/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,170,26,167,174,23,40],⟨468,true,(4857/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,168],⟨237,false,(26737/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,172],⟨126,false,(58589/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,169],⟨279,false,(3331/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [175,171,17],⟨138,true,(43389/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [176,172,17],⟨148,true,(70969/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,171,178],⟨137,true,(33553/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,174,11,16,178],⟨179,true,(68951/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,181,67],⟨489,true,(136109/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,182,26,179],⟨136,true,(4737/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,182,9,27,177],⟨146,true,(41193/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,182,15,153,11,27,39],⟨379,true,(142821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,187,26,182,11,30,177],⟨169,true,(34969/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,180,186,22,9,28,39],⟨368,true,(12833/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,184,26,181,188,23,40],⟨468,true,(24313/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,182],⟨237,false,(66833/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,186],⟨126,false,(585823/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,183],⟨279,false,(333049/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [189,185,17],⟨138,true,(21703/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [190,186,17],⟨148,true,(22189/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,185,192],⟨137,true,(134237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,188,11,16,192],⟨179,true,(13793/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,195,67],⟨489,true,(34041/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,196,26,193],⟨136,true,(15161/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,196,9,27,191],⟨146,true,(164801/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,196,15,153,11,27,39],⟨379,true,(35707/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,201,26,196,11,30,191],⟨169,true,(43719/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,194,200,22,9,28,39],⟨368,true,(102689/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,198,26,195,202,23,40],⟨468,true,(97291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,196],⟨237,false,(133661/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,200],⟨126,false,(292897/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,197],⟨279,false,(66607/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [203,199,17],⟨138,true,(347299/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [204,200,17],⟨148,true,(88773/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,199,206],⟨137,true,(16781/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,202,11,16,206],⟨179,true,(137941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,209,67],⟨489,true,(17023/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,210,26,207],⟨136,true,(75809/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,210,9,27,205],⟨146,true,(16481/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,210,15,153,11,27,39],⟨379,true,(14283/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,215,26,210,11,30,205],⟨169,true,(34977/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,208,214,22,9,28,39],⟨368,true,(51349/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,212,26,209,216,23,40],⟨468,true,(19461/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,210],⟨237,false,(334147/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,214],⟨126,false,(117157/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,211],⟨279,false,(666059/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [217,213,17],⟨138,true,(86829/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [218,214,17],⟨148,true,(71023/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,213,220],⟨137,true,(134251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,216,11,16,220],⟨179,true,(27589/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,223,67],⟨489,true,(136191/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,224,26,221],⟨136,true,(151621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,224,9,27,219],⟨146,true,(164813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,224,15,153,11,27,39],⟨379,true,(142831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,229,26,224,11,30,219],⟨169,true,(21861/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,222,228,22,9,28,39],⟨368,true,(102701/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,226,26,223,230,23,40],⟨468,true,(9731/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [134,10,224],⟨237,false,(668291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,228],⟨126,false,(292891/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,225],⟨279,false,(133211/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [231,227,17],⟨138,true,(173661/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [232,228,17],⟨148,true,(355123/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,6,7⟩)) [6,16,10,227,234],⟨137,true,(33563/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,237,67],⟨489,true,(68097/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,238,26,235],⟨136,true,(75811/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 6)) [7,30,140,238,9,27,233],⟨146,true,(82407/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [118,238,15,153,11,27,39],⟨379,true,(8927/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 6 9)) [9,242,26,238,11,30,233],⟨169,true,(17489/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,236,241,22,9,28,39],⟨368,true,(51351/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 8 1 2 6 9)) [9,239,26,237,243,23,40],⟨468,true,(3041/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,4,6))) [140,39,241],⟨126,false,(585781/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [244,240,17],⟨138,true,(86831/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [245,241,17],⟨148,true,(177563/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,6,7,9⟩)) [10,243,11,16,246],⟨179,true,(137947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [28,15,29,248,67],⟨489,true,(27239/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 8 1 2 4 6)) [140,247,241,22,9,28,39],⟨368,true,(102703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [10,40,249],⟨279,false,(666053/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,8))) [30,251,35],⟨378,true,(288703/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [30,11,16,117,238,26,252],⟨136,true,(151623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [251,254,17],⟨138,true,(173663/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,8,9⟩)) [28,136,29,255,67],⟨389,true,(15199/100000)⟩⟩]

def recordsRootmmmm : Array Endpoint := recordsThrough seedsRootmmmm stepsRootmmmm 213

theorem recordsRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : RecordsHold A recordsRootmmmm := by
  have hsigns := signsRootmmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmmmm_sound S hp) records_empty seedsRootmmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootmmmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootmmmm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootmmmm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 168) :=
    S.run_area hsigns h5 (ss := (stepsRootmmmm.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 192) :=
    S.run_area hsigns h6 (ss := (stepsRootmmmm.drop 168).take 24) (by decide +kernel)
  have h8 : RecordsHold A (recordsThrough seedsRootmmmm stepsRootmmmm 213) :=
    S.run_area hsigns h7 (ss := (stepsRootmmmm.drop 192).take 21) (by decide +kernel)
  exact h8

def factorsRootmmmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 68,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (1,3,4) true 67,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (0,2,5) true 69,[((437/1000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (0,3,4) true 79,[((-456693/1000000),[]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,7) true 153,[((-84523/250000),[]),(1,[1,2]),((-1),[1,9]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (2,3,8) false 22,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,6) true 139,[((-38023/250000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,4,9) true 118,[((-239369/1000000),[]),(1,[1]),((-1),[1,13]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (2,7,9) false 133,[((-300691/1000000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,9) false 26,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,9) true 29,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,7,8) true 253,[((-288703/1000000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,8,9) false 256,[((-15199/100000),[]),(1,[2,10]),((-1),[2,12]),((-1),[10,13]),((-1),[11]),(1,[11,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,7) false 30,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 34,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,8,9) false 250,[((-27239/200000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,9) false 33,[((-93/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 6,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 7,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 10,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,9) true 11,[((-347/500),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,5) false 8,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 9,[((-279/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,8) false 255,[((-173663/500000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 254,[((-151623/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 15,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,6,7) false 16,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,8) true 4,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 65,[((-300989/500000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 3,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 72,[((-216163/1000000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 5,[((-93/1000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,4,9) true 98,[((-95763/1000000),[]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (0,1,9) false 66,[((-62489/500000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 2,[((-279/1000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (6,7,8) true 35,[((-93/1000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩]

def polynomialsRootmmmm : List Polynomial := factorsRootmmmm.map PhysicalFactor.polynomial

theorem factorsRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : ∀ p ∈ polynomialsRootmmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmmmm_sound S hp) (signsRootmmmm_sound S hp) (recordsRootmmmm_sound S hp)
  decide +kernel

def midRootmmmm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

def boxRootmmmm : Box := [((658137/1000000),(368927/500000)),((753061/1000000),(879439/1000000)),((658137/1000000),(368927/500000)),((719527/1000000),(10993/12500)),((126041/1000000),(621837/1000000)),((105749/1000000),(131589/250000)),((378123/1000000),(362079/500000)),((1041/4000),(603111/1000000)),((174723/1000000),(130873/250000)),((46169/200000),(9156/15625)),((755531/1000000),1),((105749/1000000),(442227/1000000)),((131169/250000),(640071/1000000)),((232853/250000),1)]

def cutsRootmmmm : List Cut := [
   ⟨27,11,true,(105749/1000000)⟩,
   ⟨28,1,true,(300989/500000)⟩,
   ⟨28,13,true,(342251/500000)⟩,
   ⟨31,11,false,(786759/1000000)⟩,
   ⟨3,2,true,(519299/1000000)⟩,
   ⟨3,3,true,(519111/1000000)⟩,
   ⟨32,12,false,(783677/1000000)⟩,
   ⟨33,12,true,(142059/1000000)⟩,
   ⟨5,10,true,(755531/1000000)⟩,
   ⟨5,11,false,(80763/125000)⟩,
   ⟨0,3,true,(65293/125000)⟩,
   ⟨17,2,true,(571177/1000000)⟩,
   ⟨7,12,false,(640071/1000000)⟩,
   ⟨18,3,true,(131169/250000)⟩,
   ⟨20,0,false,(774703/1000000)⟩,
   ⟨20,1,true,(753061/1000000)⟩,
   ⟨20,12,true,(131169/250000)⟩,
   ⟨20,13,true,(232853/250000)⟩,
   ⟨12,11,false,(621841/1000000)⟩,
   ⟨23,11,false,(532433/1000000)⟩,
   ⟨15,3,true,(650143/1000000)⟩,
   ⟨10,2,false,(761163/1000000)⟩,
   ⟨10,3,true,(34617/50000)⟩,
   ⟨1,2,true,(658137/1000000)⟩,
   ⟨25,0,false,(368927/500000)⟩,
   ⟨25,3,true,(719527/1000000)⟩,
   ⟨29,5,true,(105749/1000000)⟩,
   ⟨2,5,false,(580299/1000000)⟩,
   ⟨34,4,true,(126041/1000000)⟩,
   ⟨21,5,false,(131589/250000)⟩,
   ⟨30,7,true,(61449/250000)⟩,
   ⟨16,7,false,(368927/500000)⟩,
   ⟨35,6,true,(378123/1000000)⟩,
   ⟨22,7,true,(8131/31250)⟩,
   ⟨6,6,false,(24963/31250)⟩,
   ⟨11,8,false,(119681/200000)⟩,
   ⟨11,11,false,(442227/1000000)⟩,
   ⟨14,9,false,(368927/500000)⟩,
   ⟨19,9,true,(46169/200000)⟩,
   ⟨4,8,false,(55213/100000)⟩,
   ⟨9,6,false,(362079/500000)⟩,
   ⟨13,7,false,(640683/1000000)⟩,
   ⟨26,9,false,(9156/15625)⟩,
   ⟨36,7,true,(1041/4000)⟩,
   ⟨24,7,false,(603111/1000000)⟩,
   ⟨8,8,false,(130873/250000)⟩,
   ⟨38,0,true,(658137/1000000)⟩,
   ⟨38,2,false,(368927/500000)⟩]

theorem midRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : midRootmmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmmmm))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmmmm) (by decide +kernel) hp))
  exact b16

theorem boxRootmmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmmmm) : boxRootmmmm.Holds x := by
  have hb := midRootmmmm_sound S hp
  have hf := factorsRootmmmm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(368927/500000)),((753061/1000000),(879439/1000000)),((658137/1000000),(761163/1000000)),((719527/1000000),(10993/12500)),((126041/1000000),(621837/1000000)),((105749/1000000),(131589/250000)),((11593/50000),(86563/100000)),((61449/250000),(368927/500000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((755531/1000000),1),((105749/1000000),(532433/1000000)),((131169/250000),(640071/1000000)),((232853/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((658137/1000000),(368927/500000)),((753061/1000000),(879439/1000000)),((658137/1000000),(368927/500000)),((719527/1000000),(10993/12500)),((126041/1000000),(621837/1000000)),((105749/1000000),(131589/250000)),((378123/1000000),(362079/500000)),((1041/4000),(603111/1000000)),((174723/1000000),(130873/250000)),((46169/200000),(9156/15625)),((755531/1000000),1),((105749/1000000),(442227/1000000)),((131169/250000),(640071/1000000)),((232853/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmmmm.drop 32).take 16) (by decide +kernel)
  exact b1

theorem terminalRootmmmm_checked : emptyBox polynomialsRootmmmm[37]! boxRootmmmm = true := by decide +kernel

theorem caseRootmmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmmmm) : False :=
  by
  apply emptyBox_sound terminalRootmmmm_checked (boxRootmmmm_sound S hp)
  apply factorsRootmmmm_sound S hp
  exact List.getElem_mem (l := polynomialsRootmmmm) (n := 37) (by decide +kernel)

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
