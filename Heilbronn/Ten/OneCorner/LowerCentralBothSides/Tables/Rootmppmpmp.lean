module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmpmp. -/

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

def pathRootmppmpmp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) true,Bracket.fact (3,5,6) false,Bracket.fact (0,3,5) true]

def inputRootmppmpmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : inputRootmppmpmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmpmp : List SignStep := [
   .extreme 8 3 true ⟨(0,2,5),[],3,Bracket.fact (2,5,3) false⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,5),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 9 1 true ⟨(3,4,5),[],1,Bracket.fact (4,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,8),[],0,Bracket.fact (5,8,0) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,9),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨3,0,1,5,6⟩ (Bracket.fact (3,0,6) false),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false),
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,0,1,3,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,0,1,3,8⟩ (Bracket.fact (6,0,8) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,0,4) false),
   .plucker ⟨6,0,1,4,9⟩ (Bracket.fact (6,0,9) false),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨6,0,4,7,9⟩ (Bracket.fact (6,7,9) true),
   .plucker ⟨7,0,1,4,6⟩ (Bracket.fact (7,0,4) false),
   .plucker ⟨7,0,1,4,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨8,0,2,6,7⟩ (Bracket.fact (8,0,7) false),
   .plucker ⟨8,0,5,6,7⟩ (Bracket.fact (8,5,7) false),
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨3,0,5,6,7⟩ (Bracket.fact (3,5,7) false)]

def tableRootmppmpmp : List SFact := conclusions (initial ++ pathRootmppmpmp) traceRootmppmpmp

theorem signsRootmppmpmp_checked :
    replaySigns inputRootmppmpmp (initial ++ pathRootmppmpmp) traceRootmppmpmp = some tableRootmppmpmp := by decide +kernel

theorem signsRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : AllHold (SFact.Holds V) tableRootmppmpmp :=
  S.stage_signs hp (inputRootmppmpmp_sound S hp) signsRootmppmpmp_checked

def seedsRootmppmpmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,8) false [5,6],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,8) true [6],(279/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.cost (1,8,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,6) true [7],(279/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,7) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,7,8) true [],(93/1000)),
   (.cost (4,6,7) true [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (6,7,8) false [],(93/1000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,3,4) true .box,(53851/62500)),
   (.cap (0,3,9) true .box,(71867/74750)),
   (.cap (0,4,8) false .box,(71867/74750)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (2,4,8) false .box,(157/250)),
   (.cap (3,4,5) true .box,(13667949/18687500))]

def ancestorsRootmppmpmp : Array Endpoint := #[
   ]

theorem seedsRootmppmpmp_checked :
    (seedsRootmppmpmp.all (fun (b,v) => b.check inputRootmppmpmp tableRootmppmpmp ancestorsRootmppmpmp v)) = true := by decide +kernel

def stepsRootmppmpmp : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [45,12,2],⟨135,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 6)) [48,13,14],⟨346,false,(21113/31250)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [48,33,15],⟨37,false,(21113/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,13,15,57],⟨46,true,(27083/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,1,21,11,49],⟨134,true,(67131/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [27,11,34,5,52],⟨38,true,(123267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,4,5,6⟩)) [32,12,36,11,54],⟨36,true,(123721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,58,41,11,56],⟨47,true,(55221/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 4 8 9)) [43,1,26,11,22,60,49],⟨148,true,(73093/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,48,61],⟨46,false,(91779/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,58],⟨346,false,(629563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,62],⟨37,false,(329087/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,7))) [38,61,16],⟨37,true,(309721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,3,4,1) [5,6,7] false)) [48],⟨14,true,(80181/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,3,4) 7)) [48,33,67],⟨47,false,(91779/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,8⟩)) [11,3,60,68,45],⟨48,true,(279489/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,62,66],⟨46,true,(59411/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [59,4,22,1,46],⟨139,true,(95733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [63,4,22,3,46],⟨189,true,(12139/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [34,1,59,60,48],⟨138,true,(23529/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,1,72,11,49],⟨134,true,(27247/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [35,68,22,11,51],⟨49,true,(126521/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,71,41,11,65],⟨47,true,(120071/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 3 4 9)) [11,73,35,3,76,74,49],⟨148,true,(29923/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,71],⟨346,false,(619073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,77],⟨37,false,(129709/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,77,80],⟨46,true,(122423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [75,4,22,1,46],⟨139,true,(95961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [78,4,22,3,46],⟨189,true,(24377/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [34,1,75,60,48],⟨138,true,(47199/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,1,82,11,49],⟨134,true,(136399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,81,41,11,79],⟨47,true,(61323/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 3 4 9)) [11,83,35,3,76,84,49],⟨148,true,(74969/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,81],⟨346,false,(38467/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,86],⟨37,false,(64597/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,86,89],⟨46,true,(30851/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [85,4,22,1,46],⟨139,true,(4799/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [87,4,22,3,46],⟨189,true,(19509/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [34,1,85,60,48],⟨138,true,(94421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,1,91,11,49],⟨134,true,(136413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,90,41,11,88],⟨47,true,(15439/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 3 4 9)) [11,92,35,3,76,93,49],⟨148,true,(9373/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,90],⟨346,false,(614491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,95],⟨37,false,(40319/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,95,98],⟨46,true,(15467/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [94,4,22,1,46],⟨139,true,(47991/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [96,4,22,3,46],⟨189,true,(97549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [34,1,94,60,48],⟨138,true,(94423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,9⟩)) [35,1,100,11,49],⟨134,true,(68207/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,99,41,11,97],⟨47,true,(1547/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 8 0 3 4 9)) [11,101,35,3,76,102,49],⟨148,true,(149971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 3 4)) [1,41,103,16,68,38,48],⟨167,true,(106941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,99],⟨346,false,(614159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,104],⟨37,false,(80607/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [30,19,106],⟨127,true,(292941/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,104,108],⟨46,true,(123831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [34,1,103,60,48],⟨138,true,(11803/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,110,41,11,107],⟨47,true,(123841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,110],⟨346,false,(38379/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,112],⟨37,false,(25791/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,112,114],⟨46,true,(61931/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,115,41,11,113],⟨47,true,(24773/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,115],⟨346,false,(614033/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,116],⟨37,false,(644751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,116,118],⟨46,true,(3871/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,119,41,11,117],⟨47,true,(3871/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,119],⟨346,false,(614023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,120],⟨37,false,(80593/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,120,122],⟨46,true,(61937/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,123,41,11,121],⟨47,true,(991/8000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [48,61,123],⟨346,false,(614021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [33,48,124],⟨37,false,(644741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [67,68,124,1,48],⟨17,true,(157421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,6,7⟩)) [61,127,1,16,126],⟨16,true,(130313/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [11,16,61,124,126],⟨46,true,(30969/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,3,6,7⟩)) [33,129,41,11,125],⟨47,true,(30969/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 8)) [39,68,25,11,111,129,50],⟨136,true,(94809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 5 0 1 6 8)) [128,37,25,12,3,36,55],⟨68,true,(59993/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [131,61,45],⟨16,false,(67847/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,8))) [16,132,44],⟨78,true,(152993/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [36,131,23],⟨135,true,(280809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,4,7⟩)) [67,68,130,1,48],⟨17,true,(78711/500000)⟩⟩]

def recordsRootmppmpmp : Array Endpoint := recordsThrough seedsRootmppmpmp stepsRootmppmpmp 82

theorem recordsRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : RecordsHold A recordsRootmppmpmp := by
  have hsigns := signsRootmppmpmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmpmp_sound S hp) records_empty seedsRootmppmpmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmpmp stepsRootmppmpmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmpmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmpmp stepsRootmppmpmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmpmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmpmp stepsRootmppmpmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmpmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmppmpmp stepsRootmppmpmp 82) :=
    S.run_area hsigns h2 (ss := (stepsRootmppmpmp.drop 72).take 10) (by decide +kernel)
  exact h3

def factorsRootmppmpmp : List PhysicalFactor := [
   ⟨.quadArea (1,0,2,6) true (.original (.scalar 133)) [5] 0 128 19 8,[((-8649/1000000),[]),((22947/100000),[0,1]),((449/1000),[1,7])]⟩,
   ⟨.endpoint (2,3,4) true 52,[((-93/250),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (0,2,4) true 47,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,3,4) true 48,[((-8649/62500),[]),(1,[2,3])]⟩,
   ⟨.endpoint (0,4,7) false 69,[((91779/200000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,6) false 64,[((91779/200000),[]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,3) false 45,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (2,3,8) false 27,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,6) false 29,[((-93/1000),[]),((-1),[1,5]),(1,[1,7]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (2,6,7) false 30,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 31,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 33,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (3,7,8) true 40,[((-93/1000),[]),((-1),[2,8]),(1,[2,10]),(1,[8,11]),(1,[9]),((-1),[9,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,5,6) false 36,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,7) false 38,[((-93/1000),[]),(1,[2,6]),((-1),[2,8]),((-1),[6,9]),((-1),[7]),(1,[7,8]),(1,[9])]⟩,
   ⟨.endpoint (4,7,9) false 42,[((-93/1000),[]),((-1),[3,9]),(1,[3,13]),(1,[8]),((-1),[8,13]),(1,[9,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,7) true 41,[((-93/1000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,2,7) true 109,[((-292941/1000000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,5) false 18,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 19,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,5) false 135,[((-280809/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,5,8) true 24,[((-279/1000),[]),((-1),[0,4]),(1,[0,10]),(1,[4,11]),((-1),[5,10])]⟩,
   ⟨.endpoint (1,5,6) true 23,[((-93/1000),[]),((-1),[0,4]),(1,[0,6]),(1,[4,7]),((-1),[5,6])]⟩,
   ⟨.endpoint (1,6,8) true 25,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 9,[((-279/1000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 10,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 8,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,4) true 11,[((153/500),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,3,7) true 67,[((-309721/1000000),[]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (0,3,5) true 12,[((-93/1000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 61,[((-123721/1000000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,4,7) false 130,[((-30969/250000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,6) false 129,[((-30969/250000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,7) false 136,[((-78711/500000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,8) false 3,[((-347/500),[]),(1,[0,10])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,7,8) false 134,[((-152993/500000),[]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (0,6,7) true 16,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,2,8,1) [5,6] false) true,[((-93/125),[]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.relation (.quad (3,4,6,8) [7] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,7]),((-1),[6]),(1,[6,11]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.quadSupport (1,0,2,6) true (.original (.scalar 133)) [5] (.standard 0),[((13907/100000),[0,1]),((2697/5000),[1,7])]⟩,
   ⟨.quadSupport (8,4,1,0) true (.original (.scalar 50)) [5,6] (.opposite [5,6] [] (139/10)),[((71867/74750),[0,3]),((990493/2990000),[0,10]),((990493/2990000),[3,11]),((-990493/2990000),[10])]⟩,
   ⟨.quadSupport (8,4,1,2) true (.original (.scalar 53)) [6] (.opposite [6] [6] 12),[((-279/250),[0,1]),((157/250),[0,3]),((61/125),[0,10]),((279/250),[1]),((61/125),[3,11]),((-61/125),[10])]⟩]

def polynomialsRootmppmpmp : List Polynomial := factorsRootmppmpmp.map PhysicalFactor.polynomial

theorem factorsRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : ∀ p ∈ polynomialsRootmppmpmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmpmp_sound S hp) (signsRootmppmpmp_sound S hp) (recordsRootmppmpmp_sound S hp)
  decide +kernel

def midRootmppmpmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmpmp : Box := [((347/500),(870061/1000000)),((416203/1000000),(426881/500000)),((93/250),(74487/100000)),((41081/100000),(822581/1000000)),((106889/1000000),(616607/1000000)),((132753/1000000),(280329/500000)),((11593/50000),(863/1250)),((52493/250000),(711099/1000000)),((148203/500000),(54073/62500)),((52497/125000),(432719/500000)),((159529/200000),1),((27231/250000),(585569/1000000)),((106889/1000000),(25933/50000)),((846821/1000000),1)]

def cutsRootmppmpmp : List Cut := [
   ⟨27,11,true,(105749/1000000)⟩,
   ⟨37,0,true,(347/500)⟩,
   ⟨37,10,true,(788851/1000000)⟩,
   ⟨30,2,false,(822581/1000000)⟩,
   ⟨30,3,false,(822581/1000000)⟩,
   ⟨38,12,true,(10571/100000)⟩,
   ⟨7,1,false,(870263/1000000)⟩,
   ⟨21,0,false,(87027/100000)⟩,
   ⟨21,3,true,(409631/1000000)⟩,
   ⟨21,12,false,(25933/50000)⟩,
   ⟨21,13,true,(423191/500000)⟩,
   ⟨28,5,true,(6679/62500)⟩,
   ⟨39,4,true,(106863/1000000)⟩,
   ⟨26,9,true,(20037/62500)⟩,
   ⟨36,8,true,(22611/125000)⟩,
   ⟨17,8,true,(1657/8000)⟩,
   ⟨10,6,false,(44751/62500)⟩,
   ⟨24,7,false,(360633/500000)⟩,
   ⟨32,5,true,(132753/1000000)⟩,
   ⟨20,5,false,(116873/200000)⟩,
   ⟨22,5,false,(282729/500000)⟩,
   ⟨33,7,true,(52493/250000)⟩,
   ⟨34,8,true,(319/1250)⟩,
   ⟨40,9,true,(332973/1000000)⟩,
   ⟨31,9,true,(80931/200000)⟩,
   ⟨27,11,true,(6679/62500)⟩,
   ⟨37,10,true,(797453/1000000)⟩,
   ⟨30,2,false,(373507/500000)⟩,
   ⟨38,12,true,(106863/1000000)⟩,
   ⟨7,1,false,(427361/500000)⟩,
   ⟨7,11,false,(587713/1000000)⟩,
   ⟨21,0,false,(870061/1000000)⟩,
   ⟨21,3,true,(12837/31250)⟩,
   ⟨21,13,true,(846811/1000000)⟩,
   ⟨39,4,true,(106889/1000000)⟩,
   ⟨18,4,false,(617421/1000000)⟩,
   ⟨10,6,false,(691159/1000000)⟩,
   ⟨24,7,false,(177899/250000)⟩,
   ⟨22,5,false,(280441/500000)⟩,
   ⟨34,8,true,(290101/1000000)⟩,
   ⟨31,9,true,(208819/500000)⟩,
   ⟨27,11,true,(108807/1000000)⟩,
   ⟨37,10,true,(159529/200000)⟩,
   ⟨30,2,false,(372459/500000)⟩,
   ⟨38,12,true,(106889/1000000)⟩,
   ⟨7,1,false,(4269/5000)⟩,
   ⟨7,11,false,(585617/1000000)⟩,
   ⟨21,3,true,(41081/100000)⟩,
   ⟨21,13,true,(846821/1000000)⟩,
   ⟨18,4,false,(1927/3125)⟩,
   ⟨10,6,false,(69043/100000)⟩,
   ⟨24,7,false,(71111/100000)⟩,
   ⟨22,5,false,(280329/500000)⟩,
   ⟨34,8,true,(59089/200000)⟩,
   ⟨31,9,true,(209813/500000)⟩,
   ⟨27,11,true,(27231/250000)⟩,
   ⟨30,2,false,(74487/100000)⟩,
   ⟨7,1,false,(426881/500000)⟩,
   ⟨7,11,false,(585569/1000000)⟩,
   ⟨18,4,false,(616607/1000000)⟩,
   ⟨10,6,false,(863/1250)⟩,
   ⟨24,7,false,(711099/1000000)⟩,
   ⟨34,8,true,(148131/500000)⟩,
   ⟨31,9,true,(41993/100000)⟩,
   ⟨34,8,true,(296387/1000000)⟩,
   ⟨31,9,true,(52497/125000)⟩,
   ⟨34,8,true,(148203/500000)⟩]

theorem midRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : midRootmppmpmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmpmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmpmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmpmp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmpmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : boxRootmppmpmp.Holds x := by
  have hb := midRootmppmpmp_sound S hp
  have hf := factorsRootmppmpmp_sound S hp
  have b0 : Box.Holds [((347/500),(870061/1000000)),((416203/1000000),(427361/500000)),((93/250),(373507/500000)),((409631/1000000),(822581/1000000)),((106863/1000000),(621837/1000000)),((132753/1000000),(282729/500000)),((11593/50000),(44751/62500)),((52493/250000),(360633/500000)),((319/1250),(54073/62500)),((80931/200000),(432719/500000)),((797453/1000000),1),((6679/62500),(587713/1000000)),((106863/1000000),(25933/50000)),((423191/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmpmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(870061/1000000)),((416203/1000000),(426881/500000)),((93/250),(74487/100000)),((41081/100000),(822581/1000000)),((106889/1000000),(616607/1000000)),((132753/1000000),(280329/500000)),((11593/50000),(863/1250)),((52493/250000),(711099/1000000)),((148131/500000),(54073/62500)),((41993/100000),(432719/500000)),((159529/200000),1),((27231/250000),(585569/1000000)),((106889/1000000),(25933/50000)),((846821/1000000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmpmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(870061/1000000)),((416203/1000000),(426881/500000)),((93/250),(74487/100000)),((41081/100000),(822581/1000000)),((106889/1000000),(616607/1000000)),((132753/1000000),(280329/500000)),((11593/50000),(863/1250)),((52493/250000),(711099/1000000)),((148203/500000),(54073/62500)),((52497/125000),(432719/500000)),((159529/200000),1),((27231/250000),(585569/1000000)),((106889/1000000),(25933/50000)),((846821/1000000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmpmp.drop 64).take 3) (by decide +kernel)
  exact b2

def combinationRootmppmpmp : Combination := ⟨[.coordinate 0 true,.coordinate 13 false,.coordinate 2 true,.coordinate 10 false,.coordinate 12 false,.coordinate 0 false,.coordinate 3 true,.physical 43,.coordinate 6 true,.coordinate 6 false,.coordinate 8 false,.physical 42,.coordinate 7 true,.coordinate 8 true,.coordinate 11 true,.coordinate 12 true,.coordinate 9 false,.physical 2,.coordinate 1 true,.coordinate 1 false,.coordinate 13 true,.physical 25,.coordinate 4 true,.coordinate 9 true,.coordinate 3 false,.coordinate 2 false,.coordinate 7 false,.physical 44,.coordinate 5 true,.coordinate 4 false,.physical 27,.physical 30,.physical 3,.physical 7,.physical 1,.physical 21,.physical 29,.physical 19,.coordinate 10 true,.coordinate 5 false,.coordinate 11 false,.physical 6,.physical 12,.physical 11,.physical 15,.physical 41,.physical 10,.physical 24,.physical 9,.physical 16,.physical 13,.physical 32,.physical 23,.physical 8,.physical 33,.physical 14,.physical 35,.physical 5,.physical 4,.physical 31,.physical 47,.physical 0,.physical 45,.physical 48,.physical 49,.physical 46],
   [(2841,[0,1]),
    (272,[2,3]),
    (9199,[0,0,4]),
    (129,[0,2,5]),
    (480,[0,2,3]),
    (193,[0,2,4]),
    (63,[0,3,6]),
    (8688,[0,1,6]),
    (478,[0,6,7]),
    (334,[0,8,9]),
    (1624,[0,8,10]),
    (182,[0,3,8]),
    (827,[0,1,8]),
    (171,[0,8,11]),
    (498,[0,9,12]),
    (705,[0,4,12]),
    (184,[0,11,13]),
    (7,[0,5,14]),
    (87,[0,10,14]),
    (775,[0,4,14]),
    (1242,[0,5,15]),
    (305,[0,15,16]),
    (146,[0,3,5]),
    (1875,[0,5,11]),
    (1142,[0,3,10]),
    (1234,[0,11,16]),
    (167,[0,3,3]),
    (661,[0,1,3]),
    (559,[0,1,17]),
    (273,[1,18,19]),
    (94,[1,3,18]),
    (1034,[2,3,6]),
    (948,[2,3,8]),
    (105,[2,4,8]),
    (181,[2,11,12]),
    (136,[2,3,13]),
    (88,[2,9,15]),
    (157,[2,15,16]),
    (80,[2,3,20]),
    (24,[2,9,16]),
    (92,[1,2,10]),
    (502,[2,3,3]),
    (243,[2,3,21]),
    (129,[2,7,7]),
    (25,[1,6,22]),
    (88,[3,6,12]),
    (159,[1,6,23]),
    (194,[1,6,14]),
    (775,[6,7,14]),
    (287,[1,6,24]),
    (712,[1,6,9]),
    (499,[3,6,16]),
    (526,[1,3,6]),
    (589,[1,6,7]),
    (24,[1,8,22]),
    (537,[12,22,24]),
    (169,[4,12,22]),
    (21,[7,12,22]),
    (7,[5,9,22]),
    (3,[5,11,22]),
    (18,[1,19,22]),
    (166,[22,24,25]),
    (23,[11,22,25]),
    (433,[9,16,22]),
    (102,[16,22,26]),
    (30,[4,22,27]),
    (26,[8,10,28]),
    (9,[8,16,28]),
    (86,[11,12,28]),
    (406,[9,13,28]),
    (100,[9,23,28]),
    (209,[9,24,28]),
    (86,[16,24,28]),
    (27,[7,9,28]),
    (455,[3,8,12]),
    (182,[8,11,12]),
    (517,[7,8,12]),
    (275,[4,8,14]),
    (122,[7,8,14]),
    (85,[8,15,16]),
    (85,[1,8,10]),
    (579,[3,8,16]),
    (273,[1,8,11]),
    (371,[8,11,27]),
    (801,[11,12,12]),
    (299,[7,12,13]),
    (2359,[5,7,12]),
    (252,[7,12,24]),
    (18,[7,12,16]),
    (515,[4,11,12]),
    (797,[4,7,12]),
    (38,[7,11,12]),
    (87,[7,13,14]),
    (220,[3,5,13]),
    (80,[7,15,23]),
    (134,[7,19,23]),
    (251,[9,14,15]),
    (243,[3,14,19]),
    (426,[7,14,19]),
    (32,[9,10,14]),
    (426,[3,9,14]),
    (7,[7,7,14]),
    (739,[3,15,26]),
    (433,[7,15,26]),
    (207,[11,15,16]),
    (235,[5,7,19]),
    (843,[5,7,24]),
    (78,[5,10,11]),
    (502,[3,5,16]),
    (463,[3,5,11]),
    (449,[3,5,7]),
    (129,[11,11,25]),
    (5,[1,11,29]),
    (1096,[9,11,16]),
    (1004,[7,9,16]),
    (214,[1,3,9]),
    (611,[3,10,26]),
    (426,[3,3,26]),
    (152,[3,11,26]),
    (380,[3,7,26]),
    (207,[1,10,21]),
    (25,[1,10,11]),
    (221,[11,11,16]),
    (86,[7,11,16]),
    (120,[1,3,21]),
    (433,[7,30]),
    (198,[22,31]),
    (80,[12,31]),
    (63,[24,31]),
    (67,[10,31]),
    (603,[7,31]),
    (270,[1,32]),
    (26,[33]),
    (775,[6,33]),
    (122,[8,33]),
    (502,[12,33]),
    (87,[13,33]),
    (80,[20,33]),
    (495,[5,33]),
    (243,[3,33]),
    (80,[1,34]),
    (1158,[35]),
    (10000,[0,35]),
    (193,[2,35]),
    (30,[22,35]),
    (1728,[12,35]),
    (224,[23,35]),
    (775,[14,35]),
    (1449,[9,35]),
    (262,[10,35]),
    (526,[3,35]),
    (442,[7,35]),
    (7,[1,36]),
    (1009,[37]),
    (321,[2,37]),
    (334,[8,37]),
    (262,[13,37]),
    (14,[37,38]),
    (1035,[20,37]),
    (235,[19,37]),
    (880,[24,37]),
    (30,[29,37]),
    (86,[37,39]),
    (18,[26,37]),
    (801,[16,37]),
    (502,[37,40]),
    (442,[4,37]),
    (1640,[37,41]),
    (1330,[8,42]),
    (502,[26,42]),
    (20,[18,43]),
    (1763,[8,43]),
    (53,[5,43]),
    (373,[29,43]),
    (418,[26,43]),
    (67,[11,43]),
    (157,[2,44]),
    (29,[8,44]),
    (287,[11,44]),
    (947,[45]),
    (242,[2,45]),
    (203,[38,45]),
    (136,[15,45]),
    (91,[5,45]),
    (60,[29,45]),
    (86,[39,45]),
    (637,[9,45]),
    (18,[26,45]),
    (502,[40,45]),
    (247,[17,45]),
    (1524,[46]),
    (56,[13,46]),
    (435,[24,46]),
    (24,[29,46]),
    (214,[3,46]),
    (66,[17,46]),
    (208,[7,46]),
    (502,[23,47]),
    (526,[15,47]),
    (594,[5,47]),
    (1362,[10,47]),
    (167,[3,47]),
    (654,[0,48]),
    (783,[12,48]),
    (1006,[49]),
    (886,[0,49]),
    (86,[28,49]),
    (637,[8,49]),
    (801,[12,49]),
    (499,[38,49]),
    (373,[29,49]),
    (80,[4,49]),
    (155,[21,49]),
    (157,[27,49]),
    (445,[50]),
    (433,[13,50]),
    (109,[23,50]),
    (65,[5,50]),
    (937,[24,50]),
    (193,[4,50]),
    (60,[13,51]),
    (109,[23,51]),
    (63,[5,51]),
    (23,[19,51]),
    (574,[24,51]),
    (701,[9,51]),
    (148,[4,51]),
    (27,[11,52]),
    (86,[0,53]),
    (701,[22,54]),
    (493,[7,54]),
    (49,[3,55]),
    (1219,[16,56]),
    (1728,[1,57]),
    (66,[1,58]),
    (65,[1,59]),
    (395,[1,60]),
    (1814,[1,61]),
    (80,[1,62]),
    (778,[1,63]),
    (663,[1,64]),
    (975,[0,65]),
    (455,[9,65]),
    (259,[3,65])]⟩

theorem terminalRootmppmpmp_checked : combinationRootmppmpmp.check polynomialsRootmppmpmp boxRootmppmpmp = true := by decide +kernel

theorem caseRootmppmpmp_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmpmp) : False :=
  Combination.false_of_check (boxRootmppmpmp_sound S hp) (factorsRootmppmpmp_sound S hp) terminalRootmppmpmp_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
