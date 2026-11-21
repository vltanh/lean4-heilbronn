module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootmppmmmp

/-! Exact signed and affine deductions for rootmppmmmpm. -/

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

def pathRootmppmmmpm : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) false,Bracket.fact (0,4,7) true,Bracket.fact (0,5,6) false]

def inputRootmppmmmpm : Box := [((528551/1000000),(10997/12500)),((528551/1000000),(879439/1000000)),((132077/250000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(349561/500000)),((37733/200000),(600449/1000000)),((24917/125000),(598909/1000000)),((410691/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : inputRootmppmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootmppmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootmppmmmpm) (by decide +kernel) hp))) (boxRootmppmmmp_sound S (scope_sound (earlier := pathRootmppmmmp) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootmppmmmpm : List SignStep := [
   .box (0,6,9) true (24223196837/500000000000),
   .box (0,7,8) false (37449069831/500000000000),
   .box (1,3,5) false (71595933673/1000000000000),
   .box (1,3,6) false (36033943323/500000000000),
   .box (1,4,5) false (259911929/20000000000),
   .box (2,3,5) true (27968220839/1000000000000),
   .box (2,4,5) true (4423/50000),
   .box (2,4,7) true (35179/500000),
   .box (3,5,9) false (-13401760291/250000000000),
   .box (3,6,9) false (-13982346229/500000000000),
   .box (4,5,8) true (23952306791/500000000000),
   .box (4,6,8) true (9880234267/125000000000),
   .box (4,7,8) true (11847706229/500000000000),
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 0 2 true ⟨(4,6,7),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .capacity ⟨(0,1,6),[5],7,Bracket.fact (1,6,7) true⟩ false (3844122317/6250000000) .box,
   .capacity ⟨(0,2,7),[6],5,Bracket.fact (7,0,5) false⟩ true (17297685691/25000000000) .box,
   .capacity ⟨(1,2,9),[6],7,Bracket.fact (2,9,7) false⟩ true (655345532673/1000000000000) .box,
   .plucker ⟨0,1,3,5,7⟩ (Bracket.fact (0,3,5) true),
   .plucker ⟨0,1,3,5,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨0,1,4,5,7⟩ (Bracket.fact (0,4,5) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false),
   .plucker ⟨6,0,1,5,9⟩ (Bracket.fact (6,5,9) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false),
   .plucker ⟨7,0,1,2,9⟩ (Bracket.fact (7,0,9) false),
   .plucker ⟨7,0,2,6,9⟩ (Bracket.fact (7,6,9) false),
   .capacity ⟨(0,1,4),[5,7],6,Bracket.fact (4,0,6) true⟩ false (120890021/156250000) .box,
   .plucker ⟨4,0,1,5,6⟩ (Bracket.fact (4,5,6) true)]

def tableRootmppmmmpm : List SFact := conclusions (initial ++ pathRootmppmmmpm) traceRootmppmmmpm

theorem signsRootmppmmmpm_checked :
    replaySigns inputRootmppmmmpm (initial ++ pathRootmppmmmpm) traceRootmppmmmpm = some tableRootmppmmmpm := by decide +kernel

theorem signsRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : AllHold (SFact.Holds V) tableRootmppmmmpm :=
  S.stage_signs hp (inputRootmppmmmpm_sound S hp) signsRootmppmmmpm_checked

def seedsRootmppmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,4) false [5,7],(347/500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(528551/1000000)),
   (.floor (0,3,4) true,(2828809313/12500000000)),
   (.cost (0,4,6) false [],(93/1000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [6],(279/1000)),
   (.floor (1,3,4) true,(120240528551/1000000000000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,7) false [6],(279/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [7],(279/1000)),
   (.cost (6,7,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,7) false .box,(6586202273/12500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,1,9) false .box,(2504357807/6250000000)),
   (.cap (0,2,4) true .box,(879439/1000000)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,4,6) false .box,(8647987701/12500000000))]

def ancestorsRootmppmmmpm : Array Endpoint := #[
   ]

theorem seedsRootmppmmmpm_checked :
    (seedsRootmppmmmpm.all (fun (b,v) => b.check inputRootmppmmmpm tableRootmppmmmpm ancestorsRootmppmmmpm v)) = true := by decide +kernel

def stepsRootmppmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [33,18,8],⟨15,false,(340897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,4,5,7⟩)) [7,1,0,8,33],⟨45,true,(138909/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,2,16,0,32],⟨147,true,(22299/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,6,9⟩)) [29,0,17,6,39],⟨49,true,(73093/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 7)) [11,7,23,0,12,6,36],⟨167,true,(14091/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,43,24,0,14,6,36],⟨169,true,(33453/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,9))) [17,0,35],⟨49,true,(193151/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,44],⟨127,true,(37341/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,45],⟨129,true,(79953/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [0],⟨12,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [31],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [9],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [47,0,42,49,38],⟨17,true,(161861/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,52,16,0,32],⟨147,true,(117607/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,46,24,0,48,6,36],⟨169,true,(7403/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,47,26,49,7,9,38],⟨37,true,(4473/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,47,28,49,7,11,38],⟨67,true,(57407/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,46,55,17,52,27,32],⟨479,true,(98699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,48,56,3,23,37],⟨167,true,(124977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,57,4,19,0,25,38],⟨79,true,(20717/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [9,49,32],⟨23,true,(6353/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,4))) [10,49,50],⟨24,true,(19197/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,8))) [13,49,34],⟨28,true,(2331/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [48,49,35],⟨29,true,(306557/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [48,37,49],⟨19,true,(134373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [37,49,35],⟨129,false,(586137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,4))) [51,32,0],⟨34,false,(6147/12500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [57,7,59],⟨49,true,(398869/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,58],⟨127,true,(310977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,54],⟨129,true,(16703/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [68,0,53,49,38],⟨17,true,(84553/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,70,16,0,32],⟨147,true,(29897/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,9⟩)) [24,49,11,63,65],⟨26,true,(103697/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,67,24,0,69,6,36],⟨169,true,(9431/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,68,26,49,7,9,38],⟨37,true,(113401/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,68,28,49,7,11,38],⟨67,true,(11611/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,71,72,7,11,33],⟨246,true,(185981/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,67,74,17,70,27,32],⟨479,true,(25473/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,69,75,64,23,37],⟨167,true,(16463/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,77,61,19,0,25,38],⟨79,true,(109379/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [69,37,49],⟨19,true,(148621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [77,7,79],⟨49,true,(8273/20000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,78],⟨127,true,(39713/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,73],⟨129,true,(5264/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [82,0,71,49,38],⟨17,true,(86271/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,84,16,0,32],⟨147,true,(120527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [76,49,11,61,38],⟨26,true,(105863/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,81,24,0,83,6,36],⟨169,true,(152759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,82,26,49,7,9,38],⟨37,true,(114267/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,82,28,49,7,11,38],⟨67,true,(116821/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,85,86,7,11,33],⟨246,true,(187341/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,81,88,17,84,27,32],⟨479,true,(26091/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,83,89,80,23,37],⟨167,true,(66929/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,91,61,19,0,25,38],⟨79,true,(220709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [83,37,49],⟨19,true,(151457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [91,7,93],⟨49,true,(418073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,92],⟨127,true,(159929/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,87],⟨129,true,(338759/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [96,0,85,49,38],⟨17,true,(86881/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,98,16,0,32],⟨147,true,(6043/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [90,49,11,61,38],⟨26,true,(133/625)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,95,24,0,97,6,36],⟨169,true,(9589/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,96,26,49,7,9,38],⟨37,true,(7159/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,96,28,49,7,11,38],⟨67,true,(117049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,99,100,7,11,33],⟨246,true,(93861/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,95,102,17,98,27,32],⟨479,true,(26287/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,97,103,94,23,37],⟨167,true,(134493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,105,61,19,0,25,38],⟨79,true,(13833/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [97,37,49],⟨19,true,(3833/25000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [105,7,107],⟨49,true,(104869/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,106],⟨127,true,(320493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,101],⟨129,true,(10607/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [110,0,99,49,38],⟨17,true,(5442/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,112,16,0,32],⟨147,true,(24193/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [104,49,11,61,38],⟨26,true,(2131/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,109,24,0,111,6,36],⟨169,true,(153643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,110,26,49,7,9,38],⟨37,true,(229251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,110,28,49,7,11,38],⟨67,true,(29279/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,113,114,7,11,33],⟨246,true,(187833/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,109,116,17,112,27,32],⟨479,true,(21079/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,111,117,108,23,37],⟨167,true,(33701/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,119,61,19,0,25,38],⟨79,true,(221523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [111,37,49],⟨19,true,(30797/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [119,7,121],⟨49,true,(209959/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,120],⟨127,true,(80201/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,115],⟨129,true,(339643/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [124,0,113,49,38],⟨17,true,(43577/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,126,16,0,32],⟨147,true,(12101/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [118,49,11,61,38],⟨26,true,(53297/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,123,24,0,125,6,36],⟨169,true,(9607/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,124,26,49,7,9,38],⟨37,true,(229331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,124,28,49,7,11,38],⟨67,true,(117149/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,127,128,7,11,33],⟨246,true,(187871/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,123,130,17,126,27,32],⟨479,true,(26371/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,125,131,122,23,37],⟨167,true,(134917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,133,61,19,0,25,38],⟨79,true,(221593/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [125,37,49],⟨19,true,(38551/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [133,7,135],⟨49,true,(420077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,134],⟨127,true,(320917/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,129],⟨129,true,(5308/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [138,0,127,49,38],⟨17,true,(348741/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,140,16,0,32],⟨147,true,(121027/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [132,49,11,61,38],⟨26,true,(106609/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,137,24,0,139,6,36],⟨169,true,(153737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,138,26,49,7,9,38],⟨37,true,(2867/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,138,28,49,7,11,38],⟨67,true,(117161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,141,142,7,11,33],⟨246,true,(37577/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,137,144,17,140,27,32],⟨479,true,(52759/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,139,145,136,23,37],⟨167,true,(67477/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,147,61,19,0,25,38],⟨79,true,(11081/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [139,37,49],⟨19,true,(154273/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [147,7,149],⟨49,true,(210069/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,148],⟨127,true,(160477/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,143],⟨129,true,(339737/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [152,0,141,49,38],⟨17,true,(21799/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,154,16,0,32],⟨147,true,(15129/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [146,49,11,61,38],⟨26,true,(213229/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,151,24,0,153,6,36],⟨169,true,(76873/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,152,26,49,7,9,38],⟨37,true,(22937/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,152,28,49,7,11,38],⟨67,true,(23433/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,155,156,7,11,33],⟨246,true,(18789/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,151,158,17,154,27,32],⟨479,true,(10553/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,153,159,150,23,37],⟨167,true,(67483/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,161,61,19,0,25,38],⟨79,true,(221629/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [153,37,49],⟨19,true,(77149/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [161,7,163],⟨49,true,(420159/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,162],⟨127,true,(160483/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,157],⟨129,true,(169873/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [166,0,155,49,38],⟨17,true,(348797/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,168,16,0,32],⟨147,true,(60517/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [9,17,167,15,38],⟨139,true,(119841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [160,49,11,61,38],⟨26,true,(213233/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,165,24,0,167,6,36],⟨169,true,(153749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,166,26,49,7,9,38],⟨37,true,(229373/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,166,28,49,7,11,38],⟨67,true,(58583/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 6 0 1 4 7)) [0,23,169,171,7,11,33],⟨246,true,(187891/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 7 0 1 2 3)) [49,26,9,7,60,169,32],⟨247,true,(27081/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,165,173,17,168,27,32],⟨479,true,(52767/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,167,174,164,23,37],⟨167,true,(13497/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,177,61,19,0,25,38],⟨79,true,(3463/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [167,37,49],⟨19,true,(154307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [177,7,179],⟨49,true,(210083/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,178],⟨127,true,(32097/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,172],⟨129,true,(339749/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,4,7,9))) [176,25,177],⟨249,true,(207591/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [182,0,169,49,38],⟨17,true,(174401/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,7⟩)) [15,185,16,0,32],⟨147,true,(24207/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,6⟩)) [175,49,11,61,38],⟨26,true,(106617/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [9,7,16,61,182,5,50],⟨237,true,(31393/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 6 9)) [11,181,24,0,183,6,36],⟨169,true,(123/800)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [5,182,26,49,7,9,38],⟨37,true,(114687/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 7 1 2 4 9)) [184,16,17,188,183,26,38],⟨379,true,(106391/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 3 7)) [16,181,190,17,185,27,32],⟨479,true,(21107/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,183,174,180,23,37],⟨167,true,(134971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [9,28,20,193,15,23,38],⟨367,true,(3269/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 0 1 2 4)) [49,192,61,19,0,25,38],⟨79,true,(221633/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [182,49,33],⟨27,true,(488073/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [183,37,49],⟨19,true,(15431/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,7,9))) [192,7,195],⟨49,true,(52521/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,193],⟨127,true,(320971/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,9))) [24,11,189],⟨129,true,(1359/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [28,186,193],⟨146,true,(174503/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,7,9))) [188,25,191],⟨239,true,(90107/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (4,6,7,9))) [192,28,30],⟨469,true,(58307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,5,7⟩)) [196,1,49,8,33],⟨25,true,(104321/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,6⟩)) [11,0,201,49,38],⟨16,true,(87201/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,4,7⟩)) [199,0,186,49,38],⟨17,true,(87201/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 0 1 2 9)) [49,30,200,174,197,23,37],⟨167,true,(33743/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [200,49,35],⟨29,true,(158263/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,9))) [200,37,49],⟨19,true,(154311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [23,11,207],⟨127,true,(80243/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [194,16,207],⟨136,true,(16629/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 6 7)) [6,210,28,49,7,11,38],⟨67,true,(117167/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,7))) [210,49,33],⟨27,true,(19523/40000)⟩⟩]

def recordsRootmppmmmpm : Array Endpoint := recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 174

private theorem areaRootmppmmmpmSlice0 :
    runArea tableRootmppmmmpm (seedRecords seedsRootmppmmmpm) ((stepsRootmppmmmpm.drop 0).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 20) := by decide +kernel

private theorem areaRootmppmmmpmSlice1 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 20) ((stepsRootmppmmmpm.drop 20).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 40) := by decide +kernel

private theorem areaRootmppmmmpmSlice2 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 40) ((stepsRootmppmmmpm.drop 40).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 60) := by decide +kernel

private theorem areaRootmppmmmpmSlice3 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 60) ((stepsRootmppmmmpm.drop 60).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 80) := by decide +kernel

private theorem areaRootmppmmmpmSlice4 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 80) ((stepsRootmppmmmpm.drop 80).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 100) := by decide +kernel

private theorem areaRootmppmmmpmSlice5 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 100) ((stepsRootmppmmmpm.drop 100).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 120) := by decide +kernel

private theorem areaRootmppmmmpmSlice6 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 120) ((stepsRootmppmmmpm.drop 120).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 140) := by decide +kernel

private theorem areaRootmppmmmpmSlice7 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 140) ((stepsRootmppmmmpm.drop 140).take 20) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 160) := by decide +kernel

private theorem areaRootmppmmmpmSlice8 :
    runArea tableRootmppmmmpm (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 160) ((stepsRootmppmmmpm.drop 160).take 14) =
      some (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 174) := by decide +kernel

theorem recordsRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : RecordsHold A recordsRootmppmmmpm := by
  have hsigns := signsRootmppmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmmpm_sound S hp) records_empty seedsRootmppmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 20) :=
    S.run_area hsigns hbase areaRootmppmmmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 40) :=
    S.run_area hsigns h0 areaRootmppmmmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 60) :=
    S.run_area hsigns h1 areaRootmppmmmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 80) :=
    S.run_area hsigns h2 areaRootmppmmmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 100) :=
    S.run_area hsigns h3 areaRootmppmmmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 120) :=
    S.run_area hsigns h4 areaRootmppmmmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 140) :=
    S.run_area hsigns h5 areaRootmppmmmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 160) :=
    S.run_area hsigns h6 areaRootmppmmmpmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootmppmmmpm stepsRootmppmmmpm 174) :=
    S.run_area hsigns h7 areaRootmppmmmpmSlice8
  exact h8

def factorsRootmppmmmpm : List PhysicalFactor := [
   ⟨.endpoint (0,3,4) true 66,[((-6353/12500),[]),(1,[2,3])]⟩,
   ⟨.endpoint (0,1,5) false 40,[((340897/1000000),[]),((-1),[0,4])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 21,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 202,[((-90107/200000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) true 25,[((-93/1000),[]),(1,[1,9]),((-1),[1,13]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,5,7) false 22,[((-279/1000),[]),((-1),[1,5]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (2,6,7) false 23,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 24,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (3,4,7) true 26,[((907/1000),[]),((-1),[2,3]),(1,[2,8]),(1,[3,9]),((-1),[8]),((-1),[9])]⟩,
   ⟨.endpoint (4,6,7) false 28,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,6,9) false 203,[((-58307/200000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[6,13]),(1,[7,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 9,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,7) true 210,[((-80243/250000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,8) true 13,[((-279/1000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,9) true 200,[((-1359/4000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,13])]⟩,
   ⟨.endpoint (1,2,6) true 11,[((-93/1000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 16,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,9) true 170,[((-119841/1000000),[]),((-1),[0]),(1,[0,12]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (1,3,6) false 211,[((-16629/50000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 17,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,9) true 19,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,2,3) true 60,[((-6353/12500),[]),(1,[1,2])]⟩,
   ⟨.endpoint (0,2,4) true 61,[((-19197/31250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,7) true 213,[((-19523/40000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 62,[((-2331/25000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,9) true 208,[((-158263/250000),[]),(1,[1,13])]⟩,
   ⟨.endpoint (0,2,5) true 204,[((-104321/500000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 187,[((-106617/500000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,4,7) true 7,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,4,5) true 41,[((-138909/1000000),[]),(1,[3,5]),((-1),[4])]⟩,
   ⟨.endpoint (0,1,2) false 49,[((-347/500),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,4) false 0,[((-347/500),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 206,[((-87201/250000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 209,[((-154311/1000000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 1,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 205,[((-87201/250000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,7,9) true 195,[((-221633/1000000),[]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (0,5,7) false 8,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 212,[((-117167/1000000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (6,7,9) true 30,[((-93/1000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.relation (.quad (0,4,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (0,2,7,5) [6] false) true,[((-449/1000),[]),(1,[1,9]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.relation (.quad (0,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (1,2,7,9) [6] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,9]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.spread (0,2,7,1) 5 6 0 7 false (1457/250),[((-135501/250000),[]),(1,[0,8]),(1,[1,9]),(1,[4,9]),((-1),[5,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.quadSupport (0,4,9,1) true (.original (.scalar 50)) [5,7] (.standard 1),[((-53103/62500),[0,3]),((53103/62500),[0,12]),((12089/15625),[3,13]),((-12089/15625),[12])]⟩]

def polynomialsRootmppmmmpm : List Polynomial := factorsRootmppmmmpm.map PhysicalFactor.polynomial

theorem factorsRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : ∀ p ∈ polynomialsRootmppmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmmpm_sound S hp) (signsRootmppmmmpm_sound S hp) (recordsRootmppmmmpm_sound S hp)
  decide +kernel

def midRootmppmmmpm : Box := [((528551/1000000),(10997/12500)),((528551/1000000),(879439/1000000)),((132077/250000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(617011/1000000)),((105749/1000000),(599997/1000000)),((134643/500000),(349561/500000)),((37733/200000),(600449/1000000)),((24917/125000),(598909/1000000)),((410691/1000000),(19669/25000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootmppmmmpm : Box := [((407121/500000),(852267/1000000)),((407121/500000),(852267/1000000)),((16447/25000),(852267/1000000)),((407121/500000),(852267/1000000)),((109113/1000000),(71969/200000)),((18679/62500),(599997/1000000)),((204633/500000),(59207/100000)),((167039/500000),(259861/500000)),((237207/500000),(138543/250000)),((665569/1000000),(7593/10000)),((1529/1600),1),((148203/1000000),(14067/40000)),((55703/250000),(14067/40000)),((194383/200000),1)]

def cutsRootmppmmmpm : List Cut := [
   ⟨25,11,true,(53011/500000)⟩,
   ⟨22,1,true,(577703/1000000)⟩,
   ⟨22,2,true,(577913/1000000)⟩,
   ⟨23,1,true,(19197/31250)⟩,
   ⟨26,1,true,(158263/250000)⟩,
   ⟨31,0,true,(789139/1000000)⟩,
   ⟨31,1,true,(788851/1000000)⟩,
   ⟨0,3,true,(577703/1000000)⟩,
   ⟨32,3,true,(788851/1000000)⟩,
   ⟨34,12,true,(175401/1000000)⟩,
   ⟨3,10,true,(920007/1000000)⟩,
   ⟨3,11,false,(27457/62500)⟩,
   ⟨14,11,true,(29549/250000)⟩,
   ⟨12,2,true,(322139/500000)⟩,
   ⟨15,12,true,(195543/1000000)⟩,
   ⟨18,13,true,(843001/1000000)⟩,
   ⟨20,0,false,(172803/200000)⟩,
   ⟨20,12,false,(54799/125000)⟩,
   ⟨20,13,true,(235443/250000)⟩,
   ⟨27,5,true,(59311/250000)⟩,
   ⟨35,4,true,(107637/1000000)⟩,
   ⟨1,4,false,(215993/500000)⟩,
   ⟨28,7,true,(48493/200000)⟩,
   ⟨11,7,false,(143429/250000)⟩,
   ⟨36,6,true,(403701/1000000)⟩,
   ⟨24,9,true,(69373/125000)⟩,
   ⟨33,8,true,(403701/1000000)⟩,
   ⟨13,8,true,(81823/200000)⟩,
   ⟨13,9,true,(18653/31250)⟩,
   ⟨8,6,false,(679501/1000000)⟩,
   ⟨7,6,false,(674779/1000000)⟩,
   ⟨17,9,false,(156089/200000)⟩,
   ⟨29,8,false,(118671/200000)⟩,
   ⟨19,7,false,(542059/1000000)⟩,
   ⟨38,5,true,(53003/200000)⟩,
   ⟨5,12,false,(433781/1000000)⟩,
   ⟨30,4,false,(388753/1000000)⟩,
   ⟨30,5,true,(35043/125000)⟩,
   ⟨43,2,false,(172803/200000)⟩,
   ⟨42,1,false,(172803/200000)⟩,
   ⟨47,8,true,(226043/500000)⟩,
   ⟨2,3,false,(172803/200000)⟩,
   ⟨31,0,true,(401613/500000)⟩,
   ⟨31,1,true,(401613/500000)⟩,
   ⟨32,3,true,(401613/500000)⟩,
   ⟨3,10,true,(937781/1000000)⟩,
   ⟨3,11,false,(12231/31250)⟩,
   ⟨14,11,true,(135683/1000000)⟩,
   ⟨12,2,true,(652349/1000000)⟩,
   ⟨15,12,true,(42263/200000)⟩,
   ⟨20,0,false,(171503/200000)⟩,
   ⟨20,12,false,(12231/31250)⟩,
   ⟨20,13,true,(239747/250000)⟩,
   ⟨35,4,true,(27113/250000)⟩,
   ⟨28,7,true,(123397/500000)⟩,
   ⟨36,6,true,(406761/1000000)⟩,
   ⟨13,9,true,(304737/500000)⟩,
   ⟨8,6,false,(1047/1600)⟩,
   ⟨17,9,false,(192093/250000)⟩,
   ⟨29,8,false,(114177/200000)⟩,
   ⟨29,9,true,(5047/8000)⟩,
   ⟨19,7,false,(529189/1000000)⟩,
   ⟨38,5,true,(282753/1000000)⟩,
   ⟨30,4,false,(189749/500000)⟩,
   ⟨30,5,true,(71573/250000)⟩,
   ⟨43,2,false,(171503/200000)⟩,
   ⟨42,1,false,(171503/200000)⟩,
   ⟨47,8,true,(231677/500000)⟩,
   ⟨2,3,false,(171503/200000)⟩,
   ⟨31,0,true,(161863/200000)⟩,
   ⟨31,1,true,(161863/200000)⟩,
   ⟨32,3,true,(161863/200000)⟩,
   ⟨3,10,true,(947939/1000000)⟩,
   ⟨3,11,false,(1849/5000)⟩,
   ⟨14,11,true,(71347/500000)⟩,
   ⟨12,2,true,(655473/1000000)⟩,
   ⟨15,12,true,(217757/1000000)⟩,
   ⟨20,0,false,(854633/1000000)⟩,
   ⟨20,12,false,(1849/5000)⟩,
   ⟨20,13,true,(96619/100000)⟩,
   ⟨35,4,true,(54409/500000)⟩,
   ⟨28,7,true,(49733/200000)⟩,
   ⟨36,6,true,(408133/1000000)⟩,
   ⟨16,7,true,(269851/1000000)⟩,
   ⟨13,9,true,(635027/1000000)⟩,
   ⟨8,6,false,(126581/200000)⟩,
   ⟨17,9,false,(763279/1000000)⟩,
   ⟨29,8,false,(140381/250000)⟩,
   ⟨29,9,true,(648797/1000000)⟩,
   ⟨19,7,false,(261939/500000)⟩,
   ⟨38,4,false,(375947/1000000)⟩,
   ⟨38,5,true,(291351/1000000)⟩,
   ⟨30,4,false,(187799/500000)⟩,
   ⟨43,2,false,(854633/1000000)⟩,
   ⟨42,1,false,(854633/1000000)⟩,
   ⟨47,8,true,(469233/1000000)⟩,
   ⟨2,3,false,(854633/1000000)⟩,
   ⟨31,0,true,(203011/250000)⟩,
   ⟨31,1,true,(203011/250000)⟩,
   ⟨32,3,true,(203011/250000)⟩,
   ⟨3,10,true,(238061/250000)⟩,
   ⟨3,11,false,(359837/1000000)⟩,
   ⟨14,11,true,(145763/1000000)⟩,
   ⟨12,2,true,(656819/1000000)⟩,
   ⟨15,12,true,(110287/500000)⟩,
   ⟨20,0,false,(426663/500000)⟩,
   ⟨20,12,false,(359837/1000000)⟩,
   ⟨20,13,true,(242343/250000)⟩,
   ⟨35,4,true,(21797/200000)⟩,
   ⟨36,6,true,(204379/500000)⟩,
   ⟨16,7,true,(9177/31250)⟩,
   ⟨8,6,false,(61633/100000)⟩,
   ⟨17,9,false,(38053/50000)⟩,
   ⟨29,8,false,(557427/1000000)⟩,
   ⟨29,9,true,(82233/125000)⟩,
   ⟨19,7,false,(32597/62500)⟩,
   ⟨6,4,false,(187131/500000)⟩,
   ⟨38,4,false,(367029/1000000)⟩,
   ⟨38,5,true,(295459/1000000)⟩,
   ⟨43,2,false,(426663/500000)⟩,
   ⟨42,1,false,(426663/500000)⟩,
   ⟨47,8,true,(94411/200000)⟩,
   ⟨2,3,false,(426663/500000)⟩,
   ⟨31,0,true,(101661/125000)⟩,
   ⟨31,1,true,(101661/125000)⟩,
   ⟨32,3,true,(101661/125000)⟩,
   ⟨3,10,true,(477083/500000)⟩,
   ⟨3,11,false,(355233/1000000)⟩,
   ⟨14,11,true,(36787/250000)⟩,
   ⟨12,2,true,(328711/500000)⟩,
   ⟨15,12,true,(55461/250000)⟩,
   ⟨20,0,false,(106591/125000)⟩,
   ⟨20,12,false,(355233/1000000)⟩,
   ⟨20,13,true,(970813/1000000)⟩,
   ⟨35,4,true,(109061/1000000)⟩,
   ⟨36,6,true,(102261/250000)⟩,
   ⟨16,7,true,(77827/250000)⟩,
   ⟨8,6,false,(302633/500000)⟩,
   ⟨17,9,false,(380031/500000)⟩,
   ⟨29,8,false,(555581/1000000)⟩,
   ⟨29,9,true,(662179/1000000)⟩,
   ⟨19,7,false,(52051/100000)⟩,
   ⟨38,4,false,(90741/250000)⟩,
   ⟨38,5,true,(148689/500000)⟩,
   ⟨43,2,false,(106591/125000)⟩,
   ⟨42,1,false,(106591/125000)⟩,
   ⟨47,8,true,(23669/50000)⟩,
   ⟨2,3,false,(106591/125000)⟩,
   ⟨31,0,true,(406929/500000)⟩,
   ⟨31,1,true,(406929/500000)⟩,
   ⟨32,3,true,(406929/500000)⟩,
   ⟨3,10,true,(5969/6250)⟩,
   ⟨3,11,false,(35311/100000)⟩,
   ⟨14,11,true,(147779/1000000)⟩,
   ⟨12,2,true,(20553/31250)⟩,
   ⟨15,12,true,(222423/1000000)⟩,
   ⟨20,0,false,(852453/1000000)⟩,
   ⟨20,12,false,(35311/100000)⟩,
   ⟨20,13,true,(60717/62500)⟩,
   ⟨35,4,true,(13637/125000)⟩,
   ⟨36,6,true,(51147/125000)⟩,
   ⟨16,7,true,(161431/500000)⟩,
   ⟨8,6,false,(598421/1000000)⟩,
   ⟨17,9,false,(379803/500000)⟩,
   ⟨29,8,false,(277369/500000)⟩,
   ⟨29,9,true,(664197/1000000)⟩,
   ⟨19,7,false,(260019/500000)⟩,
   ⟨38,4,false,(3611/10000)⟩,
   ⟨38,5,true,(298269/1000000)⟩,
   ⟨43,2,false,(852453/1000000)⟩,
   ⟨42,1,false,(852453/1000000)⟩,
   ⟨47,8,true,(118499/250000)⟩,
   ⟨2,3,false,(852453/1000000)⟩,
   ⟨31,0,true,(814121/1000000)⟩,
   ⟨31,1,true,(814121/1000000)⟩,
   ⟨32,3,true,(814121/1000000)⟩,
   ⟨3,10,true,(955441/1000000)⟩,
   ⟨3,11,false,(5502/15625)⟩,
   ⟨14,11,true,(148069/1000000)⟩,
   ⟨12,2,true,(328911/500000)⟩,
   ⟨15,12,true,(22269/100000)⟩,
   ⟨20,0,false,(426163/500000)⟩,
   ⟨20,12,false,(5502/15625)⟩,
   ⟨20,13,true,(38871/40000)⟩,
   ⟨35,4,true,(109113/1000000)⟩,
   ⟨36,6,true,(409237/1000000)⟩,
   ⟨16,7,true,(329933/1000000)⟩,
   ⟨8,6,false,(29719/50000)⟩,
   ⟨17,9,false,(759397/1000000)⟩,
   ⟨29,8,false,(554351/1000000)⟩,
   ⟨29,9,true,(332567/500000)⟩,
   ⟨19,7,false,(259911/500000)⟩,
   ⟨38,4,false,(180121/500000)⟩,
   ⟨38,5,true,(149341/500000)⟩,
   ⟨43,2,false,(426163/500000)⟩,
   ⟨42,1,false,(426163/500000)⟩,
   ⟨47,8,true,(237141/500000)⟩,
   ⟨2,3,false,(426163/500000)⟩,
   ⟨31,0,true,(407121/500000)⟩,
   ⟨31,1,true,(407121/500000)⟩,
   ⟨32,3,true,(407121/500000)⟩,
   ⟨3,10,true,(1529/1600)⟩,
   ⟨3,11,false,(14067/40000)⟩,
   ⟨14,11,true,(148203/1000000)⟩,
   ⟨12,2,true,(16447/25000)⟩,
   ⟨15,12,true,(55703/250000)⟩,
   ⟨20,0,false,(852267/1000000)⟩,
   ⟨20,12,false,(14067/40000)⟩,
   ⟨20,13,true,(194383/200000)⟩,
   ⟨36,6,true,(204633/500000)⟩,
   ⟨16,7,true,(167039/500000)⟩,
   ⟨8,6,false,(59207/100000)⟩,
   ⟨17,9,false,(7593/10000)⟩,
   ⟨29,8,false,(138543/250000)⟩,
   ⟨29,9,true,(665569/1000000)⟩,
   ⟨19,7,false,(259861/500000)⟩,
   ⟨38,4,false,(71969/200000)⟩,
   ⟨38,5,true,(18679/62500)⟩,
   ⟨43,2,false,(852267/1000000)⟩,
   ⟨42,1,false,(852267/1000000)⟩,
   ⟨47,8,true,(237207/500000)⟩,
   ⟨2,3,false,(852267/1000000)⟩]

theorem midRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : midRootmppmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : boxRootmppmmmpm.Holds x := by
  have hb := midRootmppmmmpm_sound S hp
  have hf := factorsRootmppmmmpm_sound S hp
  have b0 : Box.Holds [((789139/1000000),(172803/200000)),((788851/1000000),(879439/1000000)),((322139/500000),(879759/1000000)),((788851/1000000),(10993/12500)),((107637/1000000),(215993/500000)),((59311/250000),(599997/1000000)),((403701/1000000),(674779/1000000)),((48493/200000),(143429/250000)),((81823/200000),(598909/1000000)),((18653/31250),(156089/200000)),((920007/1000000),1),((29549/250000),(27457/62500)),((195543/1000000),(54799/125000)),((235443/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmmpm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((401613/500000),(171503/200000)),((401613/500000),(172803/200000)),((652349/1000000),(172803/200000)),((401613/500000),(172803/200000)),((27113/250000),(189749/500000)),((282753/1000000),(599997/1000000)),((406761/1000000),(1047/1600)),((123397/500000),(529189/1000000)),((226043/500000),(114177/200000)),((5047/8000),(192093/250000)),((937781/1000000),1),((135683/1000000),(12231/31250)),((42263/200000),(12231/31250)),((239747/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmmmpm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((161863/200000),(854633/1000000)),((161863/200000),(854633/1000000)),((655473/1000000),(854633/1000000)),((161863/200000),(171503/200000)),((54409/500000),(187799/500000)),((291351/1000000),(599997/1000000)),((408133/1000000),(126581/200000)),((269851/1000000),(261939/500000)),((469233/1000000),(140381/250000)),((648797/1000000),(763279/1000000)),((947939/1000000),1),((71347/500000),(1849/5000)),((217757/1000000),(1849/5000)),((96619/100000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmmmpm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((101661/125000),(426663/500000)),((101661/125000),(426663/500000)),((656819/1000000),(426663/500000)),((101661/125000),(426663/500000)),((21797/200000),(367029/1000000)),((295459/1000000),(599997/1000000)),((204379/500000),(61633/100000)),((9177/31250),(32597/62500)),((94411/200000),(557427/1000000)),((82233/125000),(38053/50000)),((477083/500000),1),((145763/1000000),(355233/1000000)),((110287/500000),(359837/1000000)),((242343/250000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootmppmmmpm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((406929/500000),(852453/1000000)),((406929/500000),(106591/125000)),((20553/31250),(106591/125000)),((406929/500000),(106591/125000)),((13637/125000),(90741/250000)),((148689/500000),(599997/1000000)),((102261/250000),(302633/500000)),((77827/250000),(52051/100000)),((23669/50000),(555581/1000000)),((662179/1000000),(380031/500000)),((5969/6250),1),((147779/1000000),(35311/100000)),((222423/1000000),(35311/100000)),((60717/62500),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootmppmmmpm.drop 128).take 32) (by decide +kernel)
  have b5 : Box.Holds [((814121/1000000),(426163/500000)),((814121/1000000),(852453/1000000)),((328911/500000),(852453/1000000)),((814121/1000000),(852453/1000000)),((109113/1000000),(3611/10000)),((298269/1000000),(599997/1000000)),((409237/1000000),(29719/50000)),((329933/1000000),(259911/500000)),((118499/250000),(554351/1000000)),((332567/500000),(759397/1000000)),((955441/1000000),1),((148069/1000000),(5502/15625)),((22269/100000),(5502/15625)),((38871/40000),1)] x :=
    refineBox_sound b4 hf (cs := (cutsRootmppmmmpm.drop 160).take 32) (by decide +kernel)
  have b6 : Box.Holds [((407121/500000),(852267/1000000)),((407121/500000),(852267/1000000)),((16447/25000),(852267/1000000)),((407121/500000),(852267/1000000)),((109113/1000000),(71969/200000)),((18679/62500),(599997/1000000)),((204633/500000),(59207/100000)),((167039/500000),(259861/500000)),((237207/500000),(138543/250000)),((665569/1000000),(7593/10000)),((1529/1600),1),((148203/1000000),(14067/40000)),((55703/250000),(14067/40000)),((194383/200000),1)] x :=
    refineBox_sound b5 hf (cs := (cutsRootmppmmmpm.drop 192).take 30) (by decide +kernel)
  exact b6

def combinationRootmppmmmpm : Combination := ⟨[.coordinate 3 false,.physical 42,.coordinate 0 true,.coordinate 7 true,.physical 41,.coordinate 8 true,.physical 43,.coordinate 12 true,.coordinate 0 false,.coordinate 1 false,.coordinate 13 false,.coordinate 9 false,.coordinate 8 false,.coordinate 12 false,.coordinate 1 true,.coordinate 13 true,.coordinate 2 false,.coordinate 7 false,.coordinate 2 true,.coordinate 3 true,.coordinate 6 true,.coordinate 9 true,.coordinate 6 false,.physical 31,.physical 4,.physical 20,.physical 16,.physical 9,.physical 21,.physical 39,.physical 8,.physical 10,.physical 17,.physical 29,.physical 5,.physical 37,.physical 40,.physical 48,.physical 44,.physical 49,.physical 45,.physical 46,.physical 2],
   [(6,[0,1]),
    (10,[2,3,4]),
    (4,[2,5,6]),
    (14,[2,7,8]),
    (10,[0,2,8]),
    (5,[2,4,8]),
    (3,[0,2,9]),
    (11,[2,9,10]),
    (3,[2,4,9]),
    (2,[0,2,11]),
    (5,[0,2,10]),
    (5,[2,4,12]),
    (10,[2,4,11]),
    (5,[2,6,13]),
    (4,[3,4,14]),
    (3,[5,6,14]),
    (3,[10,14,15]),
    (1,[4,14,15]),
    (5,[4,14,16]),
    (3,[11,14,17]),
    (2,[6,11,14]),
    (5,[0,9,18]),
    (2,[10,12,18]),
    (10,[5,6,19]),
    (13,[10,15,19]),
    (10,[0,9,20]),
    (95,[11,13,20]),
    (6,[10,11,20]),
    (6,[10,13,20]),
    (10,[3,9,12]),
    (5,[3,9,10]),
    (20,[0,3,12]),
    (3,[0,3,10]),
    (2,[1,3,13]),
    (14,[5,5,6]),
    (16,[5,7,17]),
    (42,[0,5,8]),
    (5,[1,5,8]),
    (23,[5,10,12]),
    (21,[5,6,13]),
    (29,[4,15,21]),
    (10,[0,9,21]),
    (6,[1,9,21]),
    (7,[0,0,21]),
    (6,[7,7,17]),
    (73,[0,7,17]),
    (11,[1,7,17]),
    (5,[0,4,15]),
    (19,[10,15,22]),
    (6,[4,15,22]),
    (16,[1,15,22]),
    (26,[4,15,17]),
    (6,[8,9,13]),
    (4,[0,8,13]),
    (35,[8,12,12]),
    (1,[0,9,17]),
    (10,[9,11,22]),
    (1,[9,10,13]),
    (1,[6,9,10]),
    (12,[0,13,16]),
    (1,[10,13,16]),
    (18,[0,0,17]),
    (43,[0,11,22]),
    (10,[0,1,22]),
    (3,[0,1,17]),
    (7,[0,11,12]),
    (34,[0,10,12]),
    (22,[0,11,13]),
    (6,[0,10,11]),
    (2,[0,1,10]),
    (23,[10,12,22]),
    (56,[12,13,17]),
    (6,[11,13,17]),
    (3,[4,11,17]),
    (19,[10,13,17]),
    (23,[11,12,13]),
    (5,[10,12,13]),
    (3,[1,10,12]),
    (5,[6,11,13]),
    (3,[4,11,13]),
    (5,[4,6,13]),
    (5,[6,23]),
    (3,[4,23]),
    (1,[10,24]),
    (10,[4,24]),
    (5,[1,24]),
    (7,[14,25]),
    (21,[20,25]),
    (6,[3,25]),
    (7,[5,25]),
    (13,[15,25]),
    (29,[26]),
    (11,[19,26]),
    (23,[15,26]),
    (21,[13,26]),
    (16,[27]),
    (35,[5,27]),
    (7,[13,27]),
    (12,[10,28]),
    (4,[1,28]),
    (1,[8,29]),
    (5,[0,29]),
    (22,[30]),
    (10,[2,30]),
    (4,[14,30]),
    (6,[21,30]),
    (1,[7,30]),
    (2,[15,30]),
    (10,[31]),
    (100,[7,31]),
    (35,[15,31]),
    (12,[8,31]),
    (15,[0,31]),
    (23,[12,31]),
    (9,[32]),
    (4,[2,32]),
    (3,[14,32]),
    (45,[19,32]),
    (3,[15,32]),
    (21,[12,32]),
    (14,[13,32]),
    (8,[19,33]),
    (3,[3,33]),
    (5,[12,33]),
    (40,[13,33]),
    (2,[6,34]),
    (5,[10,35]),
    (3,[6,35]),
    (28,[36]),
    (7,[14,36]),
    (27,[19,36]),
    (5,[7,36]),
    (18,[15,36]),
    (4,[8,36]),
    (23,[12,36]),
    (17,[10,37]),
    (5,[4,37]),
    (8,[1,37]),
    (2,[4,38]),
    (18,[1,39]),
    (17,[10,40]),
    (5,[4,40]),
    (8,[1,40]),
    (3,[4,41]),
    (9,[15,42])]⟩

theorem terminalRootmppmmmpm_checked : combinationRootmppmmmpm.check polynomialsRootmppmmmpm boxRootmppmmmpm = true := by decide +kernel

theorem caseRootmppmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootmppmmmpm) : False :=
  Combination.false_of_check (boxRootmppmmmpm_sound S hp) (factorsRootmppmmmpm_sound S hp) terminalRootmppmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
