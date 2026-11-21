module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootmppmmmp. -/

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

def pathRootmppmmmp : List SFact := [Bracket.fact (2,6,9) false,Bracket.fact (1,6,8) true,Bracket.fact (5,7,9) true,Bracket.fact (2,6,7) false,Bracket.fact (4,6,7) false,Bracket.fact (1,3,7) false,Bracket.fact (0,4,7) true]

def inputRootmppmmmp : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : inputRootmppmmmp.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootmppmmmp : List SignStep := [
   .extreme 3 4 true ⟨(0,2,7),[],4,Bracket.fact (2,7,4) false⟩,
   .extreme 2 8 true ⟨(1,4,6),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (6,9,8) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 4 9 true ⟨(2,3,6),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 3 4 true ⟨(2,7,8),[],4,Bracket.fact (7,8,4) true⟩,
   .extreme 0 2 true ⟨(3,4,7),[],0,Bracket.fact (7,3,0) false⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (3,6,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 0 2 true ⟨(4,6,7),[],2,Bracket.fact (4,6,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .plucker ⟨6,0,1,2,7⟩ (Bracket.fact (6,1,7) false),
   .plucker ⟨6,1,3,4,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨6,1,3,7,8⟩ (Bracket.fact (6,7,8) false)]

def tableRootmppmmmp : List SFact := conclusions (initial ++ pathRootmppmmmp) traceRootmppmmmp

theorem signsRootmppmmmp_checked :
    replaySigns inputRootmppmmmp (initial ++ pathRootmppmmmp) traceRootmppmmmp = some tableRootmppmmmp := by decide +kernel

theorem signsRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : AllHold (SFact.Holds V) tableRootmppmmmp :=
  S.stage_signs hp (inputRootmppmmmp_sound S hp) signsRootmppmmmp_checked

def seedsRootmppmmmp : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,7) true [6],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(195391/1000000)),
   (.cost (0,4,7) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.cost (1,2,4) true [6,7],(347/500)),
   (.cost (1,2,6) true [],(93/1000)),
   (.cost (1,2,7) true [6],(279/1000)),
   (.floor (1,3,4) true,(103/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,8) true [],(93/1000)),
   (.floor (2,3,4) true,(103/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,6,7) false [],(93/1000)),
   (.cost (2,6,9) false [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cap (0,1,4) false .box,(804609/1000000)),
   (.cap (1,2,3) true .box,(897/1000)),
   (.cap (1,2,4) true .box,(897/1000))]

def ancestorsRootmppmmmp : Array Endpoint := #[
   ]

theorem seedsRootmppmmmp_checked :
    (seedsRootmppmmmp.all (fun (b,v) => b.check inputRootmppmmmp tableRootmppmmmp ancestorsRootmppmmmp v)) = true := by decide +kernel

def stepsRootmppmmmp : List AreaStep := [
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,1,16,0,26],⟨17,true,(18079/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,7⟩)) [12,16,14,15,26],⟨147,true,(103989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 2 3 7)) [11,9,16,4,14,8,25],⟨237,true,(47741/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,0,9,11,27],⟨37,true,(161653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 7 1 2 3 4)) [11,24,19,17,15,21,27],⟨367,true,(93311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,31,28],⟨13,true,(79857/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,28],⟨14,true,(341621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,3,7))) [30,26,16],⟨127,false,(153259/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [32,16,17],⟨136,true,(279311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,7))) [24,29,17],⟨146,true,(289989/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [34],⟨12,true,(341621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [11],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [12],⟨234,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,33,16,38,26],⟨17,true,(159611/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,38,13,6,35],⟨26,true,(1883/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,38,9,11,27],⟨37,true,(33629/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,43,41],⟨13,true,(105189/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,41],⟨14,true,(1783/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,42,10],⟨27,true,(5603/20000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [45],⟨12,true,(1783/5000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,44,16,47,26],⟨17,true,(83921/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,47,13,46,35],⟨26,true,(96597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,47,9,11,27],⟨37,true,(84849/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,50,48],⟨13,true,(21527/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,48],⟨14,true,(364831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,49,10],⟨27,true,(282597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [52],⟨12,true,(364831/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,51,16,54,26],⟨17,true,(171739/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,54,13,53,35],⟨26,true,(98217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,54,9,11,27],⟨37,true,(21319/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,57,55],⟨13,true,(435291/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,55],⟨14,true,(46091/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,56,10],⟨27,true,(284217/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [59],⟨12,true,(46091/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,58,16,61,26],⟨17,true,(8681/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,61,13,60,35],⟨26,true,(49527/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,61,9,11,27],⟨37,true,(42739/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,64,62],⟨13,true,(54697/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,62],⟨14,true,(370609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,63,10],⟨27,true,(142527/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [66],⟨12,true,(370609/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,65,16,68,26],⟨17,true,(87263/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,68,13,67,35],⟨26,true,(49733/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,68,9,11,27],⟨37,true,(171151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,71,69],⟨13,true,(438677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,69],⟨14,true,(74303/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,70,10],⟨27,true,(142733/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [73],⟨12,true,(74303/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,72,16,75,26],⟨17,true,(87481/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,75,13,74,35],⟨26,true,(49833/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,75,9,11,27],⟨37,true,(34249/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,78,76],⟨13,true,(439207/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,76],⟨14,true,(371951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,77,10],⟨27,true,(142833/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [80],⟨12,true,(371951/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,79,16,82,26],⟨17,true,(175173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,82,13,81,35],⟨26,true,(99763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,82,9,11,27],⟨37,true,(17129/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,85,83],⟨13,true,(439463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,83],⟨14,true,(186081/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,84,10],⟨27,true,(285763/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [87],⟨12,true,(186081/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,86,16,89,26],⟨17,true,(87637/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,89,13,88,35],⟨26,true,(99809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,89,9,11,27],⟨37,true,(10707/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,92,90],⟨13,true,(219793/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,90],⟨14,true,(372263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,91,10],⟨27,true,(285809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [94],⟨12,true,(372263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,93,16,96,26],⟨17,true,(175323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,96,13,95,35],⟨26,true,(12479/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,96,9,11,27],⟨37,true,(85661/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,99,97],⟨13,true,(87929/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,97],⟨14,true,(46539/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,98,10],⟨27,true,(35729/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [101],⟨12,true,(46539/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,100,16,103,26],⟨17,true,(87673/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,103,13,102,35],⟨26,true,(99843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,103,9,11,27],⟨37,true,(171327/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,106,104],⟨13,true,(439673/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,104],⟨14,true,(74467/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,105,10],⟨27,true,(285843/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [108],⟨12,true,(74467/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,107,16,110,26],⟨17,true,(175357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,110,13,109,35],⟨26,true,(12481/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,110,9,11,27],⟨37,true,(17133/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,113,111],⟨13,true,(439687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,111],⟨14,true,(186173/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,112,10],⟨27,true,(35731/125000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [115],⟨12,true,(186173/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,114,16,117,26],⟨17,true,(175363/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,117,13,116,35],⟨26,true,(1997/20000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,117,9,11,27],⟨37,true,(171331/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,120,118],⟨13,true,(219847/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,118],⟨14,true,(5818/15625)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,119,10],⟨27,true,(5717/20000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [122],⟨12,true,(5818/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,121,16,124,26],⟨17,true,(87683/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,124,13,123,35],⟨26,true,(99851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 3 4 7)) [8,14,23,124,9,11,27],⟨37,true,(42833/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,127,125],⟨13,true,(219849/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,125],⟨14,true,(74471/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,126,10],⟨27,true,(285851/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [129],⟨12,true,(74471/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,128,16,131,26],⟨17,true,(175367/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,6,7⟩)) [21,131,13,130,35],⟨26,true,(24963/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,7))) [16,127,132],⟨13,true,(439699/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,132],⟨14,true,(93089/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,6,7))) [21,133,10],⟨27,true,(71463/250000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [135],⟨12,true,(93089/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [14,134,16,137,26],⟨17,true,(21921/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,7))) [29,9,138],⟨14,true,(372357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [139],⟨12,true,(372357/1000000)⟩⟩]

def recordsRootmppmmmp : Array Endpoint := recordsThrough seedsRootmppmmmp stepsRootmppmmmp 113

theorem recordsRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : RecordsHold A recordsRootmppmmmp := by
  have hsigns := signsRootmppmmmp_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootmppmmmp_sound S hp) records_empty seedsRootmppmmmp_checked
  have h0 : RecordsHold A (recordsThrough seedsRootmppmmmp stepsRootmppmmmp 24) :=
    S.run_area hsigns hbase (ss := (stepsRootmppmmmp.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootmppmmmp stepsRootmppmmmp 48) :=
    S.run_area hsigns h0 (ss := (stepsRootmppmmmp.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootmppmmmp stepsRootmppmmmp 72) :=
    S.run_area hsigns h1 (ss := (stepsRootmppmmmp.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootmppmmmp stepsRootmppmmmp 96) :=
    S.run_area hsigns h2 (ss := (stepsRootmppmmmp.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootmppmmmp stepsRootmppmmmp 113) :=
    S.run_area hsigns h3 (ss := (stepsRootmppmmmp.drop 96).take 17) (by decide +kernel)
  exact h4

def factorsRootmppmmmp : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 40,[((-347/500),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (1,3,4) true 39,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (2,3,8) false 20,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,6,7) false 21,[((-93/1000),[]),((-1),[1,7]),(1,[1,9]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (2,6,9) false 22,[((-93/1000),[]),((-1),[1,7]),(1,[1,13]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (4,6,7) false 24,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,3) true 11,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 12,[((-347/500),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 14,[((-279/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,7) false 16,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,6) false 36,[((-279311/1000000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,6) false 37,[((-289989/1000000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,6,8) true 18,[((-93/1000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,7) true 136,[((-71463/250000),[]),(1,[1,9])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,4,7) true 9,[((-93/1000),[]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (0,1,2) false 140,[((-372357/1000000),[]),(1,[0,1])]⟩,
   ⟨.endpoint (0,1,4) false 139,[((-372357/1000000),[]),(1,[0,3])]⟩,
   ⟨.endpoint (0,1,7) false 138,[((-21921/125000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 2,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩]

def polynomialsRootmppmmmp : List Polynomial := factorsRootmppmmmp.map PhysicalFactor.polynomial

theorem factorsRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : ∀ p ∈ polynomialsRootmppmmmp, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootmppmmmp_sound S hp) (signsRootmppmmmp_sound S hp) (recordsRootmppmmmp_sound S hp)
  decide +kernel

def midRootmppmmmp : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootmppmmmp : Box := [((528551/1000000),(10997/12500)),((528551/1000000),(879439/1000000)),((132077/250000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(349561/500000)),((87097/500000),(600449/1000000)),((24917/125000),(598909/1000000)),((410691/1000000),(19669/25000)),((690873/1000000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)]

def cutsRootmppmmmp : List Cut := [
   ⟨14,11,true,(105749/1000000)⟩,
   ⟨17,1,true,(26453/62500)⟩,
   ⟨18,3,true,(26453/62500)⟩,
   ⟨20,12,true,(10571/100000)⟩,
   ⟨6,2,true,(110217/250000)⟩,
   ⟨7,3,true,(131169/250000)⟩,
   ⟨1,2,true,(32857/62500)⟩,
   ⟨15,5,true,(105749/1000000)⟩,
   ⟨21,4,true,(10571/100000)⟩,
   ⟨11,7,false,(378729/500000)⟩,
   ⟨13,9,true,(325039/1000000)⟩,
   ⟨19,8,true,(24917/125000)⟩,
   ⟨4,6,false,(723949/1000000)⟩,
   ⟨12,7,false,(145711/200000)⟩,
   ⟨5,8,false,(741487/1000000)⟩,
   ⟨9,9,false,(19669/25000)⟩,
   ⟨16,8,false,(598909/1000000)⟩,
   ⟨16,9,true,(332411/1000000)⟩,
   ⟨10,7,false,(600449/1000000)⟩,
   ⟨24,0,true,(32857/62500)⟩,
   ⟨22,1,true,(131169/250000)⟩,
   ⟨2,10,true,(687521/1000000)⟩,
   ⟨0,3,true,(5267/10000)⟩,
   ⟨1,2,true,(527073/1000000)⟩,
   ⟨8,9,true,(81457/200000)⟩,
   ⟨3,6,false,(349561/500000)⟩,
   ⟨24,0,true,(527073/1000000)⟩,
   ⟨22,1,true,(5267/10000)⟩,
   ⟨2,10,true,(344651/500000)⟩,
   ⟨0,3,true,(527611/1000000)⟩,
   ⟨1,2,true,(263841/500000)⟩,
   ⟨8,9,true,(4091/10000)⟩,
   ⟨24,0,true,(263841/500000)⟩,
   ⟨22,1,true,(527611/1000000)⟩,
   ⟨2,10,true,(690103/1000000)⟩,
   ⟨0,3,true,(528017/1000000)⟩,
   ⟨1,2,true,(527953/1000000)⟩,
   ⟨8,9,true,(409913/1000000)⟩,
   ⟨24,0,true,(527953/1000000)⟩,
   ⟨22,1,true,(528017/1000000)⟩,
   ⟨23,0,true,(528017/1000000)⟩,
   ⟨2,10,true,(690461/1000000)⟩,
   ⟨0,3,true,(528197/1000000)⟩,
   ⟨7,3,true,(6603/12500)⟩,
   ⟨1,2,true,(528101/1000000)⟩,
   ⟨8,9,true,(205137/500000)⟩,
   ⟨24,0,true,(528101/1000000)⟩,
   ⟨22,1,true,(6603/12500)⟩,
   ⟨23,0,true,(6603/12500)⟩,
   ⟨2,10,true,(690657/1000000)⟩,
   ⟨0,3,true,(105659/200000)⟩,
   ⟨7,3,true,(132097/250000)⟩,
   ⟨1,2,true,(2641/5000)⟩,
   ⟨8,9,true,(51309/125000)⟩,
   ⟨22,1,true,(132097/250000)⟩,
   ⟨23,0,true,(132097/250000)⟩,
   ⟨2,10,true,(690787/1000000)⟩,
   ⟨7,3,true,(264243/500000)⟩,
   ⟨1,2,true,(105653/200000)⟩,
   ⟨8,9,true,(102651/250000)⟩,
   ⟨22,1,true,(264243/500000)⟩,
   ⟨23,0,true,(264243/500000)⟩,
   ⟨2,10,true,(690873/1000000)⟩,
   ⟨7,3,true,(528551/1000000)⟩,
   ⟨1,2,true,(132077/250000)⟩,
   ⟨8,9,true,(410691/1000000)⟩,
   ⟨22,1,true,(528551/1000000)⟩,
   ⟨23,0,true,(528551/1000000)⟩]

theorem midRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : midRootmppmmmp.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootmppmmmp))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootmppmmmp_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootmppmmmp) (by decide +kernel) hp))
  exact b20

theorem boxRootmppmmmp_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootmppmmmp) : boxRootmppmmmp.Holds x := by
  have hb := midRootmppmmmp_sound S hp
  have hf := factorsRootmppmmmp_sound S hp
  have b0 : Box.Holds [((527073/1000000),(10997/12500)),((5267/10000),(879439/1000000)),((263841/500000),(879759/1000000)),((527611/1000000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(349561/500000)),((87097/500000),(600449/1000000)),((24917/125000),(598909/1000000)),((4091/10000),(19669/25000)),((344651/500000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootmppmmmp.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((264243/500000),(10997/12500)),((264243/500000),(879439/1000000)),((105653/200000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(349561/500000)),((87097/500000),(600449/1000000)),((24917/125000),(598909/1000000)),((102651/250000),(19669/25000)),((690873/1000000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootmppmmmp.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((528551/1000000),(10997/12500)),((528551/1000000),(879439/1000000)),((132077/250000),(879759/1000000)),((528551/1000000),(10993/12500)),((10571/100000),(621837/1000000)),((105749/1000000),(304617/500000)),((11593/50000),(349561/500000)),((87097/500000),(600449/1000000)),((24917/125000),(598909/1000000)),((410691/1000000),(19669/25000)),((690873/1000000),1),((105749/1000000),(157181/250000)),((10571/100000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootmppmmmp.drop 64).take 4) (by decide +kernel)
  exact b2

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
