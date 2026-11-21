module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpmmmmmp

/-! Exact signed and affine deductions for rootpmmmmmpm. -/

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

def pathRootpmmmmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) false,Bracket.fact (0,5,7) false,Bracket.fact (1,7,8) false,Bracket.fact (6,7,8) false,Bracket.fact (5,6,8) true,Bracket.fact (1,3,7) false]

def inputRootpmmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(121461/200000)),((33297/200000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(331261/500000)),((317131/1000000),(176047/250000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

theorem inputRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : inputRootpmmmmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpmmmmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpmmmmmpm) (by decide +kernel) hp))) (boxRootpmmmmmp_sound S (scope_sound (earlier := pathRootpmmmmmp) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpmmmmmpm : List SignStep := [
   .box (0,6,9) true (-202702073/15625000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (69314695263/1000000000000),
   .box (3,5,9) false (218129757/10000000000),
   .box (4,5,8) true (73645074449/1000000000000),
   .extreme 2 8 true ⟨(0,1,7),[],8,Bracket.fact (7,0,8) true⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 8 3 true ⟨(1,6,9),[],3,Bracket.fact (6,9,3) false⟩,
   .extreme 8 3 true ⟨(1,7,9),[],3,Bracket.fact (7,9,3) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(2,7,8),[],9,Bracket.fact (7,8,9) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .extreme 2 8 true ⟨(4,7,9),[],8,Bracket.fact (4,7,8) true⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,6) false),
   .plucker ⟨0,1,5,7,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨5,0,6,7,8⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,3,6) false),
   .plucker ⟨5,1,4,6,8⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨6,1,2,5,8⟩ (Bracket.fact (6,1,8) false),
   .plucker ⟨6,1,2,8,9⟩ (Bracket.fact (6,8,9) true),
   .plucker ⟨6,1,3,4,8⟩ (Bracket.fact (6,4,8) false),
   .plucker ⟨6,2,3,5,7⟩ (Bracket.fact (6,3,7) true),
   .plucker ⟨7,0,1,6,8⟩ (Bracket.fact (7,1,6) true),
   .plucker ⟨7,1,2,4,6⟩ (Bracket.fact (7,4,6) false),
   .plucker ⟨7,1,2,6,9⟩ (Bracket.fact (7,6,9) true)]

def tableRootpmmmmmpm : List SFact := conclusions (initial ++ pathRootpmmmmmpm) traceRootpmmmmmpm

theorem signsRootpmmmmmpm_checked :
    replaySigns inputRootpmmmmmpm (initial ++ pathRootpmmmmmpm) traceRootpmmmmmpm = some tableRootpmmmmmpm := by decide +kernel

theorem signsRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : AllHold (SFact.Holds V) tableRootpmmmmmpm :=
  S.stage_signs hp (inputRootpmmmmmpm_sound S hp) signsRootpmmmmmpm_checked

def seedsRootpmmmmmpm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5],(279/1000)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,2,9) true,(43712853429/125000000000)),
   (.cost (0,5,7) false [],(93/1000)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(1183193469/3125000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,2,8) true [6],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.floor (1,3,4) true,(15030046647/125000000000)),
   (.cost (1,3,6) false [7],(279/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,8) false [7],(279/1000)),
   (.cost (1,4,5) false [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,8) false [7],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,6) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,8) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) true [],(93/1000)),
   (.cost (1,6,9) true [7],(279/1000)),
   (.cost (1,7,8) false [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (1,8,9) true [7],(279/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6],(279/1000)),
   (.cost (2,5,6) false [],(93/1000)),
   (.cost (2,5,8) false [6],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,8) false [6],(279/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,5) true [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,9) false [],(93/1000)),
   (.cost (5,6,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,7) false .box,(1935988859/3125000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,6,7) true .box,(135935943967/200000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(219939895383/250000000000)),
   (.cap (1,2,4) true .box,(10992998497/12500000000)),
   (.cap (1,2,5) false .box,(854851877/1600000000)),
   (.cap (1,2,8) true .box,(12006155439/15625000000)),
   (.cap (1,2,9) true .box,(655493076669/1000000000000)),
   (.cap (1,3,8) false .box,(387005143757/500000000000)),
   (.cap (1,6,9) true .box,(559115865671/1000000000000)),
   (.cap (2,3,4) true .box,(155344511157/250000000000)),
   (.cap (2,3,5) true .box,(188257822407/250000000000)),
   (.cap (2,3,7) true .box,(299346323991/500000000000)),
   (.cap (2,7,8) false .box,(70477368063/125000000000)),
   (.cap (3,4,8) true .box,(259869507557/500000000000)),
   (.cap (4,5,6) true .box,(124104995079/200000000000)),
   (.cap (5,8,9) true .box,(383323333411/500000000000))]

def ancestorsRootpmmmmmpm : Array Endpoint := #[
   ]

theorem seedsRootpmmmmmpm_checked :
    (seedsRootpmmmmmpm.all (fun (b,v) => b.check inputRootpmmmmmpm tableRootpmmmmmpm ancestorsRootpmmmmmpm v)) = true := by decide +kernel

def stepsRootpmmmmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [58,3,11],⟨157,false,(433517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,3) 6)) [62,36,18],⟨126,false,(6347/12500)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [66,45,33],⟨127,false,(234747/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [68,33,55],⟨167,false,(93279/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,6,9) 7)) [68,33,30],⟨679,false,(93279/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,3,7) 6)) [71,36,41],⟨367,false,(412693/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (2,7,8) 6)) [72,41,42],⟨678,false,(377819/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,5⟩)) [12,3,14,1,56],⟨135,true,(146911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [15,5,32,0,59],⟨127,true,(117973/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,25,16,17,63],⟨139,true,(22307/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [36,84,41,12,71],⟨126,true,(12613/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,1,2,3,9⟩)) [36,31,43,18,77],⟨369,true,(102201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 2 1 6 7 9)) [30,10,55,0,33,8,68],⟨27,true,(120043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,85,46,19,45,20,62],⟨789,true,(94357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 2 8 9)) [9,33,46,5,10,32,61],⟨127,true,(120357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 6 8)) [26,37,54,12,28,36,70],⟨168,true,(2717/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [91,38,34,36,31,37,62],⟨689,true,(23363/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 1 6 7)) [4,45,30,10,5,43,66],⟨67,true,(64391/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,46,32,38,20,45,66],⟨378,true,(118751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 5)) [12,54,83,42,14,51,70],⟨168,true,(57669/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [42,86,95],⟨128,true,(83617/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [45,90,33],⟨129,true,(306357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [94,19,32],⟨138,true,(304751/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,89],⟨189,true,(280357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,87],⟨239,true,(288201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,92],⟨289,true,(69863/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [12],⟨134,false,(153/500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [96,5,32,0,59],⟨127,true,(135563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,25,97,17,63],⟨139,true,(28819/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [36,103,41,12,71],⟨126,true,(128863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,18,48,104,102],⟨369,true,(29957/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,2,3,9⟩)) [35,25,50,13,102],⟨249,true,(4741/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,104,101,19,45,98,62],⟨789,true,(49157/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,100,99,36,31,37,62],⟨689,true,(96913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [18,45,30,100,19,43,66],⟨367,true,(93667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,101,32,100,98,45,66],⟨378,true,(61887/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,101,32,107,24,45,66],⟨478,true,(25189/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [42,105,95],⟨128,true,(337201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [45,103,33],⟨129,true,(321563/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [110,19,30],⟨136,true,(279667/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [111,19,32],⟨138,true,(154887/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [112,23,32],⟨148,true,(71689/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,108],⟨189,true,(142157/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,106],⟨239,true,(76457/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,109],⟨289,true,(282913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [113,5,32,0,59],⟨127,true,(13643/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,25,114,17,63],⟨139,true,(23471/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [36,121,41,12,71],⟨126,true,(128997/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,115,48,122,102],⟨369,true,(120663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,122,120,19,45,116,62],⟨789,true,(9987/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,119,118,36,31,37,62],⟨689,true,(49821/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [115,45,30,119,19,43,66],⟨367,true,(96263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,120,32,119,116,45,66],⟨378,true,(127479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,120,32,107,117,45,66],⟨478,true,(25587/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [42,123,95],⟨128,true,(67467/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [45,121,33],⟨129,true,(32243/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [127,19,30],⟨136,true,(282263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [128,19,32],⟨138,true,(313479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [129,23,32],⟨148,true,(72087/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,125],⟨189,true,(28587/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,124],⟨239,true,(306663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,126],⟨289,true,(142821/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [130,5,32,0,59],⟨127,true,(17059/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,25,131,17,63],⟨139,true,(117473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,6,7⟩)) [36,138,41,12,71],⟨126,true,(32251/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,132,48,139,102],⟨369,true,(7593/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,139,137,19,45,133,62],⟨789,true,(100587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,136,135,36,31,37,62],⟨689,true,(24979/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [132,45,30,136,19,43,66],⟨367,true,(387/4000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,137,32,136,133,45,66],⟨378,true,(12851/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,137,32,107,134,45,66],⟨478,true,(102961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,8))) [42,140,95],⟨128,true,(168671/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [45,138,33],⟨129,true,(40309/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [144,19,30],⟨136,true,(1131/4000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [145,19,32],⟨138,true,(31451/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [146,23,32],⟨148,true,(288961/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,142],⟨189,true,(286587/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,141],⟨239,true,(9609/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,143],⟨289,true,(71479/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,7,8⟩)) [147,5,32,0,59],⟨127,true,(5459/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,4,9⟩)) [12,25,148,17,63],⟨139,true,(117479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,149,48,156,102],⟨369,true,(60819/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,156,154,19,45,150,62],⟨789,true,(100727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,153,152,36,31,37,62],⟨689,true,(1001/10000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [149,45,30,153,19,43,66],⟨367,true,(12117/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,154,32,153,150,45,66],⟨378,true,(32203/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,154,32,107,151,45,66],⟨478,true,(51543/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,7,9))) [45,155,33],⟨129,true,(12899/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [160,19,30],⟨136,true,(35367/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [161,19,32],⟨138,true,(78703/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [162,23,32],⟨148,true,(144543/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,158],⟨189,true,(286727/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,157],⟨239,true,(153819/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,159],⟨289,true,(2861/10000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,164,48,156,102],⟨369,true,(60847/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 3 4 5 9)) [47,163,53,12,50,14,63],⟨359,true,(58663/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,156,169,19,45,165,62],⟨789,true,(100779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,168,167,36,31,37,62],⟨689,true,(20027/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [164,45,30,168,19,43,66],⟨367,true,(12123/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,169,32,168,165,45,66],⟨378,true,(128903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,169,32,107,166,45,66],⟨478,true,(10313/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [174,19,30],⟨136,true,(35373/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [175,19,32],⟨138,true,(314903/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [176,23,32],⟨148,true,(28913/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,172],⟨189,true,(286779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,170],⟨239,true,(153847/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,173],⟨289,true,(57227/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,177,48,156,102],⟨369,true,(121709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,156,182,19,45,178,62],⟨789,true,(12599/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,181,180,36,31,37,62],⟨689,true,(25037/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [177,45,30,181,19,43,66],⟨367,true,(48499/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,182,32,181,178,45,66],⟨378,true,(128929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,182,32,107,179,45,66],⟨478,true,(103141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [186,19,30],⟨136,true,(141499/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [187,19,32],⟨138,true,(314929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [188,23,32],⟨148,true,(289141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,184],⟨189,true,(35849/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,183],⟨239,true,(307709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,185],⟨289,true,(71537/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,189,48,156,102],⟨369,true,(121713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,156,194,19,45,190,62],⟨789,true,(25199/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,193,192,36,31,37,62],⟨689,true,(100151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [189,45,30,193,19,43,66],⟨367,true,(48501/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,194,32,193,190,45,66],⟨378,true,(16117/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,194,32,107,191,45,66],⟨478,true,(20629/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [198,19,30],⟨136,true,(141501/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [199,19,32],⟨138,true,(39367/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,7,8))) [200,23,32],⟨148,true,(57829/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,196],⟨189,true,(71699/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,195],⟨239,true,(307713/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,197],⟨289,true,(286151/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,201,48,156,102],⟨369,true,(60857/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,1,3,8,9⟩)) [49,25,50,203,102],⟨489,true,(58071/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [95,205,204,36,31,37,62],⟨689,true,(12519/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 6 7)) [201,45,30,205,19,43,66],⟨367,true,(24251/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,206,32,205,202,45,66],⟨378,true,(64469/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 4 7 8)) [23,206,32,107,203,45,66],⟨478,true,(51573/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 1 2 3 8)) [12,54,37,26,202,39,65],⟨356,true,(133369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,7))) [210,19,30],⟨136,true,(70751/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [211,19,32],⟨138,true,(157469/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,5,6))) [36,39,213],⟨235,true,(319369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,207],⟨239,true,(153857/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,8,9))) [42,43,209],⟨289,true,(35769/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,6,9⟩)) [50,214,48,156,102],⟨369,true,(24343/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 2 7 8 9)) [44,156,218,19,45,215,62],⟨789,true,(50399/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 1 3 7 8)) [19,218,32,217,215,45,66],⟨378,true,(128939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,7,8))) [221,19,32],⟨138,true,(314939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,7,8,9))) [32,33,220],⟨189,true,(143399/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [36,43,219],⟨239,true,(61543/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,4,8,9⟩)) [49,156,50,222,102],⟨389,true,(131421/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 2 3 5)) [216,223,83,218,14,225,62],⟨589,true,(16579/100000)⟩⟩]

def recordsRootpmmmmmpm : Array Endpoint := recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 151

private theorem areaRootpmmmmmpmSlice0 :
    runArea tableRootpmmmmmpm (seedRecords seedsRootpmmmmmpm) ((stepsRootpmmmmmpm.drop 0).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 20) := by decide +kernel

private theorem areaRootpmmmmmpmSlice1 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 20) ((stepsRootpmmmmmpm.drop 20).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 40) := by decide +kernel

private theorem areaRootpmmmmmpmSlice2 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 40) ((stepsRootpmmmmmpm.drop 40).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 60) := by decide +kernel

private theorem areaRootpmmmmmpmSlice3 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 60) ((stepsRootpmmmmmpm.drop 60).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 80) := by decide +kernel

private theorem areaRootpmmmmmpmSlice4 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 80) ((stepsRootpmmmmmpm.drop 80).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 100) := by decide +kernel

private theorem areaRootpmmmmmpmSlice5 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 100) ((stepsRootpmmmmmpm.drop 100).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 120) := by decide +kernel

private theorem areaRootpmmmmmpmSlice6 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 120) ((stepsRootpmmmmmpm.drop 120).take 20) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 140) := by decide +kernel

private theorem areaRootpmmmmmpmSlice7 :
    runArea tableRootpmmmmmpm (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 140) ((stepsRootpmmmmmpm.drop 140).take 11) =
      some (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 151) := by decide +kernel

theorem recordsRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : RecordsHold A recordsRootpmmmmmpm := by
  have hsigns := signsRootpmmmmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmmmmmpm_sound S hp) records_empty seedsRootpmmmmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 20) :=
    S.run_area hsigns hbase areaRootpmmmmmpmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 40) :=
    S.run_area hsigns h0 areaRootpmmmmmpmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 60) :=
    S.run_area hsigns h1 areaRootpmmmmmpmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 80) :=
    S.run_area hsigns h2 areaRootpmmmmmpmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 100) :=
    S.run_area hsigns h3 areaRootpmmmmmpmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 120) :=
    S.run_area hsigns h4 areaRootpmmmmmpmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 140) :=
    S.run_area hsigns h5 areaRootpmmmmmpmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmmmmmpm stepsRootpmmmmmpm 151) :=
    S.run_area hsigns h6 areaRootpmmmmmpmSlice7
  exact h7

def factorsRootpmmmmmpm : List PhysicalFactor := [
   ⟨.quadArea (2,4,1,0) false (.original (.contact 1)) [5,7] 13 6 0 2,[((-6874304810139/125000000000000),[]),((93/125),[0,1]),((-93/125),[1]),(1,[1,1])]⟩,
   ⟨.quadArea (5,6,4,1) false (.original (.scalar 74)) [7] 52 26 21 22,[((-8649/1000000),[]),((449/1000),[0,3]),((-124104995079/200000000000),[0,4]),((34304995079/200000000000),[0,6]),((-449/1000),[3,5]),((449/1000),[4]),((34304995079/200000000000),[4,7]),((-34304995079/200000000000),[5,6])]⟩,
   ⟨.quadArea (8,9,1,5) true (.original (.scalar 75)) [7] 223 226 28 29,[((-8649/1000000),[]),((-449/1000),[0,4]),((-158823333411/500000000000),[0,10]),((383323333411/500000000000),[0,12]),((449/1000),[4,13]),((-449/1000),[5,12]),((158823333411/500000000000),[10,13]),((-158823333411/500000000000),[11,12])]⟩,
   ⟨.endpoint (3,6,7) false 81,[((412693/1000000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,4) true 102,[((-347/500),[]),(1,[0]),((-1),[0,3]),(1,[2,3])]⟩,
   ⟨.endpoint (1,5,7) true 76,[((433517/1000000),[]),(1,[0,4]),((-1),[0,8]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (6,7,8) false 82,[((377819/1000000),[]),(1,[6,9]),((-1),[6,11]),((-1),[7,8]),(1,[7,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (6,7,9) false 80,[((93279/250000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 37,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,5) true 216,[((-319369/1000000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (2,3,6) true 36,[((-93/1000),[]),(1,[1,2]),((-1),[1,7]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (2,7,9) false 45,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,7) true 41,[((-93/1000),[]),(1,[1,7]),((-1),[1,9]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (2,6,8) false 42,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (2,6,9) true 43,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 49,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 50,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,5,9) false 171,[((-58663/500000),[]),(1,[2,4]),((-1),[2,12]),((-1),[4,13]),((-1),[5]),(1,[5,12]),(1,[13])]⟩,
   ⟨.endpoint (3,6,8) true 51,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,7,8) true 212,[((-51573/500000),[]),(1,[3,9]),((-1),[3,11]),((-1),[8]),(1,[8,11]),((-1),[9,10]),(1,[10])]⟩,
   ⟨.endpoint (4,8,9) false 208,[((-58071/500000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (1,2,3) true 12,[((-347/500),[]),(1,[0]),((-1),[0,1]),(1,[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 13,[((-1183193469/3125000000),[]),((-1),[0,1]),(1,[0,3]),(1,[1])]⟩,
   ⟨.endpoint (1,2,7) true 155,[((-5459/40000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,2,5) false 14,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,2,6) true 140,[((-32251/250000),[]),((-1),[0,1]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.endpoint (1,3,7) false 19,[((-93/1000),[]),(1,[0]),((-1),[0,8]),(1,[2,8]),((-1),[9])]⟩,
   ⟨.endpoint (1,3,8) false 222,[((-314939/1000000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 214,[((-70751/250000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 23,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 25,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) false 32,[((-93/1000),[]),(1,[0,8]),((-1),[0,10]),((-1),[8,11]),(1,[9,10])]⟩,
   ⟨.endpoint (1,7,9) true 33,[((-93/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (1,5,7) true 27,[((-93/1000),[]),((-1),[0,4]),(1,[0,8]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (1,6,7) true 30,[((-93/1000),[]),((-1),[0,6]),(1,[0,8]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (1,6,8) true 95,[((-57669/500000),[]),((-1),[0,6]),(1,[0,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 8,[((-93/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,1,7) false 5,[((-279/1000),[]),(1,[0,8])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) false 11,[((-93/1000),[]),((-1),[4,9]),(1,[5,8])]⟩,
   ⟨.endpoint (5,6,8) true 54,[((-93/1000),[]),(1,[4,7]),((-1),[4,11]),((-1),[5,6]),(1,[5,10]),(1,[6,11]),((-1),[7,10])]⟩,
   ⟨.endpoint (6,7,9) false 55,[((-93/1000),[]),((-1),[6,9]),(1,[6,13]),(1,[7,8]),((-1),[7,12]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,3,4,9,1) true false (.original (.scalar 62)),[((-1023/1000),[0]),((35810104617/250000000000),[0,1]),((219939895383/250000000000),[0,12]),((-35810104617/250000000000),[1,13]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (3,4,9,1,2) true false (.original (.scalar 69)),[((-100405488843/250000000000),[0]),((-155344511157/250000000000),[0,1]),((1023/1000),[0,3]),((1023/1000),[1]),((-100405488843/250000000000),[1,2])]⟩,
   ⟨.pentagon (1,2,8,4,9) true false (.original (.scalar 66)),[((367506923331/1000000000000),[0,3]),((-367506923331/1000000000000),[0,12]),((1023/1000),[1]),((-1023/1000),[1,13]),((655493076669/1000000000000),[3,13]),((-655493076669/1000000000000),[12])]⟩,
   ⟨.pentagon (4,0,2,8,3) true true (.original (.scalar 73)),[((-251630492443/500000000000),[]),((251630492443/500000000000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.pentagon (0,3,4,9,1) true false (.original (.scalar 57)),[((-1023/1000),[0]),((10997/12500),[0,12]),((-1023/1000),[2,12]),((1023/1000),[13])]⟩,
   ⟨.pentagon (8,3,4,9,1) true false (.original (.scalar 67)),[((-1023/1000),[0]),((124494856243/500000000000),[0,10]),((387005143757/500000000000),[0,12]),((-1023/1000),[2,12]),((-124494856243/500000000000),[10,13]),((124494856243/500000000000),[11,12]),((1023/1000),[13])]⟩,
   ⟨.relation (.quad (0,8,4,1) [5,7] false) true,[((-93/125),[]),(1,[0,3]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.relation (.quad (0,6,9,1) [5,7] false) true,[((-93/125),[]),(1,[0,12]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,2,8,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,11]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (1,5,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,7]),((-1),[5,6]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,6,8,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),(1,[6,11]),((-1),[7,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.relation (.quad (2,8,4,9) [6] false) true,[((-449/1000),[]),(1,[1,11]),((-1),[1,13]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,9,7) [6] false) true,[((-449/1000),[]),((-1),[1,9]),(1,[1,11]),((-1),[8,13]),(1,[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.spread (1,2,8,9) 6 7 2 9 true (1457/250),[((-135501/250000),[]),((-1),[0,1]),(1,[0,12]),((-1),[1,7]),(1,[1,9]),(1,[1,11]),((-1),[6,13]),(1,[7,12]),(1,[8,13]),((-1),[9,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.spread (1,2,8,9) 6 7 1 8 true (1457/250),[((-135501/250000),[]),((-1),[0,1]),(1,[0,6]),((-1),[0,8]),(1,[0,12]),(1,[1,11]),((-1),[6,11]),(1,[7,10]),(1,[8,11]),((-1),[9,10]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.quadSupport (2,7,1,0) false (.original (.scalar 78)) [5] (.opposite [5] [5] 12),[((279/250),[0,1]),((-323253/500000),[1,9])]⟩,
   ⟨.quadSupport (6,7,1,0) false (.original (.scalar 79)) [5] (.opposite [5] [5] 12),[((279/250),[0,6]),((-185721/250000),[6,9]),((185721/250000),[7,8])]⟩,
   ⟨.quadSupport (6,7,1,0) true (.original (.scalar 60)) [5] (.opposite [5] [5] 12),[((87264056033/200000000000),[0,6]),((135935943967/200000000000),[0,8]),((-87264056033/200000000000),[6,9]),((87264056033/200000000000),[7,8])]⟩,
   ⟨.quadSupport (1,2,3,9) false (.original (.scalar 62)) [6,7] (.standard 1),[((-53103/62500),[0]),((-7527895383/250000000000),[0,1]),((219939895383/250000000000),[0,12]),((7527895383/250000000000),[1,13]),((-53103/62500),[2,12]),((53103/62500),[13])]⟩,
   ⟨.quadSupport (5,2,8,1) true (.original (.scalar 64)) [6] (.opposite [] [6] (149/20)),[((-13857/20000),[0,1]),((13857/20000),[0,10]),((253708123/1600000000),[1,5]),((854851877/1600000000),[1,11]),((253708123/1600000000),[4,11]),((-253708123/1600000000),[5,10])]⟩]

def polynomialsRootpmmmmmpm : List Polynomial := factorsRootpmmmmmpm.map PhysicalFactor.polynomial

theorem factorsRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : ∀ p ∈ polynomialsRootpmmmmmpm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmmmmmpm_sound S hp) (signsRootpmmmmmpm_sound S hp) (recordsRootpmmmmmpm_sound S hp)
  decide +kernel

def midRootpmmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((93/250),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(121461/200000)),((33297/200000),(599997/1000000)),((188307/500000),(171459/200000)),((37733/200000),(331261/500000)),((317131/1000000),(176047/250000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(9588/15625)),((10571/100000),(227731/500000)),((417837/500000),1)]

def boxRootpmmmmmpm : Box := [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(296303/500000)),((181189/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(284961/500000)),((317131/1000000),(335737/500000)),((271159/1000000),(19669/25000)),((357683/500000),1),((105749/1000000),(564821/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)]

def cutsRootpmmmmmpm : List Cut := [
   ⟨23,2,true,(87171/200000)⟩,
   ⟨29,11,false,(564821/1000000)⟩,
   ⟨13,8,false,(335737/500000)⟩,
   ⟨30,7,false,(149189/250000)⟩,
   ⟨42,5,true,(181189/1000000)⟩,
   ⟨28,9,false,(19669/25000)⟩,
   ⟨11,4,false,(149661/250000)⟩,
   ⟨55,6,true,(26827/62500)⟩,
   ⟨56,10,true,(357683/500000)⟩,
   ⟨58,7,false,(289261/500000)⟩,
   ⟨26,4,false,(296303/500000)⟩,
   ⟨43,7,false,(284961/500000)⟩]

theorem midRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : midRootpmmmmmpm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmmmmmpm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmmmmmpm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmmmmmpm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmmmmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : boxRootpmmmmmpm.Holds x := by
  have hb := midRootpmmmmmpm_sound S hp
  have hf := factorsRootpmmmmmpm_sound S hp
  have b0 : Box.Holds [((528203/1000000),(10997/12500)),((104617/250000),(879439/1000000)),((87171/200000),(879759/1000000)),((46647/125000),(10993/12500)),((10571/100000),(296303/500000)),((181189/1000000),(599997/1000000)),((26827/62500),(171459/200000)),((37733/200000),(284961/500000)),((317131/1000000),(335737/500000)),((271159/1000000),(19669/25000)),((357683/500000),1),((105749/1000000),(564821/1000000)),((10571/100000),(227731/500000)),((417837/500000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmmmmmpm.drop 0).take 12) (by decide +kernel)
  exact b0

def combinationRootpmmmmmpm : Combination := ⟨[.coordinate 12 false,.physical 47,.coordinate 0 true,.coordinate 4 true,.coordinate 5 false,.coordinate 10 false,.coordinate 13 false,.coordinate 8 true,.physical 46,.coordinate 1 true,.coordinate 0 false,.coordinate 1 false,.coordinate 3 false,.coordinate 4 false,.coordinate 11 false,.coordinate 2 true,.coordinate 3 true,.coordinate 7 true,.coordinate 6 true,.coordinate 9 false,.coordinate 11 true,.coordinate 6 false,.coordinate 2 false,.coordinate 7 false,.coordinate 5 true,.coordinate 13 true,.physical 45,.coordinate 9 true,.coordinate 10 true,.coordinate 12 true,.coordinate 8 false,.physical 10,.physical 24,.physical 17,.physical 29,.physical 22,.physical 18,.physical 4,.physical 32,.physical 38,.physical 41,.physical 26,.physical 39,.physical 15,.physical 20,.physical 27,.physical 12,.physical 34,.physical 40,.physical 25,.physical 31,.physical 16,.physical 13,.physical 42,.physical 33,.physical 6,.physical 43,.physical 28,.physical 19,.physical 21,.physical 35,.physical 5,.physical 14,.physical 37,.physical 3,.physical 36,.physical 44,.physical 7,.physical 0,.physical 63,.physical 54,.physical 64,.physical 65,.physical 66,.physical 67,.physical 62,.physical 61,.physical 1,.physical 57,.physical 2,.physical 59,.physical 60,.physical 8,.physical 9,.physical 51,.physical 52,.physical 50,.physical 48,.physical 49,.physical 53],
   [(147,[0,1]),
    (37,[2,3,4]),
    (15,[2,3,5]),
    (2,[2,3,6]),
    (220,[1,2,7]),
    (36,[2,5,8]),
    (94,[0,0,2]),
    (15,[3,6,9]),
    (212,[5,9,10]),
    (103,[6,9,11]),
    (59,[6,9,12]),
    (90,[1,9,13]),
    (9,[4,6,9]),
    (1,[6,9,14]),
    (236,[0,6,9]),
    (6,[1,7,15]),
    (14,[5,11,15]),
    (2,[1,12,15]),
    (3,[5,8,15]),
    (28,[6,16,17]),
    (351,[6,7,16]),
    (311,[6,11,16]),
    (66,[4,6,16]),
    (94,[0,6,16]),
    (162,[6,8,16]),
    (99,[1,3,18]),
    (13,[0,3,17]),
    (107,[3,8,17]),
    (21,[3,7,19]),
    (11,[1,3,7]),
    (13,[3,10,20]),
    (94,[3,4,20]),
    (120,[3,20,21]),
    (147,[3,19,20]),
    (43,[3,11,19]),
    (2,[3,19,22]),
    (2,[3,8,22]),
    (7,[1,3,12]),
    (27,[3,4,23]),
    (25,[3,19,19]),
    (1,[3,6,14]),
    (1,[3,8,14]),
    (155,[5,7,24]),
    (2,[1,7,24]),
    (83,[5,24,25]),
    (65,[5,10,24]),
    (21,[5,11,24]),
    (75,[4,5,24]),
    (147,[5,19,24]),
    (4,[0,1,24]),
    (8,[1,24,26]),
    (11,[1,18,25]),
    (8,[6,10,18]),
    (13,[6,13,18]),
    (66,[0,6,18]),
    (273,[0,1,18]),
    (38,[1,8,18]),
    (262,[17,25,26]),
    (115,[10,17,26]),
    (4,[11,17,26]),
    (161,[17,22,26]),
    (120,[5,13,17]),
    (25,[0,17,26]),
    (107,[0,8,17]),
    (22,[7,7,14]),
    (19,[1,7,27]),
    (292,[1,7,28]),
    (2,[6,7,20]),
    (16,[1,7,20]),
    (68,[7,10,29]),
    (303,[6,7,29]),
    (12,[5,7,10]),
    (41,[6,7,10]),
    (224,[7,8,10]),
    (173,[7,12,22]),
    (226,[7,22,26]),
    (152,[4,7,23]),
    (21,[4,7,30]),
    (3,[4,7,8]),
    (5,[1,7,30]),
    (22,[5,7,19]),
    (193,[0,1,7]),
    (209,[1,7,26]),
    (303,[0,0,27]),
    (49,[8,8,27]),
    (19,[4,4,28]),
    (82,[4,6,28]),
    (109,[1,4,28]),
    (59,[1,21,28]),
    (2,[6,19,28]),
    (168,[0,1,28]),
    (35,[11,12,20]),
    (145,[4,11,20]),
    (21,[8,11,20]),
    (4,[8,12,20]),
    (8,[1,13,20]),
    (77,[4,10,29]),
    (41,[10,21,29]),
    (218,[8,10,29]),
    (5,[1,12,25]),
    (78,[21,25,26]),
    (66,[6,25,26]),
    (49,[10,10,19]),
    (232,[10,11,12]),
    (56,[4,10,12]),
    (322,[8,10,12]),
    (17,[5,10,13]),
    (44,[10,21,26]),
    (147,[5,10,19]),
    (50,[0,1,10]),
    (100,[0,10,26]),
    (22,[1,10,26]),
    (57,[11,12,22]),
    (10,[4,11,22]),
    (134,[8,11,22]),
    (147,[4,11,23]),
    (25,[11,19,19]),
    (226,[5,11,19]),
    (12,[4,12,22]),
    (30,[21,22,26]),
    (35,[14,22,26]),
    (2,[6,12,19]),
    (76,[0,1,12]),
    (103,[4,4,21]),
    (152,[4,19,21]),
    (71,[1,4,21]),
    (25,[4,19,30]),
    (2,[0,4,26]),
    (66,[0,0,23]),
    (11,[0,19,26]),
    (20,[0,8,19]),
    (43,[6,19,26]),
    (132,[6,14,26]),
    (47,[4,31]),
    (69,[6,32]),
    (39,[8,33]),
    (168,[0,34]),
    (24,[6,35]),
    (249,[36]),
    (48,[2,36]),
    (161,[17,36]),
    (614,[7,36]),
    (4,[4,36]),
    (40,[21,36]),
    (243,[0,37]),
    (92,[38]),
    (2,[15,38]),
    (2,[3,38]),
    (129,[17,38]),
    (160,[11,38]),
    (63,[4,38]),
    (63,[21,38]),
    (251,[30,38]),
    (94,[0,38]),
    (367,[8,38]),
    (21,[1,39]),
    (25,[2,40]),
    (78,[9,40]),
    (87,[30,40]),
    (172,[5,40]),
    (2,[0,40]),
    (37,[2,41]),
    (39,[18,41]),
    (140,[17,41]),
    (7,[7,41]),
    (5,[19,41]),
    (175,[14,41]),
    (76,[6,42]),
    (365,[43]),
    (140,[2,43]),
    (42,[7,43]),
    (490,[25,43]),
    (22,[13,43]),
    (273,[4,43]),
    (21,[8,43]),
    (71,[4,44]),
    (214,[5,45]),
    (162,[9,46]),
    (18,[16,46]),
    (59,[28,46]),
    (233,[29,46]),
    (151,[25,46]),
    (38,[10,46]),
    (99,[13,46]),
    (42,[30,46]),
    (218,[10,47]),
    (25,[19,47]),
    (958,[5,47]),
    (15,[1,48]),
    (501,[5,49]),
    (153,[6,50]),
    (112,[51]),
    (4,[2,51]),
    (96,[9,51]),
    (161,[15,51]),
    (14,[16,51]),
    (9,[24,51]),
    (11,[7,51]),
    (13,[13,51]),
    (30,[19,51]),
    (11,[18,52]),
    (36,[17,52]),
    (297,[27,52]),
    (600,[14,52]),
    (236,[0,52]),
    (1,[7,53]),
    (28,[4,53]),
    (106,[5,53]),
    (1000,[9,54]),
    (936,[7,54]),
    (573,[13,54]),
    (272,[21,54]),
    (147,[19,54]),
    (958,[0,54]),
    (466,[6,55]),
    (370,[56]),
    (140,[2,56]),
    (728,[7,56]),
    (1,[25,56]),
    (94,[4,56]),
    (147,[19,56]),
    (21,[8,56]),
    (135,[57]),
    (237,[2,57]),
    (678,[9,57]),
    (6,[15,57]),
    (13,[16,57]),
    (11,[3,57]),
    (19,[27,57]),
    (292,[28,57]),
    (16,[20,57]),
    (42,[21,57]),
    (5,[30,57]),
    (807,[0,57]),
    (7,[26,58]),
    (108,[6,59]),
    (147,[17,60]),
    (22,[7,60]),
    (30,[10,60]),
    (4,[11,60]),
    (2,[22,60]),
    (28,[4,60]),
    (728,[21,60]),
    (25,[19,60]),
    (467,[5,61]),
    (32,[62]),
    (109,[2,62]),
    (49,[9,62]),
    (39,[3,62]),
    (5,[24,62]),
    (272,[28,62]),
    (217,[29,62]),
    (420,[25,62]),
    (98,[3,63]),
    (109,[4,63]),
    (8,[26,64]),
    (689,[3,65]),
    (295,[0,65]),
    (38,[8,65]),
    (66,[0,66]),
    (11,[26,67]),
    (28,[1,68]),
    (77,[6,69]),
    (23,[1,70]),
    (14,[6,71]),
    (43,[26,72]),
    (208,[26,73]),
    (51,[1,74]),
    (958,[7,75]),
    (147,[19,75]),
    (24,[6,75]),
    (66,[19,76]),
    (4,[6,77]),
    (9,[4,78]),
    (18,[8,78]),
    (21,[26,79]),
    (8,[1,80]),
    (388,[19,81]),
    (208,[7,82]),
    (37,[28,82]),
    (102,[21,82]),
    (86,[0,82]),
    (35,[11,83]),
    (134,[22,83]),
    (15,[23,83]),
    (4,[1,84]),
    (8,[26,85]),
    (65,[6,86]),
    (98,[26,87]),
    (8,[6,88]),
    (27,[26,89])]⟩

theorem terminalRootpmmmmmpm_checked : combinationRootpmmmmmpm.check polynomialsRootpmmmmmpm boxRootpmmmmmpm = true := by decide +kernel

theorem caseRootpmmmmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmmmmmpm) : False :=
  Combination.false_of_check (boxRootpmmmmmpm_sound S hp) (factorsRootpmmmmmpm_sound S hp) terminalRootpmmmmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
