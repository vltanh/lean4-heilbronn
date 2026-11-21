module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1

/-! Exact signed and affine deductions for rootpmpppm. -/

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

def pathRootpmpppm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) false,Bracket.fact (1,3,6) true,Bracket.fact (1,7,8) true,Bracket.fact (6,8,9) true,Bracket.fact (0,4,7) false]

def inputRootpmpppm : Box := [((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((93/250),(897/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((31/299),(907/1000)),((93/250),1),((31/299),(897/1000)),((31/299),(897/1000)),((93/250),1)]

theorem inputRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : inputRootpmpppm.Holds x := by
  exact containsBox_sound (inner := boundsList) (by decide +kernel) S.base_box


def traceRootpmpppm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,6),[],3,Bracket.fact (6,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 2 8 true ⟨(1,4,7),[],8,Bracket.fact (4,7,8) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,7,9),[],8,Bracket.fact (7,9,8) false⟩,
   .extreme 4 9 true ⟨(2,3,7),[],9,Bracket.fact (3,7,9) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,6,8),[],0,Bracket.fact (6,8,0) false⟩,
   .extreme 4 9 true ⟨(3,6,8),[],9,Bracket.fact (3,6,9) false⟩,
   .extreme 9 1 true ⟨(3,6,8),[],1,Bracket.fact (6,8,1) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (3,7,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .extreme 2 8 true ⟨(4,6,9),[],8,Bracket.fact (4,6,8) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],0,Bracket.fact (7,9,0) true⟩,
   .extreme 0 2 true ⟨(4,7,9),[],2,Bracket.fact (4,7,2) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,6,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,3,6,7⟩ (Bracket.fact (0,3,7) true),
   .plucker ⟨0,1,3,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) false),
   .plucker ⟨2,0,6,7,9⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,0,1,6,7⟩ (Bracket.fact (3,6,7) true),
   .plucker ⟨6,0,1,4,7⟩ (Bracket.fact (6,4,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,1,7,9⟩ (Bracket.fact (6,7,9) false)]

def tableRootpmpppm : List SFact := conclusions (initial ++ pathRootpmpppm) traceRootpmpppm

theorem signsRootpmpppm_checked :
    replaySigns inputRootpmpppm (initial ++ pathRootpmpppm) traceRootpmpppm = some tableRootpmpppm := by decide +kernel

theorem signsRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : AllHold (SFact.Holds V) tableRootpmpppm :=
  S.stage_signs hp (inputRootpmpppm_sound S hp) signsRootpmpppm_checked

def seedsRootpmpppm : List (Seed × ℚ) := [
   (.cost (0,1,2) false [5],(279/1000)),
   (.floor (0,1,3) false,(93/250)),
   (.floor (0,1,4) false,(8649/62500)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(8649/62500)),
   (.floor (0,2,4) true,(93/250)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [6,7],(347/500)),
   (.cost (0,3,9) true [6,7],(347/500)),
   (.cost (0,4,6) false [7],(279/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,4,8) false [6,7],(347/500)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,9) true [7],(279/1000)),
   (.floor (1,2,3) true,(93/250)),
   (.floor (1,2,4) true,(93/250)),
   (.cost (1,2,6) true [7],(279/1000)),
   (.cost (1,2,7) true [],(93/1000)),
   (.cost (1,2,8) true [7],(279/1000)),
   (.cost (1,2,9) true [7],(279/1000)),
   (.cost (1,3,4) true [6],(279/1000)),
   (.cost (1,3,6) true [],(93/1000)),
   (.cost (1,3,7) false [],(93/1000)),
   (.cost (1,3,9) true [6],(279/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (2,7,9) false [],(93/1000)),
   (.cost (2,8,9) true [6],(279/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,6,7) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (3,6,9) false [],(93/1000)),
   (.cost (3,8,9) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (4,6,9) false [],(93/1000)),
   (.cost (4,7,9) false [],(93/1000)),
   (.cost (4,8,9) false [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) true [],(93/1000)),
   (.cap (0,1,2) false .box,(804609/1000000)),
   (.cap (0,1,3) false .box,(897/1000)),
   (.cap (0,2,4) true .box,(897/1000)),
   (.cap (0,3,4) true .box,(53851/62500)),
   (.cap (0,3,9) true .box,(71867/74750)),
   (.cap (0,4,8) false .box,(71867/74750)),
   (.cap (0,8,9) true .box,(88440/89401)),
   (.cap (1,2,9) true .box,(897/1000)),
   (.cap (1,3,4) true .box,(157/250)),
   (.cap (1,3,9) true .box,(157/250)),
   (.cap (1,8,9) true .box,(217171/250000)),
   (.cap (2,3,4) true .box,(157/250)),
   (.cap (3,4,8) true .box,(21038/37375)),
   (.cap (3,4,9) true .box,(21038/37375))]

def ancestorsRootpmpppm : Array Endpoint := #[
   ]

theorem seedsRootpmpppm_checked :
    (seedsRootpmpppm.all (fun (b,v) => b.check inputRootpmpppm tableRootpmpppm ancestorsRootpmpppm v)) = true := by decide +kernel

def stepsRootpmpppm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (1,2,9) 7)) [55,33,19],⟨179,false,(711/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [35,1,23,9,56],⟨36,true,(157863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,2,4,8⟩)) [30,9,36,5,59],⟨38,true,(123267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,22,36,16,59],⟨138,true,(48203/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,3,9⟩)) [37,2,26,9,56],⟨49,true,(123267/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [31,9,36,6,53],⟨234,true,(51557/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 4 6 8 9)) [47,9,45,63,43,64,52],⟨468,true,(3773/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,40,2,25,11,51],⟨169,true,(14823/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 3 6 8 9)) [39,66,47,9,41,11,53],⟨369,true,(53021/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,65,68,1,13,23,56],⟨68,true,(201477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [71,37,47,9,15,36,54],⟨346,true,(110413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,25,11,4,72,52],⟨146,true,(127627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,71,66,39,52],⟨468,true,(98543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 8 9 1 2 3 6)) [16,47,23,34,18,41,58],⟨236,true,(24891/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [72,51,63],⟨46,false,(29667/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [72,23,73],⟨134,true,(2069/6250)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [70,23,69],⟨139,true,(158813/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [75,32,70],⟨239,true,(149303/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [77],⟨123,false,(4181/6250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,63,12,76],⟨37,true,(1669/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [81,66,10,12,51],⟨79,true,(9401/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [67,20,30,17,80],⟨248,true,(94721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [72,1,23,9,56],⟨36,true,(168177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,77,36,16,59],⟨138,true,(6507/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [79,23,70,16,57],⟨236,true,(21407/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [83,9,36,6,53],⟨234,true,(104357/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,70,2,78,11,51],⟨169,true,(66593/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,85,74,1,13,23,56],⟨68,true,(1037/5000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [89,37,47,9,15,36,54],⟨346,true,(11097/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,78,11,4,90,52],⟨146,true,(13889/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,89,66,39,52],⟨468,true,(24779/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [90,51,84],⟨46,false,(582469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [82,14,46],⟨69,true,(28001/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [90,23,91],⟨134,true,(17143/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [70,23,88],⟨139,true,(83057/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [86,32,70],⟨239,true,(306077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [95],⟨123,false,(32857/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,84,12,93],⟨37,true,(137659/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [99,66,10,12,51],⟨79,true,(47301/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [87,20,30,17,98],⟨248,true,(12119/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [90,1,23,9,56],⟨36,true,(168507/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,95,36,16,59],⟨138,true,(105863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [97,23,70,16,57],⟨236,true,(108141/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [101,9,36,6,53],⟨234,true,(105967/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,70,2,96,11,51],⟨169,true,(27583/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,103,92,1,13,23,56],⟨68,true,(208517/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [107,37,47,9,94,36,54],⟨346,true,(11117/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,96,11,4,108,52],⟨146,true,(143147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,107,66,39,52],⟨468,true,(12403/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [9,47,36,94,64,43,53],⟨369,true,(5307/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [108,51,102],⟨46,false,(581939/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [100,14,46],⟨69,true,(140301/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [108,23,109],⟨134,true,(347317/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [111,23,106],⟨139,true,(67411/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [104,32,111],⟨239,true,(307281/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [114],⟨123,false,(652683/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,102,12,112],⟨37,true,(137837/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [118,66,10,12,51],⟨79,true,(94627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [105,20,30,17,117],⟨248,true,(98303/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [108,1,23,9,56],⟨36,true,(84313/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,114,36,16,59],⟨138,true,(106523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [116,23,111,16,57],⟨236,true,(108377/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [120,9,36,6,53],⟨234,true,(53471/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,111,2,115,11,51],⟨169,true,(139493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,122,110,1,13,23,56],⟨68,true,(104437/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [126,37,47,9,113,36,54],⟨346,true,(111259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,115,11,4,127,52],⟨146,true,(36139/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,126,66,39,52],⟨468,true,(99259/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [9,47,36,113,64,43,53],⟨369,true,(106197/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [127,51,121],⟨46,false,(581731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [119,14,46],⟨69,true,(280627/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [127,23,128],⟨134,true,(69763/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [130,23,125],⟨139,true,(33869/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [123,32,130],⟨239,true,(153787/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [133],⟨123,false,(130237/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,121,12,131],⟨37,true,(68953/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [137,66,10,12,51],⟨79,true,(94637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [124,20,30,17,136],⟨248,true,(98947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [127,1,23,9,56],⟨36,true,(84339/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,133,36,16,59],⟨138,true,(13343/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [135,23,130,16,57],⟨236,true,(54227/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [139,9,36,6,53],⟨234,true,(107407/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,130,2,134,11,51],⟨169,true,(2188/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,141,129,1,13,23,56],⟨68,true,(208993/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [145,37,47,9,132,36,54],⟨346,true,(13909/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,134,11,4,146,52],⟨146,true,(18129/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,145,66,39,52],⟨468,true,(9927/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [9,47,36,132,64,43,53],⟨369,true,(531/5000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [146,51,140],⟨46,false,(290833/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [138,14,46],⟨69,true,(280637/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [146,23,147],⟨134,true,(43663/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [149,23,144],⟨139,true,(10601/31250)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [142,32,149],⟨239,true,(153827/500000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [152],⟨123,false,(81337/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,140,12,150],⟨37,true,(137929/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [156,66,10,12,51],⟨79,true,(1183/12500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [143,20,30,17,155],⟨248,true,(4961/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [146,1,23,9,56],⟨36,true,(84343/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,152,36,16,59],⟨138,true,(106817/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [154,23,149,16,57],⟨236,true,(27117/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [158,9,36,6,53],⟨234,true,(26901/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,149,2,153,11,51],⟨169,true,(8763/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,160,148,1,13,23,56],⟨68,true,(26129/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [164,37,47,9,151,36,54],⟨346,true,(111277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,153,11,4,165,52],⟨146,true,(14519/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,164,66,39,52],⟨468,true,(49637/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 9 0 3 4 8)) [9,47,36,151,64,43,53],⟨369,true,(106201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [165,51,159],⟨46,false,(581653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [157,14,46],⟨69,true,(877/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [165,23,166],⟨134,true,(349467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,57,23],⟨169,false,(428799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,163],⟨139,true,(339409/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [161,32,168],⟨239,true,(307669/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,6,7,9))) [38,168,46],⟨379,true,(292201/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [171],⟨123,false,(650533/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,6,7⟩)) [9,14,159,12,169],⟨37,true,(68967/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,3,4,7,9⟩)) [177,66,10,12,51],⟨79,true,(94641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [162,20,30,17,176],⟨248,true,(9933/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,171,36,16,59],⟨138,true,(106841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,6,9⟩)) [174,23,168,16,57],⟨236,true,(108471/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [179,9,36,6,53],⟨234,true,(26921/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,168,2,173,11,51],⟨169,true,(70133/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,180,167,1,13,23,56],⟨68,true,(41809/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [184,37,47,9,170,36,54],⟨346,true,(55639/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,173,11,4,185,52],⟨146,true,(145241/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,184,66,39,52],⟨468,true,(3971/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [178,14,46],⟨69,true,(280641/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [185,23,186],⟨134,true,(349519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,183],⟨139,true,(339467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [181,32,168],⟨239,true,(38459/125000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [189],⟨123,false,(650481/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [182,20,30,17,192],⟨248,true,(24843/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,6⟩)) [185,1,23,9,56],⟨36,true,(16869/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [30,189,36,16,59],⟨138,true,(106849/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [193,9,36,6,53],⟨234,true,(53857/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,168,2,190,11,51],⟨169,true,(35071/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 8)) [11,195,187,1,13,23,56],⟨68,true,(209049/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 3 4 0 6 8 9)) [198,37,47,9,188,36,54],⟨346,true,(111279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,190,11,4,199,52],⟨146,true,(72629/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 3 4 9)) [9,47,37,198,66,39,52],⟨468,true,(24819/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [199,51,194],⟨46,false,(581647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,6,9))) [168,52,194],⟨69,false,(686541/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [12,202,14],⟨467,false,(395647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,6,7,9))) [178,14,203],⟨679,false,(4989/10000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [199,23,200],⟨134,true,(349537/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [199,56,23],⟨146,false,(423721/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,197],⟨139,true,(67897/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,6,7))) [199,38,42],⟨347,true,(297279/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [206],⟨123,false,(650463/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,4,6,7,8⟩)) [12,198,13,14,202],⟨78,true,(144389/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [196,20,30,17,210],⟨248,true,(99387/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [212,9,36,6,53],⟨234,true,(4309/40000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,168,2,208,11,51],⟨169,true,(14029/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,208,11,4,199,52],⟨146,true,(145263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [199,23,215],⟨134,true,(174771/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,214],⟨139,true,(339491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [216],⟨123,false,(325229/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,7⟩)) [19,1,24,0,218],⟨17,true,(93077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [213,20,30,17,218],⟨248,true,(99393/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [220,9,36,6,53],⟨234,true,(107729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,168,2,217,11,51],⟨169,true,(35073/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,217,11,4,199,52],⟨146,true,(29053/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [27,219,14],⟨16,true,(279077/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,7,8))) [28,219,211],⟨18,true,(165233/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [199,23,223],⟨134,true,(43693/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,222],⟨139,true,(339493/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [226],⟨123,false,(81307/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,8⟩)) [221,20,30,17,228],⟨248,true,(19879/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,3,8⟩)) [229,9,36,6,53],⟨234,true,(107731/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 6 9)) [23,66,168,2,227,11,51],⟨169,true,(140293/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 3 4 8)) [36,224,13,23,64,223,51],⟨168,true,(125813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 0 1 3 9)) [1,43,227,11,4,199,52],⟨146,true,(72633/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,6))) [199,23,233],⟨134,true,(69909/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,9))) [168,23,231],⟨139,true,(169747/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,6,8))) [201,233,232],⟨148,true,(74071/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [234],⟨123,false,(130091/200000)⟩⟩]

def recordsRootpmpppm : Array Endpoint := recordsThrough seedsRootpmpppm stepsRootpmpppm 176

private theorem areaRootpmpppmSlice0 :
    runArea tableRootpmpppm (seedRecords seedsRootpmpppm) ((stepsRootpmpppm.drop 0).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 20) := by decide +kernel

private theorem areaRootpmpppmSlice1 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 20) ((stepsRootpmpppm.drop 20).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 40) := by decide +kernel

private theorem areaRootpmpppmSlice2 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 40) ((stepsRootpmpppm.drop 40).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 60) := by decide +kernel

private theorem areaRootpmpppmSlice3 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 60) ((stepsRootpmpppm.drop 60).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 80) := by decide +kernel

private theorem areaRootpmpppmSlice4 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 80) ((stepsRootpmpppm.drop 80).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 100) := by decide +kernel

private theorem areaRootpmpppmSlice5 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 100) ((stepsRootpmpppm.drop 100).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 120) := by decide +kernel

private theorem areaRootpmpppmSlice6 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 120) ((stepsRootpmpppm.drop 120).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 140) := by decide +kernel

private theorem areaRootpmpppmSlice7 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 140) ((stepsRootpmpppm.drop 140).take 20) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 160) := by decide +kernel

private theorem areaRootpmpppmSlice8 :
    runArea tableRootpmpppm (recordsThrough seedsRootpmpppm stepsRootpmpppm 160) ((stepsRootpmpppm.drop 160).take 16) =
      some (recordsThrough seedsRootpmpppm stepsRootpmpppm 176) := by decide +kernel

theorem recordsRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : RecordsHold A recordsRootpmpppm := by
  have hsigns := signsRootpmpppm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpmpppm_sound S hp) records_empty seedsRootpmpppm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 20) :=
    S.run_area hsigns hbase areaRootpmpppmSlice0
  have h1 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 40) :=
    S.run_area hsigns h0 areaRootpmpppmSlice1
  have h2 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 60) :=
    S.run_area hsigns h1 areaRootpmpppmSlice2
  have h3 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 80) :=
    S.run_area hsigns h2 areaRootpmpppmSlice3
  have h4 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 100) :=
    S.run_area hsigns h3 areaRootpmpppmSlice4
  have h5 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 120) :=
    S.run_area hsigns h4 areaRootpmpppmSlice5
  have h6 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 140) :=
    S.run_area hsigns h5 areaRootpmpppmSlice6
  have h7 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 160) :=
    S.run_area hsigns h6 areaRootpmpppmSlice7
  have h8 : RecordsHold A (recordsThrough seedsRootpmpppm stepsRootpmpppm 176) :=
    S.run_area hsigns h7 areaRootpmpppmSlice8
  exact h8

def factorsRootpmpppm : List PhysicalFactor := [
   ⟨.quadArea (2,3,4,1) false (.original (.scalar 59)) [6,7] 230 16 17 234,[((-10018983/250000000),[]),((-29/250),[0]),((-157/250),[0,1]),((93/125),[0,3]),((93/125),[1]),((-29/250),[1,2])]⟩,
   ⟨.endpoint (3,4,9) true 61,[((-16337/37375),[]),(1,[2,3]),((-1),[2,12]),((-1),[3,13]),(1,[12]),(1,[13])]⟩,
   ⟨.endpoint (4,6,7) false 204,[((395647/1000000),[]),(1,[3,7]),((-1),[3,9]),((-1),[6]),(1,[6,9]),((-1),[7,8]),(1,[8])]⟩,
   ⟨.endpoint (1,4,6) false 207,[((423721/1000000),[]),((-1),[0,3]),(1,[0,6]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (1,6,9) true 172,[((428799/1000000),[]),(1,[0,6]),((-1),[0,12]),((-1),[6,13]),(1,[7,12])]⟩,
   ⟨.endpoint (0,2,4) true 50,[((897/1000),[]),((-1),[1])]⟩,
   ⟨.endpoint (0,3,4) true 51,[((-8649/62500),[]),(1,[2,3])]⟩,
   ⟨.endpoint (0,4,6) false 202,[((581647/1000000),[]),(1,[3,7]),((-1),[6])]⟩,
   ⟨.endpoint (0,1,3) false 49,[((897/1000),[]),((-1),[0])]⟩,
   ⟨.endpoint (6,7,9) false 205,[((4989/10000),[]),(1,[6,9]),((-1),[6,13]),((-1),[7,8]),(1,[7,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (2,3,8) false 30,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,3,9) true 191,[((-38459/125000),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.endpoint (2,7,9) false 33,[((-93/1000),[]),((-1),[1,9]),(1,[1,13]),((-1),[8,13]),(1,[9,12])]⟩,
   ⟨.endpoint (2,6,9) true 32,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,4,8) true 36,[((907/1000),[]),((-1),[2,3]),(1,[2,10]),(1,[3,11]),((-1),[10]),((-1),[11])]⟩,
   ⟨.endpoint (3,4,9) true 37,[((907/1000),[]),((-1),[2,3]),(1,[2,12]),(1,[3,13]),((-1),[12]),((-1),[13])]⟩,
   ⟨.endpoint (3,4,6) true 199,[((888721/1000000),[]),((-1),[2,3]),(1,[2,6]),(1,[3,7]),((-1),[6]),((-1),[7])]⟩,
   ⟨.endpoint (3,6,7) true 38,[((-93/1000),[]),((-1),[2,6]),(1,[2,8]),(1,[6,9]),(1,[7]),((-1),[7,8]),((-1),[9])]⟩,
   ⟨.endpoint (3,6,8) true 39,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,9) false 168,[((-106201/1000000),[]),(1,[2,6]),((-1),[2,12]),((-1),[6,13]),((-1),[7]),(1,[7,12]),(1,[13])]⟩,
   ⟨.endpoint (4,8,9) false 45,[((-93/1000),[]),((-1),[3,11]),(1,[3,13]),(1,[10]),((-1),[10,13]),(1,[11,12]),((-1),[12])]⟩,
   ⟨.endpoint (4,6,8) true 201,[((-24819/250000),[]),(1,[3,7]),((-1),[3,11]),((-1),[6]),(1,[6,11]),((-1),[7,10]),(1,[10])]⟩,
   ⟨.endpoint (1,2,7) true 19,[((-93/1000),[]),((-1),[0,1]),(1,[0,8]),(1,[1,9])]⟩,
   ⟨.endpoint (1,3,6) true 23,[((-93/1000),[]),((-1),[0]),(1,[0,6]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (1,4,9) true 26,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,7,8) true 28,[((-93/1000),[]),((-1),[0,8]),(1,[0,10]),(1,[8,11]),((-1),[9,10])]⟩,
   ⟨.endpoint (1,6,7) false 27,[((-93/1000),[]),(1,[0,6]),((-1),[0,8]),((-1),[6,9]),(1,[7,8])]⟩,
   ⟨.endpoint (0,2,4) true 6,[((-93/250),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 8,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 7,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,3,4) true 9,[((153/500),[]),((-1),[2,3])]⟩,
   ⟨.endpoint (0,4,7) false 12,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,8) false 13,[((-347/500),[]),((-1),[3,11]),(1,[10])]⟩,
   ⟨.endpoint (0,4,6) false 11,[((-279/1000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 1,[((-93/250),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 4,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 224,[((-279077/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,6,7) true 14,[((-93/1000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.endpoint (0,6,9) true 188,[((-280641/1000000),[]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (6,8,9) true 47,[((-93/1000),[]),(1,[6,11]),((-1),[6,13]),((-1),[7,10]),(1,[7,12]),(1,[10,13]),((-1),[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (2,4,9,1,0) true true (.original (.scalar 48)),[((-1023/1000),[0,1]),((1023/1000),[0,3]),((804609/1000000),[1])]⟩,
   ⟨.pentagon (4,0,2,8,3) true true (.original (.scalar 60)),[((-137573/299000),[]),((137573/299000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.pentagon (4,1,0,8,3) true true (.original (.scalar 60)),[((-137573/299000),[]),((137573/299000),[0]),((21038/37375),[0,3]),((-1023/1000),[0,10]),((137573/299000),[2,3]),((-1023/1000),[3,11]),((1023/1000),[10])]⟩,
   ⟨.relation (.quad (0,2,6,1) [5,7] false) true,[((-93/125),[]),(1,[0,6]),(1,[1,7])]⟩,
   ⟨.relation (.quad (0,2,8,1) [5,7] false) true,[((-93/125),[]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.relation (.quad (1,2,3,9) [6,7] false) true,[((-93/125),[]),((-1),[0,1]),(1,[0,12]),(1,[1,2]),((-1),[2,12]),(1,[13])]⟩,
   ⟨.relation (.quad (1,2,6,9) [7] false) true,[((-449/1000),[]),((-1),[0,1]),(1,[0,12]),(1,[1,7]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.relation (.quad (1,7,3,9) [6] false) true,[((-449/1000),[]),((-1),[0,8]),(1,[0,12]),(1,[2,8]),((-1),[2,12]),((-1),[9]),(1,[13])]⟩,
   ⟨.quadSupport (8,4,1,0) true (.original (.scalar 53)) [6,7] (.standard 1),[((71867/74750),[0,3]),((-2088953/18687500),[0,10]),((-2088953/18687500),[3,11]),((2088953/18687500),[10])]⟩,
   ⟨.quadSupport (6,9,1,0) false (.original (.scalar 172)) [7] (.opposite [7] [] (149/20)),[((13857/20000),[0,6]),((-264051/1000000),[6,13]),((264051/1000000),[7,12])]⟩,
   ⟨.quadSupport (2,3,4,1) true (.original (.scalar 237)) [6,7] (.opposite [7] [6] 12),[((130091/200000),[]),((-279/250),[0]),((279/250),[0,3]),((93109/200000),[1]),((-93109/200000),[1,2]),((-130091/200000),[2,3])]⟩,
   ⟨.quadSupport (6,9,1,2) false (.original (.scalar 172)) [7] (.opposite [7] [7] 12),[((-279/250),[0,1]),((279/250),[0,6]),((428799/1000000),[1,7]),((687201/1000000),[1,13]),((-687201/1000000),[6,13]),((687201/1000000),[7,12])]⟩,
   ⟨.quadSupport (1,7,3,9) true (.original (.scalar 62)) [6] (.opposite [6] [6] 12),[((-81/200),[0]),((81/200),[0,8]),((711/1000),[2,8]),((-279/250),[2,12]),((-279/250),[8,13]),((-711/1000),[9]),((279/250),[9,12]),((279/250),[13])]⟩,
   ⟨.quadSupport (3,4,9,7) false (.original (.scalar 61)) [6] (.opposite [6] [] (149/20)),[((-777163/5980000),[]),((777163/5980000),[2,3]),((21038/37375),[2,8]),((-13857/20000),[2,12]),((-777163/5980000),[3,9]),((777163/5980000),[8]),((-13857/20000),[8,13]),((-21038/37375),[9]),((13857/20000),[9,12]),((13857/20000),[13])]⟩]

def polynomialsRootpmpppm : List Polynomial := factorsRootpmpppm.map PhysicalFactor.polynomial

theorem factorsRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : ∀ p ∈ polynomialsRootpmpppm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootpmpppm_sound S hp) (signsRootpmpppm_sound S hp) (recordsRootpmpppm_sound S hp)
  decide +kernel

def midRootpmpppm : Box := [((522713/1000000),(10997/12500)),((416203/1000000),(879439/1000000)),((93/250),(879759/1000000)),((93/250),(10993/12500)),((31/299),(621837/1000000)),((31/299),(304617/500000)),((11593/50000),(86563/100000)),((87097/500000),(864527/1000000)),((174723/1000000),(54073/62500)),((114639/500000),(432719/500000)),((171363/250000),1),((31/299),(157181/250000)),((31/299),(65087/125000)),((32071/40000),1)]

def boxRootpmpppm : Box := [((522713/1000000),(870061/1000000)),((416203/1000000),(870061/1000000)),((93/250),(822581/1000000)),((93/250),(822581/1000000)),((106889/1000000),(621837/1000000)),((106889/1000000),(304617/500000)),((459513/1000000),(86563/100000)),((485251/1000000),(858591/1000000)),((178291/1000000),(2178/3125)),((114639/500000),(45497/62500)),((733753/1000000),1),((106889/1000000),(157181/250000)),((106889/1000000),(65087/125000)),((32071/40000),1)]

def cutsRootpmpppm : List Cut := [
   ⟨28,11,true,(105749/1000000)⟩,
   ⟨32,10,true,(366669/500000)⟩,
   ⟨30,2,false,(822581/1000000)⟩,
   ⟨30,3,false,(822581/1000000)⟩,
   ⟨35,12,true,(10571/100000)⟩,
   ⟨10,1,false,(870263/1000000)⟩,
   ⟨24,0,false,(87027/100000)⟩,
   ⟨29,5,true,(6679/62500)⟩,
   ⟨36,4,true,(106863/1000000)⟩,
   ⟨37,6,true,(160339/500000)⟩,
   ⟨12,8,false,(139423/200000)⟩,
   ⟨23,7,true,(485251/1000000)⟩,
   ⟨25,9,false,(735067/1000000)⟩,
   ⟨31,8,true,(178291/1000000)⟩,
   ⟨39,6,true,(10373/31250)⟩,
   ⟨33,6,true,(459513/1000000)⟩,
   ⟨51,9,false,(91043/125000)⟩,
   ⟨28,11,true,(6679/62500)⟩,
   ⟨32,10,true,(733753/1000000)⟩,
   ⟨35,12,true,(106863/1000000)⟩,
   ⟨10,1,false,(870061/1000000)⟩,
   ⟨24,0,false,(870061/1000000)⟩,
   ⟨29,5,true,(106889/1000000)⟩,
   ⟨36,4,true,(106889/1000000)⟩,
   ⟨12,8,false,(2178/3125)⟩,
   ⟨19,7,false,(858591/1000000)⟩,
   ⟨51,9,false,(45497/62500)⟩,
   ⟨28,11,true,(106889/1000000)⟩,
   ⟨35,12,true,(106889/1000000)⟩]

theorem midRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : midRootpmpppm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootpmpppm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootpmpppm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootpmpppm) (by decide +kernel) hp))
  exact b20

theorem boxRootpmpppm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpmpppm) : boxRootpmpppm.Holds x := by
  have hb := midRootpmpppm_sound S hp
  have hf := factorsRootpmpppm_sound S hp
  have b0 : Box.Holds [((522713/1000000),(870061/1000000)),((416203/1000000),(870061/1000000)),((93/250),(822581/1000000)),((93/250),(822581/1000000)),((106889/1000000),(621837/1000000)),((106889/1000000),(304617/500000)),((459513/1000000),(86563/100000)),((485251/1000000),(858591/1000000)),((178291/1000000),(2178/3125)),((114639/500000),(45497/62500)),((733753/1000000),1),((106889/1000000),(157181/250000)),((106889/1000000),(65087/125000)),((32071/40000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootpmpppm.drop 0).take 29) (by decide +kernel)
  exact b0

def combinationRootpmpppm : Combination := ⟨[.coordinate 0 true,.coordinate 6 true,.physical 41,.coordinate 7 true,.coordinate 12 false,.coordinate 8 true,.coordinate 6 false,.coordinate 1 true,.coordinate 13 false,.coordinate 2 true,.coordinate 3 true,.coordinate 9 false,.coordinate 0 false,.coordinate 11 true,.coordinate 8 false,.coordinate 12 true,.coordinate 1 false,.coordinate 10 false,.physical 34,.physical 42,.coordinate 7 false,.coordinate 9 true,.coordinate 10 true,.coordinate 3 false,.coordinate 2 false,.physical 43,.coordinate 11 false,.physical 28,.physical 6,.physical 10,.physical 27,.physical 8,.physical 11,.physical 14,.physical 20,.physical 15,.physical 1,.physical 24,.physical 18,.physical 16,.physical 4,.physical 3,.physical 22,.physical 38,.coordinate 13 true,.physical 13,.physical 23,.physical 25,.physical 40,.physical 5,.physical 31,.physical 19,.physical 21,.physical 33,.physical 7,.physical 26,.physical 17,.physical 2,.physical 9,.physical 47,.physical 48,.physical 52,.physical 53,.physical 0,.physical 54,.physical 49,.physical 50,.physical 55,.physical 56,.physical 57,.physical 45,.physical 44,.physical 46],
   [(6,[0,1,2]),
    (16,[0,3,4]),
    (8,[0,2,3]),
    (1,[0,2,5]),
    (16,[0,4,6]),
    (1,[7,7,8]),
    (7,[9,10,11]),
    (9,[1,9,12]),
    (2,[9,13,14]),
    (4,[9,12,15]),
    (4,[9,15,16]),
    (3,[9,14,17]),
    (2,[9,11,17]),
    (16,[4,9,17]),
    (5,[9,17,18]),
    (2,[6,8,10]),
    (1,[3,5,19]),
    (2,[3,13,14]),
    (2,[3,12,16]),
    (17,[3,12,17]),
    (6,[3,16,17]),
    (2,[3,11,17]),
    (7,[2,3,4]),
    (32,[3,4,19]),
    (10,[5,13,19]),
    (3,[5,12,19]),
    (1,[2,5,20]),
    (3,[6,19,21]),
    (9,[8,12,22]),
    (23,[8,16,22]),
    (27,[6,8,22]),
    (4,[13,16,19]),
    (1,[13,19,23]),
    (8,[13,19,20]),
    (1,[12,12,17]),
    (33,[12,16,17]),
    (3,[8,12,16]),
    (39,[6,12,17]),
    (3,[12,14,17]),
    (11,[8,16,24]),
    (15,[6,8,16]),
    (1,[11,16,17]),
    (1,[2,4,24]),
    (17,[4,19,24]),
    (2,[2,19,24]),
    (1,[11,17,23]),
    (28,[4,6,25]),
    (1,[2,11,20]),
    (27,[4,17,20]),
    (4,[2,17,20]),
    (1,[11,17,18]),
    (5,[2,11,26]),
    (3,[2,11,25]),
    (4,[2,4,26]),
    (1,[4,19,25]),
    (5,[19,27]),
    (5,[17,28]),
    (9,[29]),
    (20,[1,29]),
    (8,[3,29]),
    (6,[5,29]),
    (6,[21,29]),
    (1,[23,29]),
    (20,[4,29]),
    (1,[29,30]),
    (12,[29,31]),
    (6,[17,32]),
    (4,[1,33]),
    (8,[20,33]),
    (7,[11,33]),
    (35,[0,34]),
    (8,[3,35]),
    (4,[17,36]),
    (16,[37]),
    (53,[3,37]),
    (22,[24,37]),
    (6,[6,37]),
    (37,[26,37]),
    (1,[18,37]),
    (4,[38]),
    (70,[1,38]),
    (70,[4,38]),
    (18,[30,38]),
    (17,[18,38]),
    (24,[0,39]),
    (13,[17,40]),
    (12,[8,41]),
    (8,[42]),
    (2,[9,42]),
    (1,[10,42]),
    (11,[3,42]),
    (5,[22,42]),
    (10,[6,42]),
    (11,[26,42]),
    (3,[18,42]),
    (20,[43]),
    (3,[9,43]),
    (1,[10,43]),
    (13,[22,43]),
    (43,[43,44]),
    (5,[26,43]),
    (13,[18,43]),
    (1,[19,45]),
    (17,[46]),
    (2,[5,46]),
    (2,[21,46]),
    (100,[22,46]),
    (1,[13,46]),
    (8,[44,46]),
    (22,[16,46]),
    (28,[4,46]),
    (21,[47]),
    (1,[20,47]),
    (3,[30,47]),
    (1,[18,47]),
    (29,[48]),
    (3,[12,48]),
    (4,[23,48]),
    (70,[6,48]),
    (16,[48,49]),
    (1,[1,50]),
    (25,[3,50]),
    (43,[44,50]),
    (2,[24,50]),
    (16,[26,50]),
    (1,[30,50]),
    (3,[18,50]),
    (70,[1,51]),
    (3,[17,51]),
    (1,[0,52]),
    (3,[21,52]),
    (3,[15,53]),
    (36,[12,53]),
    (23,[11,53]),
    (8,[26,53]),
    (5,[8,54]),
    (2,[9,55]),
    (6,[7,56]),
    (2,[13,56]),
    (43,[8,57]),
    (12,[17,58]),
    (1,[7,59]),
    (8,[5,59]),
    (12,[11,59]),
    (16,[26,59]),
    (11,[4,59]),
    (22,[6,60]),
    (4,[8,61]),
    (6,[17,62]),
    (7,[8,63]),
    (21,[8,64]),
    (14,[17,65]),
    (8,[9,66]),
    (19,[17,67]),
    (4,[17,68]),
    (11,[17,69]),
    (9,[8,70]),
    (1,[8,71]),
    (27,[8,72])]⟩

theorem terminalRootpmpppm_checked : combinationRootpmpppm.check polynomialsRootpmpppm boxRootpmpppm = true := by decide +kernel

theorem caseRootpmpppm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpmpppm) : False :=
  Combination.false_of_check (boxRootpmpppm_sound S hp) (factorsRootpmpppm_sound S hp) terminalRootpmpppm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
