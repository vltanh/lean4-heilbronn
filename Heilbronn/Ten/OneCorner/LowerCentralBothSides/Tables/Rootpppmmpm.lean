module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootpppmmp

/-! Exact signed and affine deductions for rootpppmmpm. -/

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

def pathRootpppmmpm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) true,Bracket.fact (6,7,9) false,Bracket.fact (6,8,9) false,Bracket.fact (0,4,5) true,Bracket.fact (5,6,7) false]

def inputRootpppmmpm : Box := [((528203/1000000),(10997/12500)),((46171/100000),(879439/1000000)),((437387/1000000),(879759/1000000)),((46171/100000),(10993/12500)),((10571/100000),(88557/200000)),((4519/20000),(599997/1000000)),((543111/1000000),(171459/200000)),((37733/200000),(735119/1000000)),((3022/15625),(857179/1000000)),((271159/1000000),(86261/100000)),((356243/500000),1),((105749/1000000),(28389/50000)),((10571/100000),(284719/1000000)),((417837/500000),1)]

theorem inputRootpppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpm) : inputRootpppmmpm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootpppmmp) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootpppmmpm) (by decide +kernel) hp))) (boxRootpppmmp_sound S (scope_sound (earlier := pathRootpppmmp) (later := pathRootpppmmpm) (by decide +kernel) hp))
  exact b₀

def traceRootpppmmpm : List SignStep := [
   .box (0,5,8) false (226045639/2500000000),
   .box (0,5,9) true (82491447303/1000000000000),
   .box (0,6,9) true (-244561395253/1000000000000),
   .box (0,7,9) true (41987709799/500000000000),
   .box (1,4,5) false (1326485449/100000000000),
   .box (2,3,5) true (-5196166979/40000000000),
   .box (2,4,5) true (-757/40000),
   .box (3,5,9) false (-15302198761/200000000000),
   .box (4,5,8) true (-148750701/2500000000),
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 9 1 true ⟨(2,3,5),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],0,Bracket.fact (5,3,0) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .plucker ⟨0,1,6,7,8⟩ (Bracket.fact (0,7,8) false),
   .plucker ⟨3,1,2,5,6⟩ (Bracket.fact (3,1,6) true),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,6) true),
   .plucker ⟨5,0,1,6,7⟩ (Bracket.fact (5,0,7) true),
   .plucker ⟨5,0,3,4,6⟩ (Bracket.fact (5,4,6) false),
   .plucker ⟨5,0,3,6,7⟩ (Bracket.fact (5,3,7) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,4,7) false),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,1,7) true),
   .plucker ⟨6,0,1,7,8⟩ (Bracket.fact (6,7,8) true),
   .plucker ⟨6,0,2,5,7⟩ (Bracket.fact (6,2,7) false),
   .plucker ⟨7,1,2,3,5⟩ (Bracket.fact (7,1,3) false),
   .plucker ⟨7,1,2,3,9⟩ (Bracket.fact (7,3,9) true),
   .capacity ⟨(3,5,8),[6],7,Bracket.fact (5,8,7) false⟩ true (6921894029/10000000000) .box,
   .plucker ⟨7,0,1,5,8⟩ (Bracket.fact (7,1,8) false),
   .plucker ⟨7,0,1,8,9⟩ (Bracket.fact (7,8,9) true),
   .plucker ⟨7,1,3,4,8⟩ (Bracket.fact (7,4,8) false)]

def tableRootpppmmpm : List SFact := conclusions (initial ++ pathRootpppmmpm) traceRootpppmmpm

theorem signsRootpppmmpm_checked :
    replaySigns inputRootpppmmpm (initial ++ pathRootpppmmpm) traceRootpppmmpm = some tableRootpppmmpm := by decide +kernel

theorem signsRootpppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpm) : AllHold (SFact.Holds V) tableRootpppmmpm :=
  S.stage_signs hp (inputRootpppmmpm_sound S hp) signsRootpppmmpm_checked

def seedsRootpppmmpm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.cost (0,1,4) false [5],(279/1000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.cost (0,1,6) false [5,7],(347/500)),
   (.cost (0,1,7) false [5],(279/1000)),
   (.cost (0,1,8) false [5,7],(347/500)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(20194595177/100000000000)),
   (.floor (0,2,7) true,(12519682189/100000000000)),
   (.floor (0,2,9) true,(19291952127/50000000000)),
   (.floor (0,3,9) true,(585189897279/1000000000000)),
   (.cost (0,4,5) true [],(93/1000)),
   (.cost (0,4,9) true [5],(279/1000)),
   (.cost (0,5,6) false [7],(279/1000)),
   (.cost (0,5,9) true [],(93/1000)),
   (.cost (0,6,7) true [],(93/1000)),
   (.cost (0,6,8) false [],(93/1000)),
   (.cost (0,6,9) true [5,7],(347/500)),
   (.cost (0,7,9) true [5],(279/1000)),
   (.cost (0,8,9) true [5,7],(347/500)),
   (.cost (1,2,3) true [6,7],(347/500)),
   (.floor (1,2,4) true,(46171/100000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.floor (1,3,4) true,(12024046171/100000000000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,9) true [],(93/1000)),
   (.floor (1,4,8) false,(5742840061/25000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,7) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,7) false [],(93/1000)),
   (.cost (1,6,8) false [],(93/1000)),
   (.cost (1,7,8) true [],(93/1000)),
   (.cost (1,7,9) true [],(93/1000)),
   (.floor (2,3,4) true,(120560120241/1000000000000)),
   (.cost (2,3,5) true [6,7],(347/500)),
   (.cost (2,3,6) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,3,9) true [6,7],(347/500)),
   (.cost (2,5,6) false [7],(279/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [7],(279/1000)),
   (.cost (2,6,7) true [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (2,6,9) true [7],(279/1000)),
   (.cost (2,7,9) true [],(93/1000)),
   (.cost (3,4,9) true [],(93/1000)),
   (.cost (3,5,6) true [],(93/1000)),
   (.cost (3,5,8) true [6],(279/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (5,6,7) false [],(93/1000)),
   (.cost (5,7,8) true [],(93/1000)),
   (.cost (6,7,8) true [],(93/1000)),
   (.cost (6,7,9) false [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,2) false .box,(9671190683/12500000000)),
   (.cap (0,1,3) false .box,(10997/12500)),
   (.cap (0,1,4) false .box,(120890021/156250000)),
   (.cap (0,1,6) false .box,(1885534623/2500000000)),
   (.cap (0,1,8) false .box,(10997/12500)),
   (.cap (0,2,9) true .box,(879439/1000000)),
   (.cap (0,3,5) true .box,(55376082023/100000000000)),
   (.cap (0,3,9) true .box,(95376382023/100000000000)),
   (.cap (0,5,6) false .box,(98886130193/200000000000)),
   (.cap (0,5,8) false .box,(58881827321/100000000000)),
   (.cap (0,6,9) true .box,(16747024457/20000000000)),
   (.cap (0,8,9) true .box,(98882127321/100000000000)),
   (.cap (1,2,3) true .box,(87975953829/100000000000)),
   (.cap (1,3,5) false .box,(65380989429/100000000000)),
   (.cap (2,3,5) true .box,(188257822407/250000000000)),
   (.cap (2,3,9) true .box,(212871051/250000000)),
   (.cap (2,4,9) true .box,(77373/100000)),
   (.cap (2,5,6) false .box,(563779451951/1000000000000)),
   (.cap (2,5,8) false .box,(52510206513/100000000000)),
   (.cap (2,6,9) true .box,(164321841/250000000)),
   (.cap (2,8,9) true .box,(4627623/6250000)),
   (.cap (3,5,9) false .box,(1384450349/2000000000))]

def ancestorsRootpppmmpm : Array Endpoint := #[
   ]

theorem seedsRootpppmmpm_checked :
    (seedsRootpppmmpm.all (fun (b,v) => b.check inputRootpppmmpm tableRootpppmmpm ancestorsRootpppmmpm v)) = true := by decide +kernel

def stepsRootpppmmpm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [58,2,13],⟨156,false,(191107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 7)) [58,30,15],⟨17,false,(284107/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 5)) [65,14,13],⟨569,false,(58169/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,6,9) 7)) [65,15,53],⟨79,false,(81419/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,9⟩)) [6,13,3,14,65],⟨15,true,(21613/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,6,7,8⟩)) [4,16,5,15,58],⟨78,true,(119977/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,2,3,5⟩)) [20,81,22,0,55],⟨135,true,(20053/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,6⟩)) [23,3,24,1,56],⟨146,true,(24869/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [27,3,84,6,57],⟨169,true,(49183/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [26,6,27,5,57],⟨189,true,(13879/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,7,8⟩)) [32,81,28,5,78],⟨158,true,(65637/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,3,5,9⟩)) [20,29,22,25,68],⟨129,true,(22389/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [36,9,44,7,70],⟨26,true,(108311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,4,5⟩)) [34,22,35,21,67],⟨245,true,(75393/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [38,22,35,88,67],⟨259,true,(161671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,7⟩)) [35,42,36,40,72],⟨237,true,(64911/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,7,9⟩)) [92,91,35,45,70],⟨257,true,(3139/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [36,83,47,20,69],⟨136,true,(52761/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,9⟩)) [38,83,35,25,67],⟨359,true,(99957/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [38,47,36,95,69],⟨369,true,(110399/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [28,13,81,50,77],⟨57,true,(4709/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,6,9⟩)) [91,13,39,14,79],⟨25,true,(152687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,2,8,9⟩)) [43,17,89,54,74],⟨68,true,(113519/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [38,27,46,88,71],⟨139,true,(12109/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,5⟩)) [38,29,91,100,76],⟨129,true,(115863/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 7 8)) [28,99,51,3,87,15,63],⟨178,true,(88291/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 2 5 7 8)) [93,99,51,89,41,15,63],⟨278,true,(95913/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 3 5)) [20,14,35,6,22,10,60],⟨135,true,(208663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 4 5)) [21,14,90,6,22,12,60],⟨145,true,(118193/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 5 7 8)) [28,19,51,6,102,14,80],⟨158,true,(6879/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 6 7 8)) [52,6,102,17,31,18,66],⟨167,true,(3973/25000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 2 0 4 5 9)) [11,101,14,21,12,22,55],⟨459,true,(51481/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 6 9)) [13,33,17,28,14,107,78],⟨569,true,(92631/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 5 6 7)) [50,7,15,35,97,36,63],⟨237,true,(186237/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [54,7,19,36,17,37,70],⟨68,true,(34731/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 5 8 9)) [106,38,86,35,29,37,67],⟨589,true,(205949/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 1 6 8 9)) [54,20,86,36,85,37,70],⟨168,true,(9867/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,35,112,36,109,37,70],⟨568,true,(118527/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 7 0 1 6 9)) [3,45,85,8,6,42,65],⟨127,true,(51057/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 5 6 7)) [13,45,50,9,15,91,74],⟨57,true,(116943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 6 8)) [3,51,113,116,111,28,59],⟨567,true,(26209/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 1 6 7)) [3,51,15,106,4,114,64],⟨167,true,(11719/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 6 7 9)) [15,112,18,114,17,51,64],⟨679,true,(99151/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 2 3 7 9)) [110,112,45,48,38,51,73],⟨379,true,(24537/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [20,54,100,43,101,49,70],⟨168,true,(49517/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [35,33,104,45,22,120,67],⟨579,true,(121359/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 2 3 5 6)) [35,119,47,45,36,122,72],⟨379,true,(55893/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [105,11,81],⟨14,true,(159629/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [28,81,116],⟨17,true,(39751/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [118,58,15],⟨17,false,(47371/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [35,98,61],⟨23,true,(146463/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [91,98,14],⟨29,true,(203679/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,9))) [108,11,14],⟨49,true,(144481/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [116,15,117],⟨56,true,(314779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [14,130,65],⟨569,false,(429573/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [82,116,51],⟨58,true,(1031/3125)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [116,14,122],⟨79,true,(165651/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [42,115,118],⟨126,true,(191309/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [70,36,96],⟨269,false,(324043/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,8))) [103,93,51],⟨258,true,(289361/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [45,42,119],⟨269,true,(192151/500000)⟩⟩,
   ⟨.ordinary (.relation (.contact 2)) [55],⟨14,false,(12089/15625)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [58,81,130],⟨156,false,(33137/100000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,9⟩)) [6,130,3,14,65],⟨15,true,(112039/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,6,7,8⟩)) [125,111,5,15,58],⟨78,true,(31759/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,6⟩)) [23,3,94,124,56],⟨146,true,(16643/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [27,3,142,6,138],⟨169,true,(3107/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [28,3,118,140,126],⟨156,true,(36119/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,7,8⟩)) [102,140,28,5,126],⟨158,true,(44503/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,5,6,9⟩)) [22,143,134,29,139],⟨129,true,(67643/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [36,128,137,127,70],⟨26,true,(88349/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [38,22,35,146,67],⟨259,true,(180083/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [35,137,36,148,70],⟨256,true,(332893/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,7,9⟩)) [110,148,35,45,70],⟨257,true,(115187/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,6⟩)) [36,104,47,20,69],⟨136,true,(111479/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,5,9⟩)) [38,104,35,100,67],⟨359,true,(241021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,2,5,6,9⟩)) [38,47,36,152,69],⟨369,true,(4619/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [28,130,140,117,139],⟨57,true,(123789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,6,9⟩)) [148,130,149,14,131],⟨25,true,(204029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,0,3,4,6⟩)) [46,17,153,129,62],⟨469,true,(1604/15625)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [38,27,46,146,71],⟨139,true,(99677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 9)) [45,3,33,147,146,15,65],⟨127,true,(111729/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 7 8)) [28,111,51,3,145,15,63],⟨178,true,(49171/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 8 9)) [145,17,86,130,29,111,58],⟨589,true,(231553/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 2 5 7 8)) [150,111,51,147,136,15,63],⟨278,true,(128119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 5 7 8 9)) [51,17,160,15,122,111,63],⟨789,true,(43343/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 4 5)) [21,14,90,6,22,129,60],⟨145,true,(59623/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 6 9)) [130,33,17,28,14,118,126],⟨569,true,(234857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 8 9)) [132,33,19,28,14,159,126],⟨589,true,(14977/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 5 6 7)) [117,127,15,35,154,36,63],⟨237,true,(53983/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [54,127,19,36,17,37,70],⟨68,true,(22949/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,35,165,36,164,37,70],⟨568,true,(127623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 5 6 7)) [130,45,117,128,15,148,135],⟨57,true,(136907/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 9 0 1 5 6)) [140,156,144,129,130,27,58],⟨459,true,(24651/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 6 8)) [3,51,121,169,167,28,59],⟨567,true,(54091/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 1 6 7)) [3,51,15,145,125,168,64],⟨167,true,(41331/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 2 6 7)) [147,51,15,136,8,168,64],⟨267,true,(50373/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 6 7 9)) [15,165,133,168,17,51,64],⟨679,true,(54817/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [20,54,157,43,146,49,70],⟨168,true,(50731/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [35,33,104,45,22,123,67],⟨579,true,(124963/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [163,11,140],⟨14,true,(64857/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [144,140,58],⟨56,false,(23079/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [28,140,169],⟨17,true,(170973/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [172,58,15],⟨17,false,(454559/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,7,8))) [159,179,141],⟨18,true,(27897/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [35,155,61],⟨23,true,(86067/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [148,155,14],⟨29,true,(59639/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,9))) [170,11,14],⟨49,true,(61851/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [169,15,171],⟨56,true,(338089/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [14,185,65],⟨569,false,(406263/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [141,169,51],⟨58,true,(194351/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [169,14,176],⟨79,true,(35487/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [141,188,162],⟨89,true,(36519/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [173,158,172],⟨126,true,(41913/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,3,6,9))) [70,36,153],⟨269,false,(64301/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,5,7,8))) [161,150,51],⟨258,true,(168153/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [45,173,174],⟨269,true,(206507/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,5,6,8))) [47,49,168],⟨358,true,(313623/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [58,140,185],⟨156,false,(152043/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,5,6,9⟩)) [6,185,3,14,65],⟨15,true,(28657/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,6,7,8⟩)) [179,167,181,15,58],⟨78,true,(84617/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,6⟩)) [23,3,151,177,56],⟨146,true,(135943/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [27,3,198,6,138],⟨169,true,(99761/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [26,6,27,181,138],⟨189,true,(27861/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,6,7⟩)) [28,3,172,196,180],⟨156,true,(194101/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,5,7,8⟩)) [159,196,28,181,180],⟨158,true,(192287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,5,6,9⟩)) [22,199,190,29,195],⟨129,true,(79347/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [28,199,29,172,195],⟨179,true,(5857/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [36,183,193,182,70],⟨26,true,(109549/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,7,9⟩)) [166,183,45,182,70],⟨27,true,(79297/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [38,22,35,203,67],⟨259,true,(198549/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [35,193,36,207,70],⟨256,true,(358311/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [28,185,196,171,195],⟨57,true,(144179/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,9⟩)) [29,185,201,14,186],⟨15,true,(60913/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,2,6,9⟩)) [207,185,208,14,186],⟨25,true,(123627/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨9,1,2,3,4⟩)) [38,27,46,203,71],⟨139,true,(102491/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 2 7 9)) [45,3,204,205,203,15,65],⟨127,true,(14903/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 7 8)) [28,167,51,3,202,15,178],⟨178,true,(215561/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 8 9)) [202,17,200,185,29,167,58],⟨589,true,(24953/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 5 7 8 9)) [51,17,215,15,176,167,178],⟨789,true,(239807/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 9 1 2 4 5)) [21,14,90,6,22,184,60],⟨145,true,(7587/62500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 6 9)) [185,204,17,28,14,172,180],⟨569,true,(253969/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 8 9)) [187,204,189,28,14,214,180],⟨589,true,(68417/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 5 6 7)) [171,182,15,35,209,36,178],⟨237,true,(49913/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 0 6 8 9)) [54,182,189,36,17,37,70],⟨68,true,(193173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,35,219,36,218,37,70],⟨568,true,(33357/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 5 6 7)) [185,45,171,183,15,207,191],⟨57,true,(31577/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 7 0 1 6 8)) [3,51,175,223,221,28,59],⟨567,true,(13999/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 1 6 7)) [3,51,15,202,179,222,64],⟨167,true,(217469/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 2 6 7)) [205,51,15,192,206,222,64],⟨267,true,(6183/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 6 7 9)) [15,219,188,222,17,51,64],⟨679,true,(233251/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 2 3 7 9)) [220,219,45,194,38,51,73],⟨379,true,(77131/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 9 0 1 6 7)) [3,176,225,14,15,29,180],⟨569,true,(254307/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 1 2 3 9)) [20,54,212,43,203,49,70],⟨168,true,(52163/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 7 9 1 2 3 5)) [35,204,104,45,22,228,67],⟨579,true,(128597/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [104,56,210],⟨35,false,(549271/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,4,5))) [217,11,210],⟨14,true,(168109/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [201,210,58],⟨56,false,(438287/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [28,210,223],⟨17,true,(372711/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,8))) [202,59,210],⟨58,false,(565647/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [225,58,15],⟨17,false,(88749/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [235,58,15],⟨167,false,(288503/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,7,8))) [214,235,197],⟨18,true,(378753/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,3,5))) [35,211,232],⟨23,true,(391983/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,9))) [207,211,14],⟨29,true,(538803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,7))) [223,15,224],⟨56,true,(362877/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [14,242,229],⟨69,true,(88773/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,6,9))) [14,242,65],⟨569,false,(15259/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,8))) [197,223,51],⟨58,true,(420119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,5,7,9))) [223,14,231],⟨79,true,(189741/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,7,8,9))) [197,246,216],⟨89,true,(788523/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,2,6,7))) [226,213,225],⟨126,true,(460353/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (2,6,7,9))) [45,226,227],⟨269,true,(449911/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,6) 5)) [58,210,242],⟨156,false,(269511/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [237,28,223],⟨15,false,(9643/50000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,7) 5)) [237,28,210],⟨57,false,(228919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,6,7,8⟩)) [235,221,239,15,58],⟨78,true,(94433/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,6⟩)) [23,3,151,233,56],⟨146,true,(27491/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,6,9⟩)) [27,3,254,6,138],⟨169,true,(49971/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,2,5,6,9⟩)) [22,255,248,29,250],⟨129,true,(9667/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,5,6,7,9⟩)) [28,255,29,225,250],⟨179,true,(13691/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,6,9⟩)) [36,241,249,240,70],⟨26,true,(132983/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,3,5,9⟩)) [38,22,35,256,67],⟨259,true,(225879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,3,5,6,9⟩)) [35,249,36,259,70],⟨256,true,(391369/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [28,242,210,224,252],⟨156,true,(207021/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,7⟩)) [28,242,210,224,250],⟨57,true,(175841/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,9⟩)) [29,242,261,14,244],⟨15,true,(27787/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,6,9⟩)) [29,242,261,14,251],⟨569,true,(274813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,7,8⟩)) [28,245,263,51,252],⟨158,true,(227119/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,1,2,6,9⟩)) [260,29,22,264,250],⟨259,true,(229879/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨6,0,1,5,7⟩)) [261,15,3,224,234],⟨167,true,(11063/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,5,8⟩)) [28,253,235,51,252],⟨178,true,(14259/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,1,6,8⟩)) [268,15,235,52,238],⟨78,true,(193687/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 6 1 5 7 8)) [28,221,51,3,265,15,234],⟨178,true,(236441/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 5 0 2 6 9)) [258,29,249,263,243,22,250],⟨29,true,(142193/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 6 0 5 7 8)) [262,230,51,3,269,261,238],⟨58,true,(426283/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 6 9)) [242,257,243,28,14,267,237],⟨569,true,(284779/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 7 0 5 8 9)) [272,257,247,28,14,270,237],⟨589,true,(320029/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 3 5 6 8 9)) [54,35,274,36,273,37,70],⟨568,true,(141857/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 9 0 5 7 8)) [51,271,269,266,272,45,75],⟨57,true,(185117/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 8 0 1 6 7)) [3,51,15,265,235,275,236],⟨167,true,(48983/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,7))) [28,263,276],⟨17,true,(104263/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,6,7))) [277,278,15],⟨16,true,(754967/1000000)⟩⟩]

def recordsRootpppmmpm : Array Endpoint := recordsThrough seedsRootpppmmpm stepsRootpppmmpm 203

theorem recordsRootpppmmpm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootpppmmpm) : RecordsHold A recordsRootpppmmpm := by
  have hsigns := signsRootpppmmpm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootpppmmpm_sound S hp) records_empty seedsRootpppmmpm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootpppmmpm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootpppmmpm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootpppmmpm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootpppmmpm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootpppmmpm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 144) :=
    S.run_area hsigns h4 (ss := (stepsRootpppmmpm.drop 120).take 24) (by decide +kernel)
  have h6 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 168) :=
    S.run_area hsigns h5 (ss := (stepsRootpppmmpm.drop 144).take 24) (by decide +kernel)
  have h7 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 192) :=
    S.run_area hsigns h6 (ss := (stepsRootpppmmpm.drop 168).take 24) (by decide +kernel)
  have h8 : RecordsHold A (recordsThrough seedsRootpppmmpm stepsRootpppmmpm 203) :=
    S.run_area hsigns h7 (ss := (stepsRootpppmmpm.drop 192).take 11) (by decide +kernel)
  exact h8

def endRootpppmmpm : ScalarEnd := .interval 279 58

theorem terminalRootpppmmpm_checked : endRootpppmmpm.check tableRootpppmmpm recordsRootpppmmpm = true := by decide +kernel

theorem caseRootpppmmpm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootpppmmpm) : False :=
  S.scalar_end (signsRootpppmmpm_sound S hp) (recordsRootpppmmpm_sound S hp) terminalRootpppmmpm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
