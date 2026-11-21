module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmppm

/-! Exact signed and affine deductions for rootppmppmm. -/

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

def pathRootppmppmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) true,Bracket.fact (0,4,7) false,Bracket.fact (4,5,7) false]

def inputRootppmppmm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((150451/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((273539/1000000),(857179/1000000)),((12133/25000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

theorem inputRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : inputRootppmppmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmppm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmppmm) (by decide +kernel) hp))) (boxRootppmppm_sound S (scope_sound (earlier := pathRootppmppm) (later := pathRootppmppmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmppmm : List SignStep := [
   .box (1,4,5) false (-13433603567/1000000000000),
   .box (3,5,9) false (22539958821/1000000000000),
   .box (4,5,8) true (16162033429/200000000000),
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 0 2 true ⟨(1,4,5),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 0 2 true ⟨(3,4,5),[],2,Bracket.fact (5,3,2) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨4,7,5,(.triangle (0,1,2)),2,true⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (151134733553/250000000000) .box,
   .capacity ⟨(4,5,9),[7],6,Bracket.fact (4,5,6) true⟩ false (664484259717/1000000000000) .box,
   .plucker ⟨0,1,4,6,7⟩ (Bracket.fact (0,4,6) false),
   .plucker ⟨0,1,5,6,7⟩ (Bracket.fact (0,5,7) true),
   .plucker ⟨0,1,5,6,9⟩ (Bracket.fact (0,5,9) true),
   .plucker ⟨0,2,4,5,6⟩ (Bracket.fact (0,4,5) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,0,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨4,0,5,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨5,0,4,6,7⟩ (Bracket.fact (5,6,7) true),
   .plucker ⟨5,1,3,6,8⟩ (Bracket.fact (5,6,8) false)]

def tableRootppmppmm : List SFact := conclusions (initial ++ pathRootppmppmm) traceRootppmppmm

theorem signsRootppmppmm_checked :
    replaySigns inputRootppmppmm (initial ++ pathRootppmppmm) traceRootppmppmm = some tableRootppmppmm := by decide +kernel

theorem signsRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : AllHold (SFact.Holds V) tableRootppmppmm :=
  S.stage_signs hp (inputRootppmppmm_sound S hp) signsRootppmppmm_checked

def seedsRootppmppmm : List (Seed × ℚ) := [
   (.floor (0,1,3) false,(528203/1000000)),
   (.floor (0,1,4) false,(24639085341/125000000000)),
   (.floor (0,1,7) false,(144484120417/1000000000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.cost (0,2,4) true [5,7],(347/500)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,6) true [5],(279/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.cost (0,3,4) true [7],(279/1000)),
   (.cost (0,4,5) false [7],(279/1000)),
   (.cost (0,4,6) false [7],(279/1000)),
   (.cost (0,4,7) false [],(93/1000)),
   (.cost (0,5,6) true [],(93/1000)),
   (.floor (1,2,3) true,(391537402631/1000000000000)),
   (.floor (1,2,4) true,(94710246871/250000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.cost (1,4,7) false [],(93/1000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,5,7) false [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,9) true [],(93/1000)),
   (.cost (3,4,7) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,5,7) false [6],(279/1000)),
   (.cost (3,5,8) true [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,5,6) true [],(93/1000)),
   (.cost (4,5,7) false [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (5,6,7) true [],(93/1000)),
   (.cap (0,1,2) false .box,(765490255929/1000000000000)),
   (.cap (0,1,8) false .box,(874923/1000000)),
   (.cap (0,2,4) true .box,(874923/1000000)),
   (.cap (0,2,8) true .sideBase,(21/50)),
   (.cap (0,3,4) true .box,(26911829/31250000)),
   (.cap (0,4,5) false .box,(72168218723/125000000000)),
   (.cap (1,3,4) true .box,(151134733553/250000000000)),
   (.cap (2,3,4) true .box,(155289753129/250000000000)),
   (.cap (3,5,7) false .box,(609824460739/1000000000000))]

def ancestorsRootppmppmm : Array Endpoint := #[
   ]

theorem seedsRootppmppmm_checked :
    (seedsRootppmppmm.all (fun (b,v) => b.check inputRootppmppmm tableRootppmppmm ancestorsRootppmppmm v)) = true := by decide +kernel

def stepsRootppmppmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,4,5) 7)) [42,34,11],⟨57,false,(195673/500000)⟩⟩,
   ⟨.ordinary (.relation (.fan (1,3,4) 7)) [43,19,21],⟨347,false,(418539/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,1,4,5⟩)) [14,5,15,4,37],⟨245,true,(6517/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,7⟩)) [27,0,19,8,43],⟨37,true,(124177/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,1,2,4,8⟩)) [23,16,28,13,44],⟨138,true,(12549/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,2,5,7⟩)) [48,11,34,4,42],⟨247,true,(66393/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,5⟩)) [30,11,34,49,46],⟨347,true,(95811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [9,19,34,0,11,17,43],⟨57,true,(167097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [10,19,35,0,11,18,43],⟨67,true,(138483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [0,33,16,12,1,29,41],⟨156,true,(108457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,7))) [51,39,11],⟨27,false,(649137/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,53],⟨45,true,(353097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,54],⟨46,true,(324483/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,4,7))) [52,19,21],⟨134,true,(281811/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [29,18,55],⟨135,true,(294457/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,3,4) [5,6,7] false)) [41],⟨23,true,(160799/1000000)⟩⟩,
   ⟨.ordinary (.relation (.quad (0,2,3,4) [5,6,7] true)) [39],⟨234,true,(29411/200000)⟩⟩,
   ⟨.ordinary (.relation (.contact 0)) [4],⟨13,true,(347/500)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [59],⟨123,false,(718189/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [62],⟨124,false,(170589/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,50,61,64],⟨38,true,(14043/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,59,66,41],⟨138,true,(111709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 5 7)) [60,11,30,1,19,57,41],⟨157,true,(133789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [57,19,34,63,11,60,43],⟨57,true,(206379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [57,19,34,63,11,60,46],⟨134,true,(39851/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [58,19,35,63,11,18,43],⟨67,true,(85493/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 0 1 3 7)) [63,51,19,4,2,62,65],⟨37,true,(208621/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [63,33,70,12,1,29,41],⟨156,true,(130661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,69],⟨45,true,(392379/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,71],⟨46,true,(178493/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [29,18,73],⟨135,true,(316661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,4,5,7))) [34,21,68],⟨145,true,(319789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [70],⟨123,false,(85149/125000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [39,5,74],⟨245,false,(48693/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,67,61,78],⟨38,true,(60559/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,70,80,41],⟨138,true,(119783/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨5,0,1,2,4⟩)) [15,74,77,5,79],⟨15,true,(170023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨7,0,3,4,5⟩)) [30,11,34,72,46],⟨347,true,(57939/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [74,19,34,63,11,76,43],⟨57,true,(107919/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [74,19,34,63,11,76,46],⟨134,true,(16671/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [75,19,35,63,11,18,43],⟨67,true,(87993/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 4)) [63,33,85,12,1,29,41],⟨156,true,(132239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,82],⟨12,true,(356023/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [83,72,11],⟨34,true,(417499/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,7))) [83,41,11],⟨37,false,(652301/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,84],⟨45,true,(200919/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,86],⟨46,true,(180993/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [29,18,87],⟨135,true,(318239/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [85],⟨123,false,(33329/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,91,88,39],⟨15,true,(184467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,81,61,94],⟨38,true,(3143/25000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,85,96,41],⟨138,true,(6181/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [91,19,34,63,11,93,43],⟨57,true,(3399/15625)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [91,19,34,63,11,93,46],⟨134,true,(336043/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [92,19,35,63,11,18,43],⟨67,true,(35351/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 5 6 0 1 3 7)) [63,36,19,12,2,29,90],⟨156,true,(132803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,95],⟨12,true,(370467/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,98],⟨45,true,(25221/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,100],⟨46,true,(72551/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [29,18,101],⟨135,true,(318803/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [99],⟨123,false,(663957/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,103,102,39],⟨15,true,(9591/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,97,61,106],⟨38,true,(63573/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,99,108,41],⟨138,true,(1557/12500)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [103,19,34,63,11,105,43],⟨57,true,(54471/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [103,19,34,63,11,105,46],⟨134,true,(16829/50000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [104,19,35,63,11,18,43],⟨67,true,(176873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,107],⟨12,true,(18891/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,110],⟨45,true,(100971/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,112],⟨46,true,(362873/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [111],⟨123,false,(33171/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,114,113,39],⟨15,true,(97681/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,109,61,116],⟨38,true,(127477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,111,118,41],⟨138,true,(3899/31250)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [114,19,34,63,11,105,43],⟨57,true,(217937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [114,19,34,63,11,105,46],⟨134,true,(336663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [115,19,35,63,11,18,43],⟨67,true,(44223/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,117],⟨12,true,(190681/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,120],⟨45,true,(403937/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,122],⟨46,true,(90723/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [121],⟨123,false,(663337/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,124,123,39],⟨15,true,(9851/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,119,61,126],⟨38,true,(127543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,121,128,41],⟨138,true,(62403/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [124,19,34,63,11,105,43],⟨57,true,(43589/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [124,19,34,63,11,105,46],⟨134,true,(84169/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 6 7)) [125,19,35,63,11,18,43],⟨67,true,(35379/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,127],⟨12,true,(19151/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,130],⟨45,true,(80789/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,6,7))) [35,11,132],⟨46,true,(72579/200000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [131],⟨123,false,(165831/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,134,133,39],⟨15,true,(197789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,129,61,136],⟨38,true,(25511/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,131,138,41],⟨138,true,(124813/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 4 1 3 5 7)) [105,11,30,1,19,134,41],⟨157,true,(14191/100000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [134,19,34,63,11,105,43],⟨57,true,(217947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [134,19,34,63,11,105,46],⟨134,true,(336677/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 8)) [63,25,139,5,138,15,38],⟨235,true,(50297/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [136,37,63],⟨23,false,(146963/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,137],⟨12,true,(383789/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,5,7))) [24,56,141],⟨25,false,(33819/100000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,4,5,7))) [34,11,141],⟨45,true,(403947/1000000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [142],⟨123,false,(663323/1000000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,2,4) 5)) [39,5,147],⟨245,false,(47247/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,145,39],⟨15,true,(39629/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [62,7,23,4,144],⟨248,true,(21289/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,4,5,7⟩)) [149,56,51,5,4],⟨257,false,(83937/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,1,4,5,8⟩)) [151,15,25,14,149],⟨128,true,(119403/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [23,63,139,61,148],⟨38,true,(127557/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,4,8⟩)) [28,63,142,154,41],⟨138,true,(62407/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 1 3 0 4 5 7)) [147,19,34,63,11,105,46],⟨134,true,(168339/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,3))) [148,37,63],⟨23,false,(367407/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,150],⟨12,true,(76829/200000)⟩⟩,
   ⟨.ordinary (.relation (.quad (2,3,7,5) [6] false)) [152],⟨237,true,(28313/250000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [156],⟨123,false,(331661/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,158,39],⟨15,true,(198309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨2,0,3,4,8⟩)) [62,7,23,4,157],⟨248,true,(53223/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,7⟩)) [160,90,19,61,63],⟨237,false,(601919/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,161],⟨12,true,(384309/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,2,4,8))) [162,4,40],⟨48,true,(190223/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,164,39],⟨15,true,(39677/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,166],⟨12,true,(76877/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,167,39],⟨15,true,(9921/50000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,168],⟨12,true,(19221/50000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,169,39],⟨15,true,(49609/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,170],⟨12,true,(96109/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,171,39],⟨15,true,(49611/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,172],⟨12,true,(96111/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,173,39],⟨15,true,(198447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,2,5))) [15,5,174],⟨12,true,(384447/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,2,4,5⟩)) [5,1,147,175,39],⟨15,true,(198449/1000000)⟩⟩]

def recordsRootppmppmm : Array Endpoint := recordsThrough seedsRootppmppmm stepsRootppmppmm 131

theorem recordsRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : RecordsHold A recordsRootppmppmm := by
  have hsigns := signsRootppmppmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmppmm_sound S hp) records_empty seedsRootppmppmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmppmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmppmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmppmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 96) :=
    S.run_area hsigns h2 (ss := (stepsRootppmppmm.drop 72).take 24) (by decide +kernel)
  have h4 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 120) :=
    S.run_area hsigns h3 (ss := (stepsRootppmppmm.drop 96).take 24) (by decide +kernel)
  have h5 : RecordsHold A (recordsThrough seedsRootppmppmm stepsRootppmppmm 131) :=
    S.run_area hsigns h4 (ss := (stepsRootppmppmm.drop 120).take 11) (by decide +kernel)
  exact h5

def factorsRootppmppmm : List PhysicalFactor := [
   ⟨.quadArea (3,4,0,8) false (.original (.scalar 41)) [7] 89 28 154 165,[((277295121/1000000000),[]),((-9878829/31250000),[2,3]),((26911829/31250000),[2,10]),((9878829/31250000),[3,11]),((-9878829/31250000),[10]),((-26911829/31250000),[11])]⟩,
   ⟨.quadArea (1,2,8,3) true (.original (.scalar 160)) [6] 153 13 155 23,[((-5803851/500000000),[]),((-178784597369/1000000000000),[0,1]),((178784597369/1000000000000),[0,10]),((-484537402631/1000000000000),[1,2]),((331661/500000),[1,11]),((484537402631/1000000000000),[2,10]),((-484537402631/1000000000000),[11])]⟩,
   ⟨.quadArea (2,3,7,5) false (.original (.scalar 163)) [6] 159 143 24 30,[((-1424058961/125000000000),[]),((152919/1000000),[1,2]),((-601919/1000000),[1,5]),((449/1000),[1,9]),((-152919/1000000),[2,4]),((-449/1000),[4,9]),((152919/1000000),[5]),((449/1000),[5,8])]⟩,
   ⟨.quadArea (7,5,2,3) true (.original (.scalar 45)) [6] 24 30 159 143,[((-1424058961/125000000000),[]),((449/1000),[1,2]),((-609824460739/1000000000000),[1,5]),((160824460739/1000000000000),[1,9]),((-449/1000),[2,4]),((-160824460739/1000000000000),[4,9]),((449/1000),[5]),((160824460739/1000000000000),[5,8])]⟩,
   ⟨.endpoint (3,4,7) true 47,[((-581461/1000000),[]),(1,[2,3]),((-1),[2,8]),((-1),[3,9]),(1,[8]),(1,[9])]⟩,
   ⟨.endpoint (1,2,3) true 160,[((331661/500000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (0,2,5) true 146,[((33819/100000),[]),((-1),[1,5])]⟩,
   ⟨.endpoint (2,3,8) false 23,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,5,8) false 25,[((-93/1000),[]),((-1),[1,5]),(1,[1,11]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.endpoint (2,6,9) true 26,[((-93/1000),[]),(1,[1,7]),((-1),[1,13]),(1,[6,13]),((-1),[7,12])]⟩,
   ⟨.endpoint (3,5,7) false 30,[((-279/1000),[]),(1,[2,4]),((-1),[2,8]),((-1),[4,9]),((-1),[5]),(1,[5,8]),(1,[9])]⟩,
   ⟨.endpoint (3,5,8) true 31,[((-93/1000),[]),((-1),[2,4]),(1,[2,10]),(1,[4,11]),(1,[5]),((-1),[5,10]),((-1),[11])]⟩,
   ⟨.endpoint (3,6,8) true 32,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,5,7) false 34,[((-93/1000),[]),((-1),[3,5]),(1,[3,9]),(1,[4]),((-1),[4,9]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.endpoint (4,5,6) true 33,[((-93/1000),[]),(1,[3,5]),((-1),[3,7]),((-1),[4]),(1,[4,7]),((-1),[5,6]),(1,[6])]⟩,
   ⟨.endpoint (1,2,8) true 153,[((-119403/1000000),[]),((-1),[0,1]),(1,[0,10]),(1,[1,11])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,4) true 156,[((331661/500000),[]),((-1),[0]),(1,[0,3]),((-1),[2,3])]⟩,
   ⟨.endpoint (1,3,7) true 19,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,8) false 155,[((-62407/500000),[]),(1,[0]),((-1),[0,10]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (1,3,6) false 18,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,7) false 21,[((-93/1000),[]),(1,[0,3]),((-1),[0,8]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (1,4,9) true 22,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 20,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,2,4) true 4,[((-347/500),[]),(1,[1])]⟩,
   ⟨.endpoint (0,2,8) true 7,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,2,5) true 5,[((-93/1000),[]),(1,[1,5])]⟩,
   ⟨.endpoint (0,2,6) true 6,[((-279/1000),[]),(1,[1,7])]⟩,
   ⟨.endpoint (0,3,8) false 154,[((-127557/1000000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,4,7) false 11,[((-93/1000),[]),((-1),[3,9]),(1,[8])]⟩,
   ⟨.endpoint (0,4,5) false 147,[((-403947/1000000),[]),((-1),[3,5]),(1,[4])]⟩,
   ⟨.endpoint (0,4,6) false 135,[((-72579/200000),[]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (0,1,3) false 63,[((-347/500),[]),(1,[0])]⟩,
   ⟨.endpoint (0,1,9) false 3,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 176,[((-198449/1000000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,5,7) true 141,[((-217947/1000000),[]),(1,[4,9]),((-1),[5,8])]⟩,
   ⟨.endpoint (0,6,7) true 132,[((-35379/200000),[]),(1,[6,9]),((-1),[7,8])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.pentagon (4,0,2,8,3) true false (.original (.scalar 41)),[((-5056921/31250000),[]),((5056921/31250000),[2,3]),((26911829/31250000),[2,10]),((-5056921/31250000),[3,11]),((5056921/31250000),[10]),((-26911829/31250000),[11])]⟩,
   ⟨.relation (.quad (0,2,3,4) [5,6,7] false) true,[((-2/91),[]),(1,[1,2]),((-1),[2,3])]⟩,
   ⟨.relation (.quad (1,5,2,3) [6] false) true,[((-449/1000),[]),(1,[0]),((-1),[0,4]),(1,[1,2]),((-1),[1,5])]⟩,
   ⟨.relation (.quad (2,3,4,9) [6,7] false) true,[((32/125),[]),(1,[1,2]),((-1),[1,13]),((-1),[2,3]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,3,7,5) [6] false) true,[((-449/1000),[]),(1,[1,2]),((-1),[1,5]),((-1),[2,8]),((-1),[4,9]),(1,[5,8]),(1,[9])]⟩,
   ⟨.relation (.quad (3,4,7,5) [6] false) true,[((551/1000),[]),((-1),[2,3]),(1,[2,4]),(1,[3,9]),((-1),[4,9]),((-1),[5]),(1,[5,8]),((-1),[8])]⟩,
   ⟨.relation (.quad (3,7,5,8) [6] false) true,[((-449/1000),[]),((-1),[2,8]),(1,[2,10]),((-1),[4,9]),(1,[4,11]),(1,[5,8]),((-1),[5,10]),(1,[9]),((-1),[11])]⟩,
   ⟨.quadSupport (2,3,1,5) false (.original (.scalar 160)) [6] (.opposite [] [6] (149/20)),[((13857/20000),[0,1]),((-13857/20000),[0,4]),((-3691/125000),[1,2]),((-331661/500000),[1,5]),((3691/125000),[2,4]),((-3691/125000),[5])]⟩,
   ⟨.quadSupport (3,7,1,5) true (.original (.scalar 45)) [6] (.opposite [6] [] (149/20)),[((83025539261/1000000000000),[0]),((-13857/20000),[0,4]),((609824460739/1000000000000),[0,8]),((83025539261/1000000000000),[2,8]),((13857/20000),[4,9]),((-13857/20000),[5,8]),((-83025539261/1000000000000),[9])]⟩]

def polynomialsRootppmppmm : List Polynomial := factorsRootppmppmm.map PhysicalFactor.polynomial

theorem factorsRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : ∀ p ∈ polynomialsRootppmppmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmppmm_sound S hp) (signsRootppmppmm_sound S hp) (recordsRootppmppmm_sound S hp)
  decide +kernel

def midRootppmppmm : Box := [((528203/1000000),(874923/1000000)),((104617/250000),(874923/1000000)),((93/250),(874923/1000000)),((46647/125000),(212451/250000)),((150451/1000000),(617011/1000000)),((106291/1000000),(595923/1000000)),((134643/500000),(171459/200000)),((63777/200000),(781923/1000000)),((273539/1000000),(857179/1000000)),((12133/25000),(86261/100000)),((356243/500000),1),((106291/1000000),(9588/15625)),((106291/1000000),(227731/500000)),((417837/500000),1)]

def boxRootppmppmm : Box := [((347/500),(34591/40000)),((347/500),(82881/100000)),((208061/500000),(163857/250000)),((411461/1000000),(397639/500000)),((450113/1000000),(613737/1000000)),((112201/1000000),(282921/1000000)),((265493/500000),(6639/8000)),((336627/1000000),(660617/1000000)),((170537/500000),(662431/1000000)),((150731/250000),(86261/100000)),((888267/1000000),1),((112201/1000000),(351507/1000000)),((5377/50000),(157567/500000)),((426159/500000),1)]

def cutsRootppmppmm : List Cut := [
   ⟨24,1,true,(347/500)⟩,
   ⟨32,0,true,(347/500)⟩,
   ⟨7,2,true,(102553/250000)⟩,
   ⟨7,10,true,(837469/1000000)⟩,
   ⟨7,11,false,(285501/500000)⟩,
   ⟨5,2,false,(658937/1000000)⟩,
   ⟨19,11,false,(142307/250000)⟩,
   ⟨17,2,false,(6579/10000)⟩,
   ⟨22,3,true,(102553/250000)⟩,
   ⟨22,13,true,(84171/100000)⟩,
   ⟨6,5,false,(243653/500000)⟩,
   ⟨11,11,false,(548431/1000000)⟩,
   ⟨34,4,true,(113409/500000)⟩,
   ⟨23,7,false,(674387/1000000)⟩,
   ⟨36,6,true,(306189/1000000)⟩,
   ⟨9,6,true,(33361/100000)⟩,
   ⟨18,9,true,(271871/500000)⟩,
   ⟨29,8,true,(316049/1000000)⟩,
   ⟨13,8,false,(177489/250000)⟩,
   ⟨31,6,true,(98741/200000)⟩,
   ⟨35,4,true,(291603/1000000)⟩,
   ⟨30,4,true,(111887/250000)⟩,
   ⟨40,3,false,(841517/1000000)⟩,
   ⟨46,5,false,(416299/1000000)⟩,
   ⟨42,12,false,(85751/250000)⟩,
   ⟨44,8,false,(174257/250000)⟩,
   ⟨28,11,false,(530343/1000000)⟩,
   ⟨7,1,false,(831403/1000000)⟩,
   ⟨7,10,true,(221199/250000)⟩,
   ⟨7,11,false,(353979/1000000)⟩,
   ⟨5,2,false,(657101/1000000)⟩,
   ⟨22,0,false,(873509/1000000)⟩,
   ⟨22,13,true,(168633/200000)⟩,
   ⟨26,5,true,(111859/1000000)⟩,
   ⟨16,5,false,(291437/1000000)⟩,
   ⟨27,7,true,(335577/1000000)⟩,
   ⟨12,6,false,(417387/500000)⟩,
   ⟨23,7,false,(667443/1000000)⟩,
   ⟨18,9,true,(589191/1000000)⟩,
   ⟨29,8,true,(334693/1000000)⟩,
   ⟨14,6,true,(105781/200000)⟩,
   ⟨30,4,true,(56229/125000)⟩,
   ⟨37,3,false,(831403/1000000)⟩,
   ⟨40,3,false,(797957/1000000)⟩,
   ⟨42,12,false,(317313/1000000)⟩,
   ⟨44,8,false,(671777/1000000)⟩,
   ⟨25,11,true,(111859/1000000)⟩,
   ⟨33,12,true,(106467/1000000)⟩,
   ⟨7,1,false,(414717/500000)⟩,
   ⟨7,2,true,(20789/50000)⟩,
   ⟨7,10,true,(887621/1000000)⟩,
   ⟨7,11,false,(17659/50000)⟩,
   ⟨5,2,false,(328507/500000)⟩,
   ⟨17,2,false,(131111/200000)⟩,
   ⟨22,0,false,(216377/250000)⟩,
   ⟨22,3,true,(102597/250000)⟩,
   ⟨22,13,true,(6811/8000)⟩,
   ⟨26,5,true,(28031/250000)⟩,
   ⟨16,4,false,(153633/250000)⟩,
   ⟨16,5,false,(70997/250000)⟩,
   ⟨27,7,true,(336373/1000000)⟩,
   ⟨12,6,false,(415703/500000)⟩,
   ⟨23,7,false,(132637/200000)⟩,
   ⟨18,9,true,(300049/500000)⟩,
   ⟨29,8,true,(339273/1000000)⟩,
   ⟨13,8,false,(66483/100000)⟩,
   ⟨20,7,false,(661463/1000000)⟩,
   ⟨14,6,true,(530171/1000000)⟩,
   ⟨30,4,true,(449961/1000000)⟩,
   ⟨40,3,false,(795909/1000000)⟩,
   ⟨42,12,false,(157769/500000)⟩,
   ⟨25,11,true,(28031/250000)⟩,
   ⟨33,12,true,(107451/1000000)⟩,
   ⟨7,1,false,(414433/500000)⟩,
   ⟨7,2,true,(83209/200000)⟩,
   ⟨7,10,true,(888201/1000000)⟩,
   ⟨7,11,false,(175817/500000)⟩,
   ⟨17,2,false,(20483/31250)⟩,
   ⟨22,0,false,(216229/250000)⟩,
   ⟨22,3,true,(102843/250000)⟩,
   ⟨22,13,true,(426079/500000)⟩,
   ⟨26,5,true,(112201/1000000)⟩,
   ⟨16,4,false,(613817/1000000)⟩,
   ⟨16,5,false,(17699/62500)⟩,
   ⟨27,7,true,(84151/250000)⟩,
   ⟨12,6,false,(83007/100000)⟩,
   ⟨18,9,true,(602207/1000000)⟩,
   ⟨29,8,true,(340731/1000000)⟩,
   ⟨13,8,false,(662977/1000000)⟩,
   ⟨20,7,false,(660867/1000000)⟩,
   ⟨14,6,true,(265433/500000)⟩,
   ⟨30,4,true,(450103/1000000)⟩,
   ⟨40,3,false,(99417/125000)⟩,
   ⟨42,12,false,(39397/125000)⟩,
   ⟨25,11,true,(112201/1000000)⟩,
   ⟨33,12,true,(26881/250000)⟩,
   ⟨7,1,false,(82881/100000)⟩,
   ⟨7,2,true,(208061/500000)⟩,
   ⟨7,10,true,(888267/1000000)⟩,
   ⟨7,11,false,(70307/200000)⟩,
   ⟨17,2,false,(163857/250000)⟩,
   ⟨22,0,false,(864789/1000000)⟩,
   ⟨22,3,true,(82289/200000)⟩,
   ⟨22,13,true,(8523/10000)⟩,
   ⟨16,4,false,(613737/1000000)⟩,
   ⟨16,5,false,(141469/500000)⟩,
   ⟨27,7,true,(336627/1000000)⟩,
   ⟨12,6,false,(5187/6250)⟩,
   ⟨18,9,true,(602773/1000000)⟩,
   ⟨29,8,true,(341007/1000000)⟩,
   ⟨13,8,false,(8281/12500)⟩,
   ⟨20,7,false,(660647/1000000)⟩,
   ⟨14,6,true,(21239/40000)⟩,
   ⟨40,3,false,(397639/500000)⟩,
   ⟨42,12,false,(157567/500000)⟩,
   ⟨33,12,true,(5377/50000)⟩,
   ⟨7,11,false,(351507/1000000)⟩,
   ⟨22,0,false,(34591/40000)⟩,
   ⟨22,3,true,(411461/1000000)⟩,
   ⟨22,13,true,(426159/500000)⟩,
   ⟨12,6,false,(6639/8000)⟩,
   ⟨18,9,true,(602911/1000000)⟩,
   ⟨29,8,true,(170537/500000)⟩,
   ⟨13,8,false,(662431/1000000)⟩,
   ⟨20,7,false,(660617/1000000)⟩,
   ⟨14,6,true,(265493/500000)⟩,
   ⟨30,4,true,(450113/1000000)⟩,
   ⟨16,5,false,(282921/1000000)⟩,
   ⟨18,9,true,(150731/250000)⟩]

theorem midRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : midRootppmppmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmppmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmppmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmppmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmppmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmppmm) : boxRootppmppmm.Holds x := by
  have hb := midRootppmppmm_sound S hp
  have hf := factorsRootppmppmm_sound S hp
  have b0 : Box.Holds [((347/500),(873509/1000000)),((347/500),(831403/1000000)),((102553/250000),(657101/1000000)),((102553/250000),(841517/1000000)),((111887/250000),(617011/1000000)),((106291/1000000),(416299/1000000)),((98741/200000),(171459/200000)),((63777/200000),(674387/1000000)),((316049/1000000),(174257/250000)),((271871/500000),(86261/100000)),((221199/250000),1),((106291/1000000),(353979/1000000)),((106291/1000000),(85751/250000)),((84171/100000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmppmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(216377/250000)),((347/500),(414717/500000)),((20789/50000),(131111/200000)),((102597/250000),(797957/1000000)),((56229/125000),(153633/250000)),((28031/250000),(70997/250000)),((105781/200000),(415703/500000)),((336373/1000000),(132637/200000)),((334693/1000000),(671777/1000000)),((300049/500000),(86261/100000)),((887621/1000000),1),((111859/1000000),(17659/50000)),((106467/1000000),(317313/1000000)),((6811/8000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmppmm.drop 32).take 32) (by decide +kernel)
  have b2 : Box.Holds [((347/500),(216229/250000)),((347/500),(414433/500000)),((83209/200000),(20483/31250)),((102843/250000),(99417/125000)),((450103/1000000),(613817/1000000)),((112201/1000000),(17699/62500)),((265433/500000),(83007/100000)),((84151/250000),(660867/1000000)),((340731/1000000),(662977/1000000)),((602207/1000000),(86261/100000)),((888201/1000000),1),((112201/1000000),(175817/500000)),((26881/250000),(39397/125000)),((426079/500000),1)] x :=
    refineBox_sound b1 hf (cs := (cutsRootppmppmm.drop 64).take 32) (by decide +kernel)
  have b3 : Box.Holds [((347/500),(34591/40000)),((347/500),(82881/100000)),((208061/500000),(163857/250000)),((411461/1000000),(397639/500000)),((450113/1000000),(613737/1000000)),((112201/1000000),(282921/1000000)),((265493/500000),(6639/8000)),((336627/1000000),(660617/1000000)),((170537/500000),(662431/1000000)),((602911/1000000),(86261/100000)),((888267/1000000),1),((112201/1000000),(351507/1000000)),((5377/50000),(157567/500000)),((426159/500000),1)] x :=
    refineBox_sound b2 hf (cs := (cutsRootppmppmm.drop 96).take 32) (by decide +kernel)
  have b4 : Box.Holds [((347/500),(34591/40000)),((347/500),(82881/100000)),((208061/500000),(163857/250000)),((411461/1000000),(397639/500000)),((450113/1000000),(613737/1000000)),((112201/1000000),(282921/1000000)),((265493/500000),(6639/8000)),((336627/1000000),(660617/1000000)),((170537/500000),(662431/1000000)),((150731/250000),(86261/100000)),((888267/1000000),1),((112201/1000000),(351507/1000000)),((5377/50000),(157567/500000)),((426159/500000),1)] x :=
    refineBox_sound b3 hf (cs := (cutsRootppmppmm.drop 128).take 1) (by decide +kernel)
  exact b4

def combinationRootppmppmm : Combination := ⟨[.coordinate 1 true,.coordinate 10 false,.coordinate 8 false,.physical 38,.coordinate 0 true,.coordinate 4 true,.coordinate 0 false,.coordinate 1 false,.coordinate 3 false,.coordinate 11 false,.coordinate 5 true,.coordinate 4 false,.coordinate 2 false,.coordinate 9 false,.coordinate 11 true,.coordinate 2 true,.coordinate 10 true,.coordinate 3 true,.physical 37,.coordinate 8 true,.coordinate 5 false,.physical 7,.physical 15,.physical 26,.physical 8,.physical 16,.physical 4,.physical 21,.physical 18,.physical 29,.physical 13,.physical 10,.physical 30,.coordinate 9 true,.physical 0,.physical 41,.physical 1,.physical 47,.physical 43,.physical 2,.physical 3,.physical 45,.physical 39],
   [(12,[0,1]),
    (8,[2,3]),
    (10,[1,4,4]),
    (55,[0,1,4]),
    (15,[4,5,6]),
    (4,[4,5,7]),
    (1,[4,5,8]),
    (1,[2,4,5]),
    (29,[4,5,9]),
    (7,[1,4,10]),
    (1,[4,7,8]),
    (5,[2,4,7]),
    (5,[2,4,8]),
    (23,[1,4,11]),
    (3,[0,0,9]),
    (17,[0,5,9]),
    (10,[0,6,10]),
    (20,[0,10,12]),
    (5,[0,2,10]),
    (11,[0,10,13]),
    (5,[0,1,14]),
    (19,[0,3,14]),
    (27,[0,1,13]),
    (25,[1,5,15]),
    (4,[1,15,16]),
    (9,[6,10,17]),
    (4,[10,13,17]),
    (5,[7,14,17]),
    (15,[3,5,12]),
    (2,[5,9,18]),
    (5,[10,12,19]),
    (8,[1,10,19]),
    (15,[1,10,12]),
    (26,[7,14,19]),
    (1,[1,12,19]),
    (2,[1,6,16]),
    (11,[3,16,20]),
    (15,[3,6,7]),
    (4,[6,11,12]),
    (8,[2,3,6]),
    (10,[3,7,7]),
    (20,[7,11,12]),
    (16,[3,7,20]),
    (4,[2,3,7]),
    (10,[2,12,12]),
    (5,[11,12,13]),
    (6,[2,12,18]),
    (6,[2,3,12]),
    (5,[3,8,20]),
    (26,[21]),
    (44,[0,21]),
    (3,[17,21]),
    (18,[19,21]),
    (12,[16,21]),
    (23,[11,21]),
    (15,[20,21]),
    (10,[3,22]),
    (4,[6,23]),
    (54,[9,23]),
    (39,[24]),
    (6,[4,24]),
    (2,[17,24]),
    (8,[19,24]),
    (12,[3,24]),
    (1,[25]),
    (64,[16,25]),
    (15,[6,25]),
    (4,[7,25]),
    (1,[8,25]),
    (1,[2,25]),
    (11,[13,25]),
    (47,[9,25]),
    (3,[1,26]),
    (10,[10,27]),
    (15,[28]),
    (5,[15,28]),
    (20,[16,28]),
    (8,[6,28]),
    (5,[8,28]),
    (9,[20,28]),
    (37,[29]),
    (8,[15,29]),
    (8,[16,29]),
    (67,[20,29]),
    (60,[30]),
    (5,[16,30]),
    (19,[3,31]),
    (53,[32,33]),
    (6,[3,32]),
    (1,[1,34]),
    (19,[1,35]),
    (10,[1,36]),
    (32,[1,37]),
    (5,[12,38]),
    (26,[1,39]),
    (100,[1,40]),
    (30,[0,41]),
    (3,[1,42])]⟩

theorem terminalRootppmppmm_checked : combinationRootppmppmm.check polynomialsRootppmppmm boxRootppmppmm = true := by decide +kernel

theorem caseRootppmppmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmppmm) : False :=
  Combination.false_of_check (boxRootppmppmm_sound S hp) (factorsRootppmppmm_sound S hp) terminalRootppmppmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
