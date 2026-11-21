module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalCoordinate1
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.GlobalFinal
public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.Tables.Rootppmpmm

/-! Exact signed and affine deductions for rootppmpmmm. -/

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

def pathRootppmpmmm : List SFact := [Bracket.fact (2,6,9) true,Bracket.fact (2,7,9) true,Bracket.fact (3,5,6) false,Bracket.fact (1,3,7) true,Bracket.fact (0,5,6) false,Bracket.fact (6,8,9) false,Bracket.fact (2,4,6) false]

def inputRootppmpmmm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(342487/1000000)),((53073/500000),(227731/500000)),((420209/500000),1)]

theorem inputRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : inputRootppmpmmm.Holds x := by
  apply containsBox_sound (inner := meetBox (meetBox (boundsList) boxGlobalFinal) boxRootppmpmm) (by decide +kernel)
  have b₀ := joinBox_sound (joinBox_sound (S.base_box) (boxGlobalFinal_sound S (scope_sound (earlier := pathGlobalFinal) (later := pathRootppmpmmm) (by decide +kernel) hp))) (boxRootppmpmm_sound S (scope_sound (earlier := pathRootppmpmm) (later := pathRootppmpmmm) (by decide +kernel) hp))
  exact b₀

def traceRootppmpmmm : List SignStep := [
   .extreme 8 3 true ⟨(0,1,7),[],3,Bracket.fact (7,0,3) true⟩,
   .extreme 3 4 true ⟨(0,2,6),[],4,Bracket.fact (6,0,4) false⟩,
   .extreme 4 9 true ⟨(0,2,6),[],9,Bracket.fact (6,0,9) false⟩,
   .extreme 4 9 true ⟨(0,2,7),[],9,Bracket.fact (7,0,9) false⟩,
   .extreme 2 8 true ⟨(0,6,9),[],8,Bracket.fact (0,6,8) false⟩,
   .extreme 0 2 true ⟨(1,5,9),[],2,Bracket.fact (5,9,2) false⟩,
   .extreme 2 8 true ⟨(1,6,9),[],8,Bracket.fact (1,6,8) false⟩,
   .extreme 4 9 true ⟨(2,5,8),[],9,Bracket.fact (5,8,9) true⟩,
   .extreme 9 1 true ⟨(2,5,8),[],1,Bracket.fact (5,8,1) true⟩,
   .extreme 4 9 true ⟨(3,5,8),[],9,Bracket.fact (3,5,9) false⟩,
   .extreme 9 1 true ⟨(3,5,8),[],1,Bracket.fact (3,5,1) false⟩,
   .extreme 0 2 true ⟨(3,5,9),[],2,Bracket.fact (3,5,2) true⟩,
   .extreme 0 2 true ⟨(3,7,8),[],0,Bracket.fact (7,8,0) false⟩,
   .extreme 9 1 true ⟨(3,7,8),[],1,Bracket.fact (7,8,1) false⟩,
   .extreme 0 2 true ⟨(4,5,9),[],2,Bracket.fact (4,5,2) true⟩,
   .extreme 2 8 true ⟨(4,5,9),[],8,Bracket.fact (4,5,8) true⟩,
   .line ⟨1,4,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨1,5,6,(.quad (1,2,3,4)),6,true⟩,
   .line ⟨1,5,7,(.quad (1,2,3,4)),7,true⟩,
   .line ⟨2,5,6,(.quad (1,2,3,4)),6,false⟩,
   .line ⟨2,5,7,(.quad (1,2,3,4)),7,false⟩,
   .line ⟨3,7,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨4,6,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨6,9,5,(.triangle (0,1,2)),5,true⟩,
   .line ⟨7,8,5,(.triangle (0,1,2)),5,false⟩,
   .line ⟨7,9,5,(.triangle (0,1,2)),5,true⟩,
   .capacity ⟨(1,3,4),[7],6,Bracket.fact (1,3,6) false⟩ true (145488661/250000000) .box,
   .capacity ⟨(2,3,4),[6],7,Bracket.fact (4,2,7) false⟩ true (587907292073/1000000000000) .box,
   .plucker ⟨0,1,5,6,8⟩ (Bracket.fact (0,5,8) false),
   .plucker ⟨1,0,3,6,7⟩ (Bracket.fact (1,6,7) true),
   .plucker ⟨2,0,4,6,7⟩ (Bracket.fact (2,6,7) true),
   .plucker ⟨3,1,2,6,7⟩ (Bracket.fact (3,6,7) false),
   .plucker ⟨3,1,2,6,9⟩ (Bracket.fact (3,6,9) false),
   .plucker ⟨4,1,2,6,7⟩ (Bracket.fact (4,6,7) false),
   .plucker ⟨4,1,2,7,8⟩ (Bracket.fact (4,7,8) true),
   .plucker ⟨5,0,1,3,6⟩ (Bracket.fact (5,0,3) true),
   .plucker ⟨6,0,1,3,5⟩ (Bracket.fact (6,0,3) true),
   .plucker ⟨6,0,1,5,7⟩ (Bracket.fact (6,5,7) false)]

def tableRootppmpmmm : List SFact := conclusions (initial ++ pathRootppmpmmm) traceRootppmpmmm

theorem signsRootppmpmmm_checked :
    replaySigns inputRootppmpmmm (initial ++ pathRootppmpmmm) traceRootppmpmmm = some tableRootppmpmmm := by decide +kernel

theorem signsRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : AllHold (SFact.Holds V) tableRootppmpmmm :=
  S.stage_signs hp (inputRootppmpmmm_sound S hp) signsRootppmpmmm_checked

def seedsRootppmpmmm : List (Seed × ℚ) := [
   (.floor (0,1,2) false,(36302099/125000000)),
   (.cost (0,1,3) false [5,6],(347/500)),
   (.floor (0,1,4) false,(142293249/500000000)),
   (.cost (0,1,5) false [],(93/1000)),
   (.floor (0,1,8) false,(123616321/250000000)),
   (.cost (0,1,9) false [],(93/1000)),
   (.floor (0,2,3) true,(9729381/62500000)),
   (.floor (0,2,4) true,(104617/250000)),
   (.cost (0,2,5) true [],(93/1000)),
   (.cost (0,2,8) true [],(93/1000)),
   (.floor (0,3,4) true,(174822160627/500000000000)),
   (.cost (0,3,5) true [],(93/1000)),
   (.cost (0,3,6) true [],(93/1000)),
   (.cost (0,5,6) false [],(93/1000)),
   (.floor (1,2,4) true,(102776870163/250000000000)),
   (.cost (1,2,5) false [],(93/1000)),
   (.cost (1,3,4) true [7],(279/1000)),
   (.cost (1,3,5) false [6],(279/1000)),
   (.cost (1,3,6) false [],(93/1000)),
   (.cost (1,3,7) true [],(93/1000)),
   (.cost (1,3,8) false [6],(279/1000)),
   (.cost (1,4,6) false [7],(279/1000)),
   (.floor (1,4,8) false,(307079581359/1000000000000)),
   (.cost (1,4,9) true [],(93/1000)),
   (.cost (1,5,9) true [],(93/1000)),
   (.cost (1,6,9) true [],(93/1000)),
   (.cost (2,3,4) true [6],(279/1000)),
   (.cost (2,3,8) false [],(93/1000)),
   (.cost (2,4,6) false [],(93/1000)),
   (.cost (2,4,7) true [],(93/1000)),
   (.cost (2,5,8) false [],(93/1000)),
   (.cost (2,6,8) false [],(93/1000)),
   (.cost (3,4,6) true [],(93/1000)),
   (.cost (3,4,8) true [],(93/1000)),
   (.cost (3,5,6) false [],(93/1000)),
   (.cost (3,6,8) true [],(93/1000)),
   (.cost (4,6,7) false [],(93/1000)),
   (.cost (5,7,9) true [],(93/1000)),
   (.cost (6,8,9) false [],(93/1000)),
   (.cap (0,1,3) false .box,(219037/250000)),
   (.cap (0,1,4) false .box,(93857573537/125000000000)),
   (.cap (0,1,8) false .box,(219037/250000)),
   (.cap (0,3,9) true .box,(120064211/125000000)),
   (.cap (1,2,4) true .box,(428501/500000)),
   (.cap (1,5,8) true .box,(336599009747/500000000000)),
   (.cap (2,3,4) true .box,(587907292073/1000000000000)),
   (.cap (3,4,5) true .box,(21702682199/31250000000)),
   (.cap (3,4,8) true .box,(113248758573/250000000000))]

def ancestorsRootppmpmmm : Array Endpoint := #[
   ]

theorem seedsRootppmpmmm_checked :
    (seedsRootppmpmmm.all (fun (b,v) => b.check inputRootppmpmmm tableRootppmpmmm ancestorsRootppmpmmm v)) = true := by decide +kernel

def stepsRootppmpmmm : List AreaStep := [
   ⟨.ordinary (.relation (.fan (0,1,3) 5)) [39,11,3],⟨135,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.fan (0,1,3) 6)) [39,18,12],⟨16,false,(172537/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [12,3,1,13,49],⟨35,true,(106051/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,17,2,39],⟨145,true,(60119/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,9⟩)) [16,5,23,1,40],⟨139,true,(120513/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,4,8,9⟩)) [22,5,23,4,40],⟨189,true,(99277/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,50,48],⟨36,true,(107809/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,6⟩)) [28,2,21,7,43],⟨46,true,(41779/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,50,51,6,15,10,39],⟨245,true,(54119/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [17,28,34,14,18,56,45],⟨156,true,(7893/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [50,39,3],⟨135,false,(677097/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,54,39],⟨16,false,(675339/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,54,55],⟨34,true,(14717/40000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,57],⟨135,true,(9759/31250)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad false)) [16],⟨123,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.anchorQuad true)) [26],⟨124,false,(721/1000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [54,3,1,13,59],⟨35,true,(6901/62500)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,61,2,39],⟨145,true,(2621/20000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [27,1,20,6,62],⟨38,true,(29951/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,64,58],⟨36,true,(110487/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨4,0,1,2,6⟩)) [28,2,21,7,63],⟨46,true,(198639/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,64,65,6,15,60,39],⟨245,true,(114147/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 6 8 9)) [38,1,53,67,25,66,42],⟨168,true,(46557/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [61,28,34,14,18,69,45],⟨156,true,(132489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,35,6,70,1,31,62],⟨68,true,(147081/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 9)) [1,38,52,72,5,35,42],⟨168,true,(94653/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [64,39,3],⟨135,false,(168183/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,67,39],⟨16,false,(672661/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,67,68],⟨34,true,(201063/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,71],⟨135,true,(318489/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [67,3,1,13,75],⟨35,true,(4449/40000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,77,2,39],⟨145,true,(26613/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,78,74],⟨36,true,(27829/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,78,79,6,15,76,39],⟨245,true,(23703/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [77,28,34,14,18,81,45],⟨156,true,(134161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,35,6,73,1,31,62],⟨68,true,(147413/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 9)) [1,38,52,83,5,35,42],⟨168,true,(18939/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [78,39,3],⟨135,false,(671923/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,80,39],⟨16,false,(83979/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,80,68],⟨34,true,(80591/200000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,82],⟨135,true,(320161/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [35,18,84],⟨138,true,(56139/200000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [80,3,1,13,86],⟨35,true,(111477/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,88,2,39],⟨145,true,(16701/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [27,1,89,6,62],⟨38,true,(150121/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,90,85],⟨36,true,(22297/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,90,91,6,15,87,39],⟨245,true,(59409/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [88,28,34,14,18,94,45],⟨156,true,(134473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 5 0 1 3 8)) [1,30,89,8,92,15,41],⟨235,true,(23879/200000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,35,6,84,1,31,62],⟨68,true,(73711/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 3 9)) [1,38,52,97,5,35,42],⟨168,true,(11837/125000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [90,39,3],⟨135,false,(671671/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,93,39],⟨16,false,(671663/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,93,68],⟨34,true,(100781/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,95],⟨135,true,(320473/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,6,8))) [35,18,98],⟨138,true,(35087/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [93,3,1,13,100],⟨35,true,(111529/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,102,2,39],⟨145,true,(133709/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,2,8⟩)) [27,1,103,6,62],⟨38,true,(75061/500000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,104,99],⟨36,true,(55767/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,104,105,6,15,101,39],⟨245,true,(59439/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [102,28,34,14,18,108,45],⟨156,true,(33633/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 6 8 0 1 2 3)) [0,35,6,98,1,31,62],⟨68,true,(147423/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [104,39,3],⟨135,false,(671619/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,107,39],⟨16,false,(335807/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,107,68],⟨34,true,(403173/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,109],⟨135,true,(80133/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [107,3,1,13,112],⟨35,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,114,2,39],⟨145,true,(4179/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,115,111],⟨36,true,(13943/125000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,115,116,6,15,113,39],⟨245,true,(59447/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [114,28,34,14,18,118,45],⟨156,true,(8409/62500)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [115,39,3],⟨135,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,117,39],⟨16,false,(167901/250000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,117,68],⟨34,true,(403183/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,119],⟨135,true,(10017/31250)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [117,3,1,13,121],⟨35,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,123,2,39],⟨145,true,(33433/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,124,120],⟨36,true,(111547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,124,125,6,15,122,39],⟨245,true,(118897/1000000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [123,28,34,14,18,127,45],⟨156,true,(67273/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 4 6 1 2 3 5)) [96,21,123,28,15,32,62],⟨456,true,(99543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,5))) [124,39,3],⟨135,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,3,6))) [18,126,39],⟨16,false,(671601/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,3,4,6))) [32,126,68],⟨34,true,(201593/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,128],⟨135,true,(160273/500000)⟩⟩,
   ⟨.ordinary (.relation (.affine (3,4,5,6))) [32,34,129],⟨345,true,(285543/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨0,1,3,5,6⟩)) [126,3,1,13,131],⟨35,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨1,0,3,4,5⟩)) [16,3,133,2,39],⟨145,true,(133733/1000000)⟩⟩,
   ⟨.ordinary (.relation (.plucker ⟨3,0,1,5,6⟩)) [34,1,18,135,130],⟨36,true,(27887/250000)⟩⟩,
   ⟨.ordinary (.relation (.six 0 3 1 2 4 5)) [14,135,136,6,15,132,39],⟨245,true,(59449/500000)⟩⟩,
   ⟨.ordinary (.relation (.six 2 4 1 3 5 6)) [133,28,34,14,18,138,45],⟨156,true,(134547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (0,1,5,6))) [139,3,13],⟨16,true,(320547/1000000)⟩⟩,
   ⟨.ordinary (.relation (.affine (1,3,5,6))) [34,18,139],⟨135,true,(320547/1000000)⟩⟩]

def recordsRootppmpmmm : Array Endpoint := recordsThrough seedsRootppmpmmm stepsRootppmpmmm 94

theorem recordsRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : RecordsHold A recordsRootppmpmmm := by
  have hsigns := signsRootppmpmmm_sound S hp
  have hbase := S.stage_seeds hsigns (inputRootppmpmmm_sound S hp) records_empty seedsRootppmpmmm_checked
  have h0 : RecordsHold A (recordsThrough seedsRootppmpmmm stepsRootppmpmmm 24) :=
    S.run_area hsigns hbase (ss := (stepsRootppmpmmm.drop 0).take 24) (by decide +kernel)
  have h1 : RecordsHold A (recordsThrough seedsRootppmpmmm stepsRootppmpmmm 48) :=
    S.run_area hsigns h0 (ss := (stepsRootppmpmmm.drop 24).take 24) (by decide +kernel)
  have h2 : RecordsHold A (recordsThrough seedsRootppmpmmm stepsRootppmpmmm 72) :=
    S.run_area hsigns h1 (ss := (stepsRootppmpmmm.drop 48).take 24) (by decide +kernel)
  have h3 : RecordsHold A (recordsThrough seedsRootppmpmmm stepsRootppmpmmm 94) :=
    S.run_area hsigns h2 (ss := (stepsRootppmpmmm.drop 72).take 22) (by decide +kernel)
  exact h3

def factorsRootppmpmmm : List PhysicalFactor := [
   ⟨.endpoint (2,3,4) true 45,[((-412092707927/1000000000000),[]),(1,[1]),((-1),[1,2]),(1,[2,3])]⟩,
   ⟨.endpoint (3,4,8) true 47,[((-136751241427/250000000000),[]),(1,[2,3]),((-1),[2,10]),((-1),[3,11]),(1,[10]),(1,[11])]⟩,
   ⟨.endpoint (1,2,3) true 62,[((721/1000),[]),((-1),[0]),(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.endpoint (1,2,4) true 63,[((721/1000),[]),(1,[0,1]),((-1),[0,3]),((-1),[1])]⟩,
   ⟨.endpoint (1,5,8) true 44,[((336599009747/500000000000),[]),(1,[0,4]),((-1),[0,10]),((-1),[4,11]),(1,[5,10])]⟩,
   ⟨.relation (.contact 1) true,[(1,[0,1]),((-1),[1,2])]⟩,
   ⟨.relation (.contact 2) true,[(1,[0,1]),((-1),[0,3])]⟩,
   ⟨.endpoint (2,3,8) false 27,[((-93/1000),[]),((-1),[1,2]),(1,[1,11]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (2,4,7) true 29,[((-93/1000),[]),(1,[1]),((-1),[1,9]),(1,[3,9]),((-1),[8])]⟩,
   ⟨.endpoint (2,4,6) false 28,[((-93/1000),[]),((-1),[1]),(1,[1,7]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (2,6,8) false 31,[((-93/1000),[]),((-1),[1,7]),(1,[1,11]),((-1),[6,11]),(1,[7,10])]⟩,
   ⟨.endpoint (3,5,6) false 34,[((-93/1000),[]),(1,[2,4]),((-1),[2,6]),((-1),[4,7]),((-1),[5]),(1,[5,6]),(1,[7])]⟩,
   ⟨.endpoint (3,6,8) true 35,[((-93/1000),[]),((-1),[2,6]),(1,[2,10]),(1,[6,11]),(1,[7]),((-1),[7,10]),((-1),[11])]⟩,
   ⟨.endpoint (4,6,7) false 36,[((-93/1000),[]),((-1),[3,7]),(1,[3,9]),(1,[6]),((-1),[6,9]),(1,[7,8]),((-1),[8])]⟩,
   ⟨.endpoint (1,2,5) false 15,[((-93/1000),[]),(1,[0,1]),((-1),[0,4]),((-1),[1,5])]⟩,
   ⟨.endpoint (1,3,7) true 19,[((-93/1000),[]),((-1),[0]),(1,[0,8]),((-1),[2,8]),(1,[9])]⟩,
   ⟨.endpoint (1,3,5) false 141,[((-320547/1000000),[]),(1,[0]),((-1),[0,4]),(1,[2,4]),((-1),[5])]⟩,
   ⟨.endpoint (1,3,6) false 18,[((-93/1000),[]),(1,[0]),((-1),[0,6]),(1,[2,6]),((-1),[7])]⟩,
   ⟨.endpoint (1,4,9) true 23,[((-93/1000),[]),((-1),[0,3]),(1,[0,12]),(1,[3,13]),((-1),[12])]⟩,
   ⟨.endpoint (1,4,6) false 21,[((-279/1000),[]),(1,[0,3]),((-1),[0,6]),((-1),[3,7]),(1,[6])]⟩,
   ⟨.endpoint (1,5,9) true 24,[((-93/1000),[]),((-1),[0,4]),(1,[0,12]),(1,[4,13]),((-1),[5,12])]⟩,
   ⟨.endpoint (0,2,8) true 9,[((-93/1000),[]),(1,[1,11])]⟩,
   ⟨.endpoint (0,3,8) false 106,[((-75061/500000),[]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.endpoint (0,3,5) true 135,[((-27887/250000),[]),((-1),[2,4]),(1,[5])]⟩,
   ⟨.endpoint (0,3,6) true 137,[((-27887/250000),[]),((-1),[2,6]),(1,[7])]⟩,
   ⟨.endpoint (0,1,9) false 5,[((-93/1000),[]),(1,[0,12])]⟩,
   ⟨.endpoint (0,1,5) false 3,[((-93/1000),[]),(1,[0,4])]⟩,
   ⟨.endpoint (0,1,6) false 140,[((-320547/1000000),[]),(1,[0,6])]⟩,
   ⟨.endpoint (0,5,6) false 13,[((-93/1000),[]),((-1),[4,7]),(1,[5,6])]⟩,
   ⟨.endpoint (5,7,9) true 37,[((-93/1000),[]),(1,[4,9]),((-1),[4,13]),((-1),[5,8]),(1,[5,12]),(1,[8,13]),((-1),[9,12])]⟩,
   ⟨.endpoint (6,8,9) false 38,[((-93/1000),[]),((-1),[6,11]),(1,[6,13]),(1,[7,10]),((-1),[7,12]),((-1),[10,13]),(1,[11,12])]⟩,
   ⟨.elementary 1,[(1,[1]),((-1),[3])]⟩,
   ⟨.elementary 2,[(1,[0]),((-1),[1])]⟩,
   ⟨.elementary 0,[(1,[0]),((-1),[2])]⟩,
   ⟨.pentagon (3,4,9,1,2) true false (.original (.scalar 45)),[((-435092707927/1000000000000),[0]),((-587907292073/1000000000000),[0,1]),((1023/1000),[0,3]),((1023/1000),[1]),((-435092707927/1000000000000),[1,2])]⟩,
   ⟨.relation (.quad (1,8,3,4) [6,7] false) true,[((32/125),[]),(1,[0,3]),((-1),[0,10]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.relation (.quad (1,8,3,9) [6] false) true,[((-449/1000),[]),((-1),[0,10]),(1,[0,12]),(1,[2,10]),((-1),[2,12]),((-1),[11]),(1,[13])]⟩,
   ⟨.relation (.quad (1,6,4,9) [7] false) true,[((-449/1000),[]),((-1),[0,6]),(1,[0,12]),((-1),[3,7]),(1,[3,13]),(1,[6]),((-1),[12])]⟩,
   ⟨.relation (.quad (2,8,3,4) [6] false) true,[((551/1000),[]),((-1),[1]),(1,[1,11]),((-1),[2,3]),(1,[2,10]),((-1),[11])]⟩,
   ⟨.quadSupport (1,0,8,6) false (.original (.scalar 41)) [5] (.standard 0),[((219037/250000),[0,6]),((-2697/5000),[0,10]),((-2697/5000),[6,11]),((2697/5000),[7,10])]⟩,
   ⟨.quadSupport (3,4,1,5) true (.original (.scalar 46)) [6,7] (.standard 1),[((-4848817801/31250000000),[]),((4848817801/31250000000),[0]),((21702682199/31250000000),[0,3]),((-53103/62500),[0,4]),((4848817801/31250000000),[2,3]),((-53103/62500),[3,5]),((53103/62500),[4])]⟩,
   ⟨.quadSupport (3,4,1,8) true (.original (.scalar 47)) [6,7] (.opposite [6] [7] 12),[((-165751241427/250000000000),[]),((165751241427/250000000000),[0]),((113248758573/250000000000),[0,3]),((-279/250),[0,10]),((165751241427/250000000000),[2,3]),((-279/250),[3,11]),((279/250),[10])]⟩]

def polynomialsRootppmpmmm : List Polynomial := factorsRootppmpmmm.map PhysicalFactor.polynomial

theorem factorsRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : ∀ p ∈ polynomialsRootppmpmmm, 0 ≤ p.eval x := by
  apply S.physical_factors (inputRootppmpmmm_sound S hp) (signsRootppmpmmm_sound S hp) (recordsRootppmpmmm_sound S hp)
  decide +kernel

def midRootppmpmmm : Box := [((347/500),(219037/250000)),((104617/250000),(428501/500000)),((93/250),(758873/1000000)),((410067/1000000),(428501/500000)),((53073/500000),(607749/1000000)),((2286/15625),(5847/10000)),((318439/1000000),(171459/200000)),((45057/200000),(186451/250000)),((53771/250000),(857179/1000000)),((101683/200000),(86261/100000)),((356243/500000),1),((21703/200000),(342487/1000000)),((53073/500000),(227731/500000)),((420209/500000),1)]

def boxRootppmpmmm : Box := [((347/500),(87571/100000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((10253/25000),(427197/500000)),((106199/1000000),(18841/31250)),((75527/500000),(271359/500000)),((505837/1000000),(171459/200000)),((299719/1000000),(168623/250000)),((107873/500000),(747889/1000000)),((546159/1000000),(86261/100000)),((356243/500000),1),((108527/1000000),(327481/1000000)),((106199/1000000),(227731/500000)),((210221/250000),1)]

def cutsRootppmpmmm : List Cut := [
   ⟨2,2,false,(379261/500000)⟩,
   ⟨3,3,false,(427197/500000)⟩,
   ⟨18,0,false,(87571/100000)⟩,
   ⟨18,13,true,(168173/200000)⟩,
   ⟨26,4,true,(106199/1000000)⟩,
   ⟨14,4,false,(75953/125000)⟩,
   ⟨27,6,true,(183021/500000)⟩,
   ⟨19,7,false,(168623/250000)⟩,
   ⟨15,9,true,(127747/250000)⟩,
   ⟨30,6,true,(1159/3125)⟩,
   ⟨9,6,true,(505801/1000000)⟩,
   ⟨16,5,false,(271359/500000)⟩,
   ⟨8,8,false,(76267/100000)⟩,
   ⟨23,5,true,(75527/500000)⟩,
   ⟨24,7,true,(59941/200000)⟩,
   ⟨35,11,false,(327481/1000000)⟩,
   ⟨25,12,true,(106199/1000000)⟩,
   ⟨7,1,false,(34277/40000)⟩,
   ⟨18,3,true,(10253/25000)⟩,
   ⟨18,13,true,(210221/250000)⟩,
   ⟨14,4,false,(18841/31250)⟩,
   ⟨15,9,true,(27071/50000)⟩,
   ⟨9,6,true,(505837/1000000)⟩,
   ⟨29,8,true,(107873/500000)⟩,
   ⟨8,8,false,(152511/200000)⟩,
   ⟨13,8,false,(754399/1000000)⟩,
   ⟨24,7,true,(299719/1000000)⟩,
   ⟨21,11,true,(108527/1000000)⟩,
   ⟨15,9,true,(544083/1000000)⟩,
   ⟨13,8,false,(750741/1000000)⟩,
   ⟨15,9,true,(545261/1000000)⟩,
   ⟨13,8,false,(749123/1000000)⟩,
   ⟨15,9,true,(272891/500000)⟩,
   ⟨13,8,false,(748407/1000000)⟩,
   ⟨15,9,true,(136503/250000)⟩,
   ⟨13,8,false,(748091/1000000)⟩,
   ⟨15,9,true,(273057/500000)⟩,
   ⟨13,8,false,(747951/1000000)⟩,
   ⟨15,9,true,(546159/1000000)⟩,
   ⟨13,8,false,(747889/1000000)⟩]

theorem midRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : midRootppmpmmm.Holds x := by
  apply containsBox_sound (inner := coordinateFirst19.target.result (coordinateFirst18.target.result (coordinateFirst17.target.result (coordinateFirst16.target.result (coordinateFirst15.target.result (coordinateFirst14.target.result (coordinateFirst13.target.result (coordinateFirst12.target.result (coordinateFirst11.target.result (coordinateFirst10.target.result (coordinateFirst9.target.result (coordinateFirst8.target.result (coordinateFirst7.target.result (coordinateFirst6.target.result (coordinateFirst5.target.result (coordinateFirst4.target.result (coordinateFirst3.target.result (coordinateFirst2.target.result (coordinateFirst1.target.result (coordinateFirst0.target.result (inputRootppmpmmm))))))))))))))))))))) (by decide +kernel)
  have b₀ := inputRootppmpmmm_sound S hp
  have b1 := CoordinateBound.result_sound (u := coordinateFirst0.target) b₀ (coordinateFirst0_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b2 := CoordinateBound.result_sound (u := coordinateFirst1.target) b1 (coordinateFirst1_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b3 := CoordinateBound.result_sound (u := coordinateFirst2.target) b2 (coordinateFirst2_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b4 := CoordinateBound.result_sound (u := coordinateFirst3.target) b3 (coordinateFirst3_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b5 := CoordinateBound.result_sound (u := coordinateFirst4.target) b4 (coordinateFirst4_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b6 := CoordinateBound.result_sound (u := coordinateFirst5.target) b5 (coordinateFirst5_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b7 := CoordinateBound.result_sound (u := coordinateFirst6.target) b6 (coordinateFirst6_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b8 := CoordinateBound.result_sound (u := coordinateFirst7.target) b7 (coordinateFirst7_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b9 := CoordinateBound.result_sound (u := coordinateFirst8.target) b8 (coordinateFirst8_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b10 := CoordinateBound.result_sound (u := coordinateFirst9.target) b9 (coordinateFirst9_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b11 := CoordinateBound.result_sound (u := coordinateFirst10.target) b10 (coordinateFirst10_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b12 := CoordinateBound.result_sound (u := coordinateFirst11.target) b11 (coordinateFirst11_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b13 := CoordinateBound.result_sound (u := coordinateFirst12.target) b12 (coordinateFirst12_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b14 := CoordinateBound.result_sound (u := coordinateFirst13.target) b13 (coordinateFirst13_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b15 := CoordinateBound.result_sound (u := coordinateFirst14.target) b14 (coordinateFirst14_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b16 := CoordinateBound.result_sound (u := coordinateFirst15.target) b15 (coordinateFirst15_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b17 := CoordinateBound.result_sound (u := coordinateFirst16.target) b16 (coordinateFirst16_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b18 := CoordinateBound.result_sound (u := coordinateFirst17.target) b17 (coordinateFirst17_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b19 := CoordinateBound.result_sound (u := coordinateFirst18.target) b18 (coordinateFirst18_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  have b20 := CoordinateBound.result_sound (u := coordinateFirst19.target) b19 (coordinateFirst19_sound S (scope_sound (earlier := pathGlobalCoordinate1) (later := pathRootppmpmmm) (by decide +kernel) hp))
  exact b20

theorem boxRootppmpmmm_sound (S : Core h c d f Y Z P Q R) (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : boxRootppmpmmm.Holds x := by
  have hb := midRootppmpmmm_sound S hp
  have hf := factorsRootppmpmmm_sound S hp
  have b0 : Box.Holds [((347/500),(87571/100000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((10253/25000),(427197/500000)),((106199/1000000),(18841/31250)),((75527/500000),(271359/500000)),((505837/1000000),(171459/200000)),((299719/1000000),(168623/250000)),((107873/500000),(749123/1000000)),((545261/1000000),(86261/100000)),((356243/500000),1),((108527/1000000),(327481/1000000)),((106199/1000000),(227731/500000)),((210221/250000),1)] x :=
    refineBox_sound hb hf (cs := (cutsRootppmpmmm.drop 0).take 32) (by decide +kernel)
  have b1 : Box.Holds [((347/500),(87571/100000)),((104617/250000),(34277/40000)),((93/250),(379261/500000)),((10253/25000),(427197/500000)),((106199/1000000),(18841/31250)),((75527/500000),(271359/500000)),((505837/1000000),(171459/200000)),((299719/1000000),(168623/250000)),((107873/500000),(747889/1000000)),((546159/1000000),(86261/100000)),((356243/500000),1),((108527/1000000),(327481/1000000)),((106199/1000000),(227731/500000)),((210221/250000),1)] x :=
    refineBox_sound b0 hf (cs := (cutsRootppmpmmm.drop 32).take 8) (by decide +kernel)
  exact b1

def combinationRootppmpmmm : Combination := ⟨[.coordinate 0 true,.coordinate 2 true,.coordinate 6 false,.physical 31,.coordinate 4 true,.coordinate 0 false,.coordinate 7 false,.coordinate 13 false,.coordinate 6 true,.coordinate 10 false,.coordinate 1 true,.coordinate 12 true,.coordinate 3 false,.physical 32,.coordinate 7 true,.coordinate 11 false,.coordinate 3 true,.coordinate 11 true,.coordinate 4 false,.coordinate 5 false,.coordinate 2 false,.physical 33,.coordinate 5 true,.coordinate 10 true,.coordinate 13 true,.coordinate 12 false,.physical 21,.physical 22,.physical 25,.physical 7,.physical 0,.physical 1,.physical 18,.physical 20,.physical 26,.physical 10,.physical 12,.physical 11,.coordinate 1 false,.physical 28,.physical 30,.physical 9,.physical 4,.physical 17,.physical 39,.physical 40,.physical 35,.physical 41,.physical 36,.physical 37,.physical 38,.physical 5,.physical 6,.physical 34],
   [(26,[0,1,2]),
    (174,[0,1,3]),
    (61,[0,4,5]),
    (129,[0,4,6]),
    (15,[0,4,7]),
    (247,[0,7,8]),
    (362,[0,3,6]),
    (32,[0,7,9]),
    (71,[5,10,11]),
    (25,[1,4,12]),
    (66,[1,4,13]),
    (232,[1,7,8]),
    (33,[1,9,14]),
    (249,[1,5,11]),
    (258,[1,11,15]),
    (73,[1,2,9]),
    (45,[1,2,3]),
    (232,[1,3,6]),
    (167,[1,7,9]),
    (30,[1,3,9]),
    (217,[7,8,16]),
    (137,[7,16,17]),
    (13,[7,16,18]),
    (73,[7,16,19]),
    (28,[7,9,16]),
    (278,[4,5,14]),
    (13,[4,12,14]),
    (703,[2,4,14]),
    (20,[4,9,14]),
    (51,[4,6,17]),
    (7,[4,5,9]),
    (260,[2,4,20]),
    (572,[2,4,21]),
    (24,[3,14,22]),
    (72,[7,22,23]),
    (406,[2,5,22]),
    (703,[2,2,22]),
    (20,[2,9,22]),
    (51,[6,9,22]),
    (18,[7,8,8]),
    (6,[7,8,17]),
    (16,[5,8,11]),
    (217,[3,6,8]),
    (18,[7,8,9]),
    (217,[3,8,15]),
    (25,[7,9,14]),
    (216,[5,11,23]),
    (6,[7,20,23]),
    (18,[2,11,17]),
    (192,[2,5,17]),
    (23,[2,17,20]),
    (110,[5,5,11]),
    (188,[5,6,11]),
    (10,[3,5,11]),
    (192,[3,15,24]),
    (607,[5,5,9]),
    (82,[3,5,20]),
    (20,[2,3,5]),
    (259,[5,6,9]),
    (16,[3,5,9]),
    (217,[3,5,15]),
    (88,[7,18,20]),
    (28,[6,9,12]),
    (16,[7,15,18]),
    (180,[3,6,19]),
    (67,[7,9,19]),
    (19,[2,7,15]),
    (73,[3,6,6]),
    (9,[3,6,9]),
    (146,[3,6,15]),
    (217,[3,15,25]),
    (39,[26]),
    (206,[8,26]),
    (113,[24,26]),
    (124,[18,26]),
    (186,[19,26]),
    (21,[6,26]),
    (201,[25,26]),
    (14,[3,27]),
    (1,[28]),
    (65,[10,28]),
    (24,[1,28]),
    (5,[8,28]),
    (9,[14,28]),
    (43,[23,28]),
    (279,[5,28]),
    (6,[18,28]),
    (88,[19,28]),
    (117,[15,28]),
    (12,[29]),
    (256,[0,29]),
    (11,[8,29]),
    (79,[24,29]),
    (103,[18,29]),
    (317,[6,29]),
    (16,[25,29]),
    (48,[7,30]),
    (6,[7,31]),
    (10,[11,32]),
    (154,[14,33]),
    (25,[0,34]),
    (442,[2,34]),
    (7,[9,34]),
    (34,[15,34]),
    (37,[21,34]),
    (103,[22,35]),
    (18,[8,36]),
    (722,[37]),
    (25,[16,37]),
    (168,[8,37]),
    (103,[23,37]),
    (88,[24,37]),
    (420,[5,37]),
    (37,[37,38]),
    (51,[15,37]),
    (144,[39]),
    (11,[10,39]),
    (51,[1,39]),
    (66,[24,39]),
    (141,[5,39]),
    (871,[2,39]),
    (123,[9,39]),
    (25,[3,39]),
    (351,[0,40]),
    (258,[1,40]),
    (217,[16,40]),
    (18,[8,40]),
    (154,[19,40]),
    (296,[0,41]),
    (217,[8,41]),
    (193,[17,41]),
    (101,[19,41]),
    (73,[6,41]),
    (9,[9,41]),
    (85,[21,41]),
    (16,[7,42]),
    (48,[43]),
    (187,[8,43]),
    (179,[17,43]),
    (63,[24,43]),
    (169,[5,43]),
    (1000,[18,43]),
    (51,[19,43]),
    (20,[3,43]),
    (47,[7,44]),
    (36,[7,45]),
    (92,[14,46]),
    (16,[11,46]),
    (249,[7,47]),
    (16,[3,48]),
    (187,[49]),
    (169,[0,49]),
    (225,[1,49]),
    (189,[23,49]),
    (13,[18,49]),
    (103,[19,49]),
    (338,[15,49]),
    (10,[25,49]),
    (256,[5,50]),
    (18,[7,51]),
    (19,[6,52]),
    (217,[15,52]),
    (31,[7,53])]⟩

theorem terminalRootppmpmmm_checked : combinationRootppmpmmm.check polynomialsRootppmpmmm boxRootppmpmmm = true := by decide +kernel

theorem caseRootppmpmmm_false (S : Core h c d f Y Z P Q R)
    (hp : AllHold (SFact.Holds V) pathRootppmpmmm) : False :=
  Combination.false_of_check (boxRootppmpmmm_sound S hp) (factorsRootppmpmmm_sound S hp) terminalRootppmpmmm_checked

end Heilbronn.Ten.OneCorner.LowerCentralBothSides
